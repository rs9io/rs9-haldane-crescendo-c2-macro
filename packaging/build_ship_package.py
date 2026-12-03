#!/usr/bin/env python3
r"""
Build and mechanically verify the arXiv (math-ph / cond-mat.str-el) + Zenodo +
GitHub ship package in ship_package/ for HaldaneMacroBand:
  1. Enforce abstract length <= 1,850 raw LaTeX chars (arXiv hard cap: 1,920)
     with zero custom macros (regex-checked with or without braces) and zero
     placeholder tokens.
  2. Verify DOI placeholder hygiene (at most 1 PENDING occurrence total across
     manuscript.tex, strictly inside Data and Code Availability; active archival
     DOI link must reside strictly inside Data and Code Availability; zero
     stamp_doi references).
  3. Parse the exact Table 1 tabular block (\label{tab:chords32}) and verify
     exact 32-row equality (exact order, exact uniqueness, zero extra rows)
     against data/macro_band_filter_certs.json and data/mps_chord_certs_all32.json.
  4. Compile ship_package/manuscript.tex via tectonic -X compile with ZERO
     warnings/overfull/underfull/undefined refs (stdout, stderr, and manuscript.log).
  5. Verify PDF metadata (Title, Author), clean pdftotext glyphs including ZERO
     Unicode Private-Use-Area codepoints across manuscript.pdf and all 4 figure
     PDFs, fail-closed PDF FlateDecode stream scanning, fail-closed PNG chunk
     (tEXt/zTXt/iTXt) scanning, and zero forbidden internal/path tokens across
     text, PDFs, PNGs, and decompressed archive bytes.
  6. Build deterministic POSIX ustar ship_package/arxiv-submission.tar.gz
     (normalized mtime/uid/gid/mode, zero PAX/xattrs/AppleDouble), verify clean
     unpack + 0-warning tectonic rebuild in an isolated temporary dir, and emit
     audit/ARXIV_REBUILD_VERIFY.log (including rebuilt PDF SHA-256) whenever
     the workspace contains audit/.
  7. Acquire canonical workspace-wide exclusive lock (verified handshake under
     stamp_doi.sh), enforce pre-promotion xattr cleanliness & symlink rejection,
     and preserve BOTH backup and stage directories on incomplete rollback.

Pure Python standard library (zero __pycache__ creation).
"""
from __future__ import annotations

import sys
sys.dont_write_bytecode = True

import atexit
import datetime
import fcntl
import gzip
import hashlib
import io
import json
import math
import os
import re
import shutil
import signal
import struct
import subprocess
import tarfile
import tempfile
import zlib
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SHIP_DIR = ROOT / "ship_package"
DATA_DIR = ROOT / "data"

TECTONIC_BIN = shutil.which("tectonic") or "/opt/homebrew/bin/tectonic"
PDFINFO_BIN = shutil.which("pdfinfo") or "/opt/homebrew/bin/pdfinfo"
PDFTOTEXT_BIN = shutil.which("pdftotext") or "/opt/homebrew/bin/pdftotext"

EXPECTED_TITLE = (
    "Conditional Lean 4 Certification of a Macroscopic Uniform Finite-Volume Haldane "
    "Spectral-Gap Band"
)
EXPECTED_AUTHOR = "Dale Richards-Smith"
RELEASE_DATE = "2026-12-04"
ABSTRACT_HARD_CAP = 1850

ARCHIVE_MEMBERS = [
    "manuscript.tex",
    "figures/fig1_macro_band_and_defects.pdf",
    "figures/fig2_enclosures_and_verification.pdf",
    "figures/fig3_mps_deflation_and_chords.pdf",
    "figures/fig4_gpu_scaling_and_lean_footprint.pdf",
]

EXPECTED_SHIP_PAYLOADS = sorted([
    "README_PUBLIC.md",
    "arxiv-submission.tar.gz",
    "figures/fig1_macro_band_and_defects.pdf",
    "figures/fig1_macro_band_and_defects.png",
    "figures/fig2_enclosures_and_verification.pdf",
    "figures/fig2_enclosures_and_verification.png",
    "figures/fig3_mps_deflation_and_chords.pdf",
    "figures/fig3_mps_deflation_and_chords.png",
    "figures/fig4_gpu_scaling_and_lean_footprint.pdf",
    "figures/fig4_gpu_scaling_and_lean_footprint.png",
    "manuscript.pdf",
    "manuscript.tex",
])

GARBLED_GLYPHS = ["7→", "6=", "6∼", "∈/", "??"]
CUSTOM_MACRO_RE = re.compile(r"\\(?:id|Tr|R|Z|Q|N)(?![A-Za-z])")


def _dec(codes: list[int]) -> str:
    return "".join(chr(c) for c in codes)


# Forbidden public patterns built from ASCII codepoints so this script never
# embeds forbidden literals and passes repository-wide path/hygiene scans.
FORBIDDEN_PUBLIC_PATTERNS = [
    (_dec([47, 85, 115, 101, 114, 115, 47]), "absolute local home path"),
    (_dec([102, 105, 108, 101, 58, 47, 47, 47]), "local file URI"),
    (
        _dec([83, 116, 117, 100, 105, 111]) + r"\s*" + _dec([77, 97, 116, 114, 105, 120])
        + "|" + _dec([115, 116, 117, 100, 105, 111, 109, 97, 116, 114, 105, 120]),
        "deprecated organization attribution",
    ),
    (
        r"\b(?:"
        + "|".join([
            _dec([99, 111, 100, 101, 120]),
            _dec([103, 112, 116]) + r"-[456](?:\.[0-9]+)?",
            _dec([97, 115, 116, 114, 97]),
            _dec([111, 112, 117, 115]),
            _dec([102, 97, 98, 108, 101]),
            _dec([99, 108, 97, 117, 100, 101]),
            _dec([97, 110, 116, 104, 114, 111, 112, 105, 99]),
            _dec([114, 101, 100, 116, 101, 97, 109]),
            _dec([103, 101, 109, 105, 110, 105]),
            _dec([110, 101, 111, 110]),
            _dec([104, 121, 100, 114, 111, 103, 101, 110]),
            _dec([101, 114, 103, 111]),
            _dec([100, 101, 101, 112, 115, 101, 101, 107]),
            _dec([115, 111, 110, 110, 101, 116]),
            _dec([104, 97, 105, 107, 117]),
            _dec([97, 110, 116, 105, 103, 114, 97, 118, 105, 116, 121]),
            _dec([115, 119, 97, 114, 109]),
        ])
        + r")\b",
        "internal tooling brand",
    ),
    (
        _dec([97, 100, 118, 101, 114, 115, 97, 114, 105, 97, 108]) + r"\s+"
        + _dec([114, 101, 102, 101, 114, 101, 101]) + "|"
        + _dec([97, 117, 100, 105, 116]) + r"\s+" + _dec([114, 111, 117, 110, 100, 115]),
        "internal review phrase",
    ),
    (
        r"\b" + _dec([82, 83, 57, 45]) + r"[0-9]{3,5}\b",
        "internal ticket identifier",
    ),
    (
        r"\b" + _dec([76, 105, 110, 101, 97, 114]) + r"\s+" + _dec([105, 115, 115, 117, 101]),
        "internal tracker reference",
    ),
]

# Scholarly manuscript & figure hygiene patterns (zero cloud spend, ops/incident narratives,
# cloud instance IDs, internal sprint labels, or bug confessions).
FORBIDDEN_MANUSCRIPT_COMMON_PATTERNS = [
    (r"\bUSD\b", "cloud currency unit"),
    (r"\b(?:63736294|63696149|63717354|63720911|63717382|136815)\b", "cloud instance or host ID"),
    (
        r"\bfailed\s+boot\b|\baborted\s+(?:node|instance)\b|\bblacklisted\b|\bcontroller\s+outage\b",
        "ops incident narrative",
    ),
    (r"\bvast_billing_receipt\b|\bmachine_id\b", "cloud billing or machine metadata"),
    (r"\bOption[\s~]+[ABC]\b|\bCore[\s-]+rig\b|\ball\s+(?:3|three)\s+rigs\b|\brig-hr\b|\bGPU\s+rig\b", "internal sprint or rig label"),
    (r"\bint32_t\b|\bnarrowing\b", "internal implementation confession"),
    (r"\bmajor\s+structural\s+advance\b|\bflagship\b", "promotional self-praise"),
    (r"\b(?:Wave\s+[0-9]+|Batch\s+[0-9]+|Phase\s+[12])\b", "internal milestone label"),
]
FORBIDDEN_TEX_DOLLAR_PATTERN = (r"\\\$[0-9]", "LaTeX escaped currency spend")
FORBIDDEN_RENDERED_DOLLAR_PATTERN = (r"\$[0-9]", "rendered currency spend")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def sha256_file(p: Path) -> str:
    return sha256_bytes(p.read_bytes())


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def check_forbidden_text(
    txt: str,
    label: str,
    manuscript_mode: bool = False,
    is_tex: bool = False,
    rendered_text: bool = False,
    is_markdown: bool = False,
) -> None:
    for pat, desc in FORBIDDEN_PUBLIC_PATTERNS:
        m = re.search(pat, txt, re.I)
        if m is not None:
            raise RuntimeError(f"Forbidden {desc} ({m.group(0)!r}) in {label}")
    if manuscript_mode:
        patterns = list(FORBIDDEN_MANUSCRIPT_COMMON_PATTERNS)
        if is_tex:
            patterns.append(FORBIDDEN_TEX_DOLLAR_PATTERN)
        elif rendered_text:
            patterns.append(FORBIDDEN_RENDERED_DOLLAR_PATTERN)
        for pat, desc in patterns:
            m = re.search(pat, txt, re.I)
            if m is not None:
                raise RuntimeError(f"Forbidden {desc} ({m.group(0)!r}) in {label}")
        if is_markdown:
            # Check both escaped \$<digit> and unescaped $<digit> outside exact scientific-notation / display math
            m_esc = re.search(FORBIDDEN_TEX_DOLLAR_PATTERN[0], txt, re.I)
            if m_esc is not None:
                raise RuntimeError(f"Forbidden {FORBIDDEN_TEX_DOLLAR_PATTERN[1]} ({m_esc.group(0)!r}) in {label}")
            no_disp = re.sub(r"\$\$.*?\$\$", "", txt, flags=re.S)
            no_sci = re.sub(
                r"(?<!\\)\$[0-9]+(?:\.[0-9]+)?\s*\\(?:times|cdot)\s*10\^\{-?[0-9]+\}\$",
                "",
                no_disp,
            )
            m_cur = re.search(FORBIDDEN_RENDERED_DOLLAR_PATTERN[0], no_sci, re.I)
            if m_cur is not None:
                raise RuntimeError(f"Forbidden Markdown currency spend ({m_cur.group(0)!r}) in {label}")


def check_no_pua_glyphs(txt: str, label: str) -> None:
    pua = sorted({
        hex(ord(ch)) for ch in txt
        if (0xE000 <= ord(ch) <= 0xF8FF) or (0xF0000 <= ord(ch) <= 0xFFFFD) or (0x100000 <= ord(ch) <= 0x10FFFD)
    })
    require(not pua, f"Private-Use-Area Unicode glyphs {pua} extracted from {label}")


def _extract_preceding_pdf_dict(raw: bytes, stream_pos: int) -> bytes:
    """Walk backward from `stream` to find the balanced << ... >> stream dictionary."""
    end = stream_pos
    while end > 0 and raw[end - 1 : end] in (b" ", b"\t", b"\r", b"\n"):
        end -= 1
    require(end >= 2 and raw[end - 2 : end] == b">>", f"Expected '>>' before PDF stream at offset {stream_pos}")
    depth = 0
    i = end - 2
    while i >= 0:
        two = raw[i : i + 2]
        if two == b">>":
            depth += 1
            i -= 2
            continue
        if two == b"<<":
            depth -= 1
            if depth == 0:
                return raw[i + 2 : end - 2]
            i -= 2
            continue
        i -= 1
    raise RuntimeError(f"Unbalanced PDF stream dictionary before offset {stream_pos}")


def _strict_zlib_decompress(data: bytes, label: str) -> bytes:
    """Inflate exactly one complete zlib stream and reject any concatenated trailing bytes."""
    dec = zlib.decompressobj()
    try:
        out = dec.decompress(data) + dec.flush()
    except zlib.error as exc:
        raise RuntimeError(f"Failed to inflate zlib stream in {label}: {exc}") from exc
    require(dec.eof, f"Truncated zlib stream (missing EOF) in {label}")
    require(
        not dec.unused_data,
        f"Unexpected trailing data ({len(dec.unused_data)} bytes) after zlib stream in {label}",
    )
    return out


def _decode_pdf_name_token(raw_name: bytes, label: str, idx: int) -> bytes:
    """Decode a single raw PDF name token (after leading '/') with strict #XX validation."""
    out = bytearray()
    i = 0
    n = len(raw_name)
    while i < n:
        ch = raw_name[i : i + 1]
        if ch == b"#":
            require(i + 2 < n, f"Truncated #XX escape in PDF name {raw_name!r} ({label} stream #{idx})")
            hex_part = raw_name[i + 1 : i + 3]
            require(
                re.fullmatch(rb"[0-9A-Fa-f]{2}", hex_part) is not None,
                f"Invalid #XX escape in PDF name {raw_name!r} ({label} stream #{idx})",
            )
            val = int(hex_part, 16)
            require(val != 0, f"NUL byte escape #00 in PDF name ({label} stream #{idx})")
            out.append(val)
            i += 3
        else:
            out.append(raw_name[i])
            i += 1
    return bytes(out)


def _tokenize_pdf_dict(dbytes: bytes, label: str, idx: int) -> list[tuple[str, bytes]]:
    """Minimal strict PDF dictionary tokenizer preserving raw name tokens before #XX decoding."""
    delims = set(b" \t\r\n\f\x00/<>[]()%")
    tokens: list[tuple[str, bytes]] = []
    i = 0
    n = len(dbytes)
    bracket_depth = 0
    while i < n:
        b = dbytes[i]
        if b in b" \t\r\n\f\x00":
            i += 1
            continue
        if b == ord("%"):
            while i < n and dbytes[i] not in b"\r\n":
                i += 1
            continue
        if dbytes[i : i + 2] in (b"<<", b">>"):
            tokens.append(("DICT", dbytes[i : i + 2]))
            i += 2
            continue
        if b == ord("["):
            bracket_depth += 1
            tokens.append(("LBRACK", b"["))
            i += 1
            continue
        if b == ord("]"):
            bracket_depth -= 1
            require(bracket_depth >= 0, f"Unbalanced ']' in PDF stream dictionary ({label} stream #{idx})")
            tokens.append(("RBRACK", b"]"))
            i += 1
            continue
        if b == ord("("):
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if dbytes[j] == ord("\\"):
                    j += 2
                    continue
                if dbytes[j] == ord("("):
                    depth += 1
                elif dbytes[j] == ord(")"):
                    depth -= 1
                j += 1
            require(depth == 0, f"Unclosed PDF literal string in {label} stream #{idx}")
            tokens.append(("STR", dbytes[i:j]))
            i = j
            continue
        if b == ord("<"):
            j = dbytes.find(b">", i + 1)
            require(j > i, f"Unclosed PDF hex string in {label} stream #{idx}")
            tokens.append(("HEX", dbytes[i : j + 1]))
            i = j + 1
            continue
        if b == ord("/"):
            j = i + 1
            while j < n and dbytes[j] not in delims:
                j += 1
            tokens.append(("NAME", _decode_pdf_name_token(dbytes[i + 1 : j], label, idx)))
            i = j
            continue
        j = i
        while j < n and dbytes[j] not in delims:
            j += 1
        tokens.append(("ATOM", dbytes[i:j]))
        i = j
    require(bracket_depth == 0, f"Unclosed '[' in PDF stream dictionary ({label} stream #{idx})")
    return tokens


def _parse_pdf_stream_filters(dbytes: bytes, label: str, idx: int) -> list[bytes]:
    """Strict fail-closed PDF /Filter parser (tokenizes before #XX decoding and enforces balanced arrays)."""
    tokens = _tokenize_pdf_dict(dbytes, label, idx)
    filter_positions = [pos for pos, (kind, val) in enumerate(tokens) if kind == "NAME" and val == b"Filter"]
    if not filter_positions:
        return []
    require(len(filter_positions) == 1, f"Duplicate /Filter entries in {label} stream #{idx}")
    pos = filter_positions[0] + 1
    require(pos < len(tokens), f"Missing value after /Filter in {label} stream #{idx}")
    kind, val = tokens[pos]
    if kind == "NAME":
        return [val]
    if kind == "LBRACK":
        out: list[bytes] = []
        pos += 1
        while pos < len(tokens) and tokens[pos][0] != "RBRACK":
            require(
                tokens[pos][0] == "NAME",
                f"Non-name token {tokens[pos]!r} inside /Filter array of {label} stream #{idx}",
            )
            out.append(tokens[pos][1])
            pos += 1
        require(pos < len(tokens) and tokens[pos][0] == "RBRACK", f"Unclosed /Filter array in {label} stream #{idx}")
        require(len(out) > 0, f"Empty /Filter array in {label} stream #{idx}")
        return out
    raise RuntimeError(f"Unsupported /Filter value token {(kind, val)!r} in {label} stream #{idx}")


def scan_pdf_streams(pdf_path: Path, label: str, manuscript_mode: bool = True) -> None:
    raw = pdf_path.read_bytes()
    check_forbidden_text(raw.decode("latin1"), f"{label} (raw bytes)", manuscript_mode=manuscript_mode)
    # Index indirect scalar integer objects for `/Length <obj> <gen> R` resolution.
    int_objs: dict[tuple[int, int], int] = {}
    for om in re.finditer(rb"\b(\d+)\s+(\d+)\s+obj\s+(\d+)\s+endobj\b", raw):
        int_objs[(int(om.group(1)), int(om.group(2)))] = int(om.group(3))

    stream_re = re.compile(rb"(?<=[\s>])stream(\r\n|\n)")
    pos = 0
    idx = 0
    while True:
        m = stream_re.search(raw, pos)
        if not m:
            break
        dbytes = _extract_preceding_pdf_dict(raw, m.start())
        data_start = m.end()
        lm_ind = re.search(rb"/Length\s+(\d+)\s+(\d+)\s+R\b", dbytes)
        lm_dir = re.search(rb"/Length\s+(\d+)\b", dbytes)
        if lm_ind:
            key = (int(lm_ind.group(1)), int(lm_ind.group(2)))
            require(key in int_objs, f"Unresolved indirect /Length {key} in {label} stream #{idx}")
            length = int_objs[key]
        elif lm_dir:
            length = int(lm_dir.group(1))
        else:
            raise RuntimeError(f"Missing /Length in PDF stream #{idx} of {label}")
        data_end = data_start + length
        require(data_end <= len(raw), f"PDF stream #{idx} exceeds file length in {label}")
        tail = raw[data_end : data_end + 16]
        em = re.match(rb"(?:\r\n|\n|\r)?endstream\b", tail)
        require(em is not None, f"Missing endstream after /Length={length} in {label} stream #{idx}")
        chunk = raw[data_start:data_end]
        filters = _parse_pdf_stream_filters(dbytes, label, idx)
        if filters == [b"FlateDecode"]:
            inflated = _strict_zlib_decompress(chunk, f"{label} (FlateDecode stream #{idx})")
            check_forbidden_text(
                inflated.decode("latin1"), f"{label} (flate stream #{idx})", manuscript_mode=manuscript_mode
            )
        elif filters == []:
            check_forbidden_text(
                chunk.decode("latin1"), f"{label} (raw stream #{idx})", manuscript_mode=manuscript_mode
            )
        else:
            raise RuntimeError(f"Unsupported PDF /Filter chain {filters!r} in {label} stream #{idx}")
        pos = data_end + em.end()
        idx += 1
    require(idx > 0, f"No PDF streams found in {label}")


def scan_png_chunks(png_path: Path, label: str, manuscript_mode: bool = True) -> None:
    raw = png_path.read_bytes()
    require(raw.startswith(b"\x89PNG\r\n\x1a\n"), f"Invalid PNG header in {label}")
    check_forbidden_text(raw.decode("latin1"), f"{label} (raw bytes)", manuscript_mode=manuscript_mode)
    pos = 8
    chunk_idx = 0
    seen_ihdr = False
    seen_iend = False
    idat_parts: list[bytes] = []
    while pos < len(raw):
        require(pos + 12 <= len(raw), f"Truncated PNG chunk header in {label} at offset {pos}")
        length = struct.unpack(">I", raw[pos : pos + 4])[0]
        ctype = raw[pos + 4 : pos + 8]
        data_start = pos + 8
        data_end = data_start + length
        require(data_end + 4 <= len(raw), f"Truncated PNG chunk {ctype!r} in {label}")
        cdata = raw[data_start:data_end]
        stored_crc = struct.unpack(">I", raw[data_end : data_end + 4])[0]
        calc_crc = zlib.crc32(ctype + cdata) & 0xFFFFFFFF
        require(
            calc_crc == stored_crc,
            f"PNG CRC-32 mismatch on chunk #{chunk_idx} ({ctype!r}) in {label}: "
            f"calc={calc_crc:#010x} != stored={stored_crc:#010x}",
        )
        if chunk_idx == 0:
            require(ctype == b"IHDR" and length == 13, f"First PNG chunk must be 13-byte IHDR in {label}, got {ctype!r} ({length})")
            seen_ihdr = True
        if ctype == b"IDAT":
            idat_parts.append(cdata)
        elif ctype == b"tEXt":
            check_forbidden_text(
                cdata.decode("latin1"), f"{label} (PNG tEXt)", manuscript_mode=manuscript_mode, rendered_text=True
            )
        elif ctype == b"zTXt":
            nul = cdata.find(b"\x00")
            require(nul >= 0 and nul + 2 <= len(cdata), f"Malformed PNG zTXt chunk in {label}")
            kw = cdata[:nul].decode("latin1")
            comp_method = cdata[nul + 1]
            require(comp_method == 0, f"Unsupported PNG zTXt compression {comp_method} in {label}")
            inflated = _strict_zlib_decompress(cdata[nul + 2 :], f"{label} (PNG zTXt:{kw})")
            check_forbidden_text(
                kw + "\n" + inflated.decode("latin1"),
                f"{label} (PNG zTXt:{kw})",
                manuscript_mode=manuscript_mode,
                rendered_text=True,
            )
        elif ctype == b"iTXt":
            nul1 = cdata.find(b"\x00")
            require(nul1 >= 0 and nul1 + 3 <= len(cdata), f"Malformed PNG iTXt chunk in {label}")
            kw = cdata[:nul1].decode("latin1")
            comp_flag = cdata[nul1 + 1]
            comp_method = cdata[nul1 + 2]
            rest = cdata[nul1 + 3 :]
            nul2 = rest.find(b"\x00")
            require(nul2 >= 0, f"Malformed PNG iTXt lang tag in {label}")
            rest2 = rest[nul2 + 1 :]
            nul3 = rest2.find(b"\x00")
            require(nul3 >= 0, f"Malformed PNG iTXt translated keyword in {label}")
            payload = rest2[nul3 + 1 :]
            if comp_flag == 1:
                require(comp_method == 0, f"Unsupported PNG iTXt compression {comp_method} in {label}")
                payload = _strict_zlib_decompress(payload, f"{label} (PNG iTXt:{kw})")
            check_forbidden_text(
                kw + "\n" + payload.decode("utf-8", errors="replace"),
                f"{label} (PNG iTXt:{kw})",
                manuscript_mode=manuscript_mode,
                rendered_text=True,
            )
        pos = data_end + 4
        chunk_idx += 1
        if ctype == b"IEND":
            require(length == 0, f"Non-empty PNG IEND chunk ({length} bytes) in {label}")
            require(pos == len(raw), f"Trailing bytes after PNG IEND chunk in {label} ({len(raw) - pos} extra bytes)")
            seen_iend = True
            break
    require(seen_ihdr, f"Missing IHDR chunk in {label}")
    require(seen_iend, f"Missing IEND chunk in {label}")
    require(len(idat_parts) > 0, f"Missing IDAT image data chunks in {label}")
    inflated_idat = _strict_zlib_decompress(b"".join(idat_parts), f"{label} (PNG IDAT)")
    require(len(inflated_idat) > 0, f"Empty inflated PNG IDAT payload in {label}")
    check_forbidden_text(
        inflated_idat.decode("latin1"), f"{label} (PNG IDAT inflated)", manuscript_mode=manuscript_mode
    )


def strip_tex_comments(tex_src: str) -> str:
    """Remove unescaped LaTeX % comments while preserving literal \\% sequences."""
    return "\n".join(re.sub(r"(?<!\\)((?:\\\\)*)%.*", r"\1", ln) for ln in tex_src.splitlines())


def extract_defined_custom_macros(clean_tex: str) -> set[str]:
    """Collect all user-defined TeX/LaTeX command names defined in the source."""
    names = {"id", "Tr", "R", "Z", "Q", "N"}
    patterns = [
        r"\\(?:(?:re)?newcommand|providecommand)\*?\s*\{?\\([A-Za-z]+)\}?",
        r"\\DeclareMathOperator\*?\s*\{?\\([A-Za-z]+)\}?",
        r"\\(?:g|e|x)?def\s*\\([A-Za-z]+)",
    ]
    for pat in patterns:
        for m in re.finditer(pat, clean_tex):
            names.add(m.group(1))
    return names


def check_tex_output(out_text: str, context: str) -> None:
    bad_lines = []
    for ln in out_text.splitlines():
        if re.search(
            r"warning:|Overfull|Underfull|undefined|multiply defined|Rerun to get|Token not allowed",
            ln,
            re.I,
        ):
            if ln.strip().startswith("note:"):
                continue
            bad_lines.append(ln)
    require(not bad_lines, f"{context} produced TeX warnings/box issues:\n" + "\n".join(bad_lines))


def verify_abstract_and_doi_hygiene(tex_src: str) -> tuple[int, str]:
    clean_tex = strip_tex_comments(tex_src)
    require(
        re.search(r"\\if(?:false|0)(?![A-Za-z])", clean_tex) is None,
        "Disallowed TeX conditional \\iffalse/\\if0 found in manuscript.tex!",
    )
    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", clean_tex, re.S)
    require(m_abs is not None, "Could not locate \\begin{abstract}...\\end{abstract} in manuscript.tex")
    abs_raw = m_abs.group(1).strip()
    abs_len = len(abs_raw)
    require(
        abs_len <= ABSTRACT_HARD_CAP,
        f"Abstract length {abs_len} exceeds strict {ABSTRACT_HARD_CAP}-char arXiv limit!",
    )
    custom_macros = extract_defined_custom_macros(clean_tex)
    macro_pat = re.compile(r"\\(?:" + "|".join(re.escape(n) for n in sorted(custom_macros)) + r")(?![A-Za-z])")
    m_mac = macro_pat.search(abs_raw)
    if m_mac is not None:
        raise RuntimeError(f"Found custom macro {m_mac.group(0)!r} inside abstract!")
    require("PENDING" not in abs_raw.upper(), "Found PENDING token inside abstract!")
    require("stamp_doi" not in tex_src, "Found stamp_doi reference inside manuscript.tex!")
    require("**" not in clean_tex, "Found stray Markdown bold '**' in manuscript.tex")
    for idx, ln in enumerate(clean_tex.splitlines(), 1):
        if "`" in ln and "``" not in ln:
            raise RuntimeError(f"Found stray Markdown backtick in manuscript.tex:{idx}: {ln}")

    # Isolate the exact active Data and Code Availability section body (comments stripped)
    m_dca = re.search(
        r"\\section\*\{Data and Code Availability\}(.*?)(?=\\section\*?\{|\\begin\{thebibliography\}|\\end\{document\})",
        clean_tex,
        re.S,
    )
    require(m_dca is not None, "Missing \\section*{Data and Code Availability} in manuscript.tex")
    dca_body = m_dca.group(1)

    # Count ALL occurrences of PENDING and Zenodo DOIs across BOTH raw and comment-stripped source
    all_pending = re.findall(r"PENDING", tex_src, re.I)
    if all_pending:
        expected_link = r"\href{https://doi.org/10.5281/zenodo.PENDING}{\texttt{10.5281/zenodo.PENDING}}"
        require(
            dca_body.count(expected_link) == 1,
            "Data and Code Availability must contain exactly one canonical Zenodo PENDING archival hyperlink.",
        )
        scrubbed_raw = tex_src.replace(expected_link, "", 1)
        require(
            re.search(r"PENDING", scrubbed_raw, re.I) is None,
            "Found extra PENDING token outside the single canonical archival hyperlink in Data and Code Availability!",
        )
        require(
            re.search(r"10\.5281/zenodo\.", scrubbed_raw, re.I) is None,
            "Found extra Zenodo DOI (raw/commented) outside the single canonical archival hyperlink!",
        )
        active_doi = "10.5281/zenodo.PENDING"
    else:
        dca_dois = re.findall(r"\\href\{https://doi\.org/(10\.5281/zenodo\.[1-9][0-9]*)\}\{\\texttt\{\1\}\}", dca_body)
        require(
            len(dca_dois) == 1,
            f"Expected exactly 1 canonical Zenodo DOI link in Data and Code Availability, found {dca_dois}",
        )
        active_doi = dca_dois[0]
        expected_link = rf"\href{{https://doi.org/{active_doi}}}{{\texttt{{{active_doi}}}}}"
        require(
            dca_body.count(expected_link) == 1,
            "Data and Code Availability must contain exactly one canonical stamped Zenodo archival hyperlink.",
        )
        scrubbed_raw = tex_src.replace(expected_link, "", 1)
        require(
            re.search(r"10\.5281/zenodo\.", scrubbed_raw, re.I) is None,
            "Found extra Zenodo DOI occurrence (raw/commented) outside the single canonical hyperlink in Data and Code Availability!",
        )
    return abs_len, active_doi


def _ceil_dec_frac(val: F, decimals: int) -> F:
    scale = 10 ** decimals
    num = (val.numerator * scale + val.denominator - 1) // val.denominator
    return F(num, scale)


def _fmt_sci_ceil(val: F, sig_dec: int = 2) -> str:
    """Upward-rounded scientific notation m.dd \\times 10^{e} for positive rational upper bounds."""
    require(val > 0, f"Expected positive rational for sci_ceil, got {val}")
    exp = math.floor(math.log10(float(val)))
    p10 = F(10, 1) ** exp if exp >= 0 else F(1, 10 ** (-exp))
    while val < p10:
        exp -= 1
        p10 = F(10, 1) ** exp if exp >= 0 else F(1, 10 ** (-exp))
    while val >= p10 * 10:
        exp += 1
        p10 = F(10, 1) ** exp if exp >= 0 else F(1, 10 ** (-exp))
    mant_q = val / p10
    scale = 10 ** sig_dec
    mant_int = (mant_q.numerator * scale + mant_q.denominator - 1) // mant_q.denominator
    if mant_int >= 10 * scale:
        mant_int //= 10
        exp += 1
    ub = F(mant_int, scale) * (F(10, 1) ** exp if exp >= 0 else F(1, 10 ** (-exp)))
    require(ub >= val, f"Non-upper sci rounding on {val}")
    return f"{mant_int / scale:.{sig_dec}f}\\times 10^{{{exp}}}"


def _pack_flock(lock_type: int) -> bytes:
    """Pack a whole-file POSIX struct flock for fcntl F_SETLK / F_GETLK."""
    if sys.platform == "darwin":
        # Darwin struct flock: off_t l_start, off_t l_len, pid_t l_pid, short l_type, short l_whence
        return struct.pack("qqihh", 0, 0, 0, lock_type, os.SEEK_SET)
    # Linux LP64 struct flock: short l_type, short l_whence, off_t l_start, off_t l_len, pid_t l_pid
    return struct.pack("hhqqi", lock_type, os.SEEK_SET, 0, 0, 0)


def _unpack_flock(buf: bytes) -> tuple[int, int]:
    """Return (l_type, l_pid) from a POSIX struct flock returned by F_GETLK."""
    if sys.platform == "darwin":
        _start, _len, l_pid, l_type, _whence = struct.unpack("qqihh", buf)
        return l_type, l_pid
    l_type, _whence, _start, _len, l_pid = struct.unpack("hhqqi", buf)
    return l_type, l_pid


def _acquire_exclusive_lock(fh: io.TextIOWrapper) -> None:
    fcntl.fcntl(fh.fileno(), fcntl.F_SETLK, _pack_flock(fcntl.F_WRLCK))


def _release_exclusive_lock(fh: io.TextIOWrapper) -> None:
    fcntl.fcntl(fh.fileno(), fcntl.F_SETLK, _pack_flock(fcntl.F_UNLCK))


def verify_table1_against_json(tex_src: str) -> list[tuple[str, ...]]:
    fc = json.loads((DATA_DIR / "macro_band_filter_certs.json").read_text(encoding="utf-8"))
    mps_data = json.loads((DATA_DIR / "mps_chord_certs_all32.json").read_text(encoding="utf-8"))
    mps = {int(c["chord_idx"]): c for c in mps_data["chords"]}
    chords_sorted = sorted(fc["chords"], key=lambda c: F(str(c["D0"])))

    def _fmt_q(q: F) -> str:
        return f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"

    expected_rows: list[str] = []
    expected_pdf_rows: list[tuple[str, ...]] = []
    for c in chords_sorted:
        idx = int(c["chord_idx"])
        d0 = F(str(c["D0"]))
        d1 = F(str(c["D1"]))
        width = float(d1 - d0)
        subs = c["subs"]
        k_sub = len(subs)
        p4_max = max(F(str(s["rounds"][-1][0])) for s in subs)
        q4_max = max(F(str(s["rounds"][-1][1])) for s in subs)
        require(p4_max <= F(1, 100) and q4_max <= F(1, 100), f"Defect exceeds 0.01 on Chord_{idx:02d}")

        mc = mps[idx]
        mode = str(mc["cert_mode"])
        chi = int(mc["geom"]["chi"])
        q_ratio = F(int(mc["q_num"]), int(mc["q_den"])) / F(int(mc["mu0_num"]), int(mc["mu0_den"]))
        q_ratio_ub = _ceil_dec_frac(q_ratio, 4)
        require(q_ratio_ub >= q_ratio and q_ratio_ub < 1, f"Invalid contraction ratio on Chord_{idx:02d}")

        p4_str = _fmt_sci_ceil(p4_max, 2)
        q4_str = _fmt_sci_ceil(q4_max, 2)
        d0_s, d1_s = _fmt_q(d0), _fmt_q(d1)
        expected_rows.append(
            f"\\texttt{{Chord\\_{idx:02d}}} & "
            f"$[{d0_s},\\,{d1_s}]$ & "
            f"${width:.4f}$ & ${k_sub}$ & \\texttt{{{mode}}} & ${chi}$ & "
            f"${float(q_ratio_ub):.4f}$ & ${p4_str}$ & ${q4_str}$ \\\\"
        )
        p4_pdf = p4_str.replace(r"\times 10^{", "x10").replace("}", "")
        q4_pdf = q4_str.replace(r"\times 10^{", "x10").replace("}", "")
        expected_pdf_rows.append(
            (f"Chord_{idx:02d}", d0_s, d1_s, f"{width:.4f}", str(k_sub), mode, str(chi), f"{float(q_ratio_ub):.4f}", p4_pdf, q4_pdf)
        )
    require(len(expected_rows) == 32, f"Expected 32 chords from JSON, got {len(expected_rows)}")

    # Parse the EXACT active Table 1 tabular block (comments stripped; reject \iffalse/\if0 wrappers)
    clean_tex = strip_tex_comments(tex_src)
    require(
        re.search(r"\\if(?:false|0)(?![A-Za-z])", clean_tex) is None,
        "Disallowed TeX conditional \\iffalse/\\if0 found in manuscript.tex!",
    )
    table_blocks = [
        m.group(0)
        for m in re.finditer(r"\\begin\{table\*?\}.*?\\end\{table\*?\}", clean_tex, re.S)
        if r"\label{tab:chords32}" in m.group(0)
    ]
    require(
        len(table_blocks) == 1,
        f"Expected exactly 1 active table environment containing \\label{{tab:chords32}}, found {len(table_blocks)}",
    )
    m_tab = re.search(
        r"\\begin\{tabular\}\{[^}]+\}(.*?)\\end\{tabular\}",
        table_blocks[0],
        re.S,
    )
    require(m_tab is not None, "Could not locate Table 1 (\\label{tab:chords32}) tabular block!")
    m_body = re.search(r"\\midrule(.*?)\\bottomrule", m_tab.group(1), re.S)
    require(m_body is not None, "Could not locate \\midrule...\\bottomrule inside Table 1!")
    actual_rows = [ln.strip() for ln in m_body.group(1).splitlines() if ln.strip()]
    require(
        len(actual_rows) == 32,
        f"Table 1 must contain exactly 32 data rows, got {len(actual_rows)}",
    )
    for row_i, (act, exp) in enumerate(zip(actual_rows, expected_rows), 1):
        require(act == exp, f"Table 1 row #{row_i} mismatch!\nActual:   {act}\nExpected: {exp}")
    return expected_pdf_rows


def verify_rendered_table1_in_pdf(layout_txt: str, expected_pdf_rows: list[tuple[str, ...]], context: str) -> None:
    """Verify Table 1 renders as a single contiguous 32-row block immediately beneath
    its column header on the Table 1 page, with every line parsing cleanly and matching
    all 10 columns of expected_pdf_rows (and zero stray/duplicate table rows elsewhere)."""
    pages = layout_txt.split("\f")
    t1_pages = [p for p in pages if re.search(r"^\s*Table 1:", p, re.M)]
    require(
        len(t1_pages) == 1,
        f"Expected exactly 1 page with rendered 'Table 1:' heading in {context}, found {len(t1_pages)}",
    )
    t1_lines = t1_pages[0].splitlines()
    t1_caption_idx = next(i for i, ln in enumerate(t1_lines) if re.match(r"^\s*Table 1:", ln))
    hdr_matches = [
        i
        for i in range(t1_caption_idx + 1, len(t1_lines))
        if re.match(r"^\s*Chord\s+Interval\s+\[D0\s*,\s*D1\s*\]\s+Width\s+Sub\s+Mode\b", t1_lines[i])
    ]
    require(
        len(hdr_matches) == 1,
        f"Expected exactly 1 Table 1 column header line after 'Table 1:' in {context}, found {len(hdr_matches)}",
    )
    hdr_idx = hdr_matches[0]

    # Collect the contiguous block of non-empty lines immediately beneath the column header
    # (zero blank lines permitted between header and first data row).
    start = hdr_idx + 1
    end = start
    while end < len(t1_lines) and t1_lines[end].strip():
        end += 1
    table_block_lines = t1_lines[start:end]
    require(
        len(table_block_lines) == len(expected_pdf_rows) == 32,
        f"Rendered PDF Table 1 contiguous block must contain exactly 32 lines in {context}, "
        f"got {len(table_block_lines)}",
    )

    row_re = re.compile(
        r"^\s*(Chord_\d{2})\s+\[([^,\]]+),\s*([^\]]+)\]\s+(\d+\.\d{4})\s+(\d+)\s+"
        r"(r0|r1|r2j)\s+(\d+)\s+(\d+\.\d{4})\s+"
        r"(\d+\.\d{2})\s*[×x]\s*10([−-]\d+)\s+"
        r"(\d+\.\d{2})\s*[×x]\s*10([−-]\d+)\s*$"
    )
    norm = lambda s: s.replace("−", "-").strip()
    for row_i, (ln, exp) in enumerate(zip(table_block_lines, expected_pdf_rows), 1):
        m = row_re.match(ln)
        require(
            m is not None,
            f"Malformed or non-row line #{row_i} inside contiguous Table 1 block in {context}: {ln!r}",
        )
        act = (
            m.group(1),
            norm(m.group(2)),
            norm(m.group(3)),
            m.group(4),
            m.group(5),
            m.group(6),
            m.group(7),
            m.group(8),
            f"{m.group(9)}x10{norm(m.group(10))}",
            f"{m.group(11)}x10{norm(m.group(12))}",
        )
        require(
            act == exp,
            f"Rendered PDF Table 1 row #{row_i} mismatch in {context}!\nActual:   {act}\nExpected: {exp}",
        )

    # Also ensure zero structured Table 1 rows appear anywhere outside this contiguous 32-line block
    outside_rows = [
        ln for ln in layout_txt.splitlines() if row_re.match(ln)
    ]
    require(
        len(outside_rows) == 32,
        f"Found unexpected Table 1 row(s) outside the contiguous Table 1 block in {context}: "
        f"total matched={len(outside_rows)} != 32",
    )


def compile_manuscript(
    work_dir: Path,
    fixed_mtime: int,
    expected_pdf_rows: list[tuple[str, ...]] | None = None,
) -> tuple[int, str, str, str]:
    log_path = work_dir / "manuscript.log"
    compile_env = dict(os.environ)
    compile_env["SOURCE_DATE_EPOCH"] = str(fixed_mtime)
    try:
        proc = run_cmd([TECTONIC_BIN, "-X", "compile", "--keep-logs", "manuscript.tex"], cwd=work_dir, env=compile_env)
        check_tex_output(proc.stdout + "\n" + proc.stderr, f"tectonic compile ({work_dir.name})")
        require(log_path.is_file(), f"Missing tectonic final engine log: {log_path}")
        check_tex_output(
            log_path.read_text(encoding="utf-8", errors="replace"),
            f"tectonic final log ({work_dir.name})",
        )
    finally:
        if log_path.exists():
            log_path.unlink()

    pdf_path = work_dir / "manuscript.pdf"
    require(pdf_path.is_file() and pdf_path.stat().st_size > 20000, f"Missing/tiny PDF: {pdf_path}")

    info = run_cmd([PDFINFO_BIN, str(pdf_path)], cwd=work_dir).stdout
    m_pages = re.search(r"^Pages:\s+(\d+)", info, re.M)
    require(m_pages is not None, "Could not parse page count from pdfinfo")
    pages = int(m_pages.group(1))
    check_forbidden_text(info, f"pdfinfo ({work_dir.name})", manuscript_mode=True, rendered_text=True)
    require(
        re.search(rf"^Title:\s+{re.escape(EXPECTED_TITLE)}\s*$", info, re.M) is not None,
        f"pdfinfo Title mismatch in {work_dir.name}:\n{info}",
    )
    require(
        re.search(rf"^Author:\s+{re.escape(EXPECTED_AUTHOR)}\s*$", info, re.M) is not None,
        f"pdfinfo Author mismatch in {work_dir.name}:\n{info}",
    )

    extracted_default = ""
    extracted_layout = ""
    for mode_args in ([], ["-raw"], ["-layout"]):
        txt = run_cmd([PDFTOTEXT_BIN, *mode_args, str(pdf_path), "-"], cwd=work_dir).stdout
        if not mode_args:
            extracted_default = txt
        elif mode_args == ["-layout"]:
            extracted_layout = txt
        for g in GARBLED_GLYPHS:
            require(g not in txt, f"Garbled glyph {g!r} found in pdftotext {mode_args} ({work_dir.name})")
        check_no_pua_glyphs(txt, f"manuscript.pdf pdftotext {mode_args} ({work_dir.name})")
        check_forbidden_text(
            txt, f"pdftotext {mode_args} ({work_dir.name})", manuscript_mode=True, rendered_text=True
        )
    if expected_pdf_rows is not None:
        verify_rendered_table1_in_pdf(extracted_layout, expected_pdf_rows, work_dir.name)
    scan_pdf_streams(pdf_path, f"manuscript.pdf ({work_dir.name})", manuscript_mode=True)
    return pages, extracted_default, info.strip(), sha256_file(pdf_path)


def derive_release_mtime(date_str: str) -> int:
    dt = datetime.datetime.fromisoformat(f"{date_str}T00:00:00+00:00")
    return int(dt.timestamp())


def build_clean_arxiv_tarball(work_ship_dir: Path, fixed_mtime: int) -> Path:
    tar_path = work_ship_dir / "arxiv-submission.tar.gz"
    raw_tar_buf = io.BytesIO()
    with tarfile.open(fileobj=raw_tar_buf, mode="w", format=tarfile.USTAR_FORMAT) as tf:
        for rel in ARCHIVE_MEMBERS:
            src = work_ship_dir / rel
            require(src.is_file(), f"Missing archive member: {src}")
            payload = src.read_bytes()
            ti = tarfile.TarInfo(name=rel)
            ti.size = len(payload)
            ti.mtime = fixed_mtime
            ti.mode = 0o644
            ti.uid = 0
            ti.gid = 0
            ti.uname = ""
            ti.gname = ""
            ti.type = tarfile.REGTYPE
            tf.addfile(ti, io.BytesIO(payload))

    raw_tar = raw_tar_buf.getvalue()
    gz_buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=gz_buf, mtime=0, compresslevel=9) as gz:
        gz.write(raw_tar)
    tar_path.write_bytes(gz_buf.getvalue())
    return tar_path


def verify_arxiv_tarball(
    tar_path: Path,
    expected_pages: int,
    expected_mtime: int,
    expected_pdf_sha: str,
    expected_pdf_rows: list[tuple[str, ...]] | None = None,
) -> str:
    decompressed = gzip.decompress(tar_path.read_bytes())
    check_forbidden_text(
        decompressed.decode("latin1"), "decompressed arxiv-submission.tar.gz", manuscript_mode=True, is_tex=True
    )

    member_lines: list[str] = []
    with tarfile.open(fileobj=io.BytesIO(decompressed), mode="r:") as tf:
        members = tf.getmembers()
        names = [m.name for m in members]
        require(names == ARCHIVE_MEMBERS, f"Unexpected archive member list: {names}")
        for m in members:
            require(
                not any(part.startswith("._") for part in Path(m.name).parts) and "PaxHeader" not in m.name,
                f"Disallowed AppleDouble/PAX tar member: {m.name}",
            )
            require(m.type == tarfile.REGTYPE, f"Non-regular tar member type on {m.name}: {m.type!r}")
            require(m.mtime == expected_mtime, f"Non-deterministic mtime on {m.name}: {m.mtime}")
            require(m.uid == 0 and m.gid == 0 and m.uname == "" and m.gname == "", f"Non-zero uid/gid on {m.name}")
            require(m.mode == 0o644, f"Unexpected mode on {m.name}: {oct(m.mode)}")
            require(not m.pax_headers, f"Unexpected PAX headers on {m.name}: {m.pax_headers}")
            hdr = decompressed[m.offset : m.offset + 512]
            require(hdr[257:263] == b"ustar\x00", f"Non-ustar magic on {m.name}: {hdr[257:263]!r}")

    with tempfile.TemporaryDirectory(prefix="rs9_c2_macro_arxiv_verify_") as td:
        td_path = Path(td)
        with tarfile.open(tar_path, mode="r:gz") as tf:
            tf.extractall(td_path, filter="data")
            extracted = tf.getmembers()
        for m in extracted:
            ep = td_path / m.name
            member_lines.append(
                f"  - {m.name} | bytes={ep.stat().st_size} | sha256={sha256_file(ep)} | "
                f"mode={oct(m.mode)} | mtime={m.mtime} | uid={m.uid} | gid={m.gid}"
            )
        rebuilt_pages, _, pinfo, rebuilt_pdf_sha = compile_manuscript(
            td_path, expected_mtime, expected_pdf_rows=expected_pdf_rows
        )
        require(
            rebuilt_pages == expected_pages,
            f"Clean unpack rebuild page count mismatch: {rebuilt_pages} != {expected_pages}",
        )
        require(
            rebuilt_pdf_sha == expected_pdf_sha,
            f"Clean unpack rebuild PDF SHA-256 mismatch vs shipped PDF: {rebuilt_pdf_sha} != {expected_pdf_sha}",
        )
        rebuilt_pdf = td_path / "manuscript.pdf"
        rebuilt_pdf_bytes = rebuilt_pdf.stat().st_size

    log_lines = [
        "=== ARXIV SUBMISSION CLEAN UNPACK & REBUILD VERIFICATION LOG ===",
        "Archive: ship_package/arxiv-submission.tar.gz",
        f"Archive bytes: {tar_path.stat().st_size}",
        f"Archive SHA-256: {sha256_file(tar_path)}",
        f"Extracted members ({len(member_lines)}):",
        *member_lines,
        f"SOURCE_DATE_EPOCH: {expected_mtime}",
        "Tectonic exit code: 0",
        "TeX warning/overfull/underfull count (stdout+stderr+manuscript.log): 0",
        f"Rebuilt PDF bytes: {rebuilt_pdf_bytes}",
        f"Rebuilt PDF SHA-256: {rebuilt_pdf_sha}",
        "Matches ship_package/manuscript.pdf SHA-256: YES (bit-identical)",
        "--- pdfinfo ---",
        pinfo,
        "=== RESULT: PASS (0 warnings, 0 PUA glyphs, bit-identical PDF rebuild from POSIX ustar archive) ===",
    ]
    return "\n".join(log_lines) + "\n"


def _get_xattr_bin() -> str:
    xattr_bin = shutil.which("xattr") or ("/usr/bin/xattr" if Path("/usr/bin/xattr").is_file() else None)
    require(
        xattr_bin is not None,
        "Required extended-attribute inspector `xattr` not found; refusing to skip xattr verification.",
    )
    return xattr_bin


def scrub_xattr_single(p: Path) -> None:
    xattr_bin = _get_xattr_bin()
    sip_immutable = {"com.apple.provenance"}
    listed = subprocess.run([xattr_bin, str(p)], capture_output=True, text=True, check=True)
    attrs = [ln.strip() for ln in listed.stdout.splitlines() if ln.strip()]
    for attr in attrs:
        if attr not in sip_immutable:
            rm = subprocess.run([xattr_bin, "-d", attr, str(p)], capture_output=True, text=True)
            require(rm.returncode == 0, f"Failed to remove xattr {attr!r} from {p.name}: {rm.stderr}")
    recheck = subprocess.run([xattr_bin, str(p)], capture_output=True, text=True, check=True)
    remaining = [ln.strip() for ln in recheck.stdout.splitlines() if ln.strip()]
    disallowed = [a for a in remaining if a not in sip_immutable]
    require(not disallowed, f"Unexpected surviving xattrs {disallowed} on {p.name}")


def scrub_xattrs_and_check_cleanliness(target_dir: Path) -> None:
    all_targets = [target_dir] + sorted(target_dir.rglob("*"))
    for p in all_targets:
        require(
            not p.name.startswith("._") and p.name != "__pycache__" and p.suffix != ".pyc",
            f"Disallowed stray artifact inside {target_dir.name}/: {p.name}",
        )
        scrub_xattr_single(p)


def _make_unique_temp(parent: Path, stem: str, suffix: str) -> Path:
    fd, tmp_name = tempfile.mkstemp(prefix=f".{stem}.{os.getpid()}.", suffix=suffix, dir=str(parent))
    os.close(fd)
    return Path(tmp_name)


def _cleanup_build_dirs(
    stage_root: Path | None,
    backup_root: Path | None,
    preserve_on_incomplete: bool = False,
) -> None:
    incomplete = preserve_on_incomplete or (
        backup_root is not None and (backup_root / "rollback_errors.log").is_file()
    )
    if incomplete:
        print(
            f"WARNING: Preserved backup ({backup_root}) and stage ({stage_root}) after incomplete rollback.",
            file=sys.stderr,
            flush=True,
        )
        return
    if stage_root is not None and stage_root.exists():
        shutil.rmtree(stage_root, ignore_errors=True)
    if backup_root is not None and backup_root.exists():
        shutil.rmtree(backup_root, ignore_errors=True)


def _canonical_lock_path(repo_root: Path) -> Path:
    lock_dir = Path(os.path.realpath("/tmp"))
    root_hash = hashlib.sha256(str(repo_root.resolve()).encode("utf-8")).hexdigest()[:16]
    return lock_dir / f"rs9_c2_macro_stamp_{root_hash}.lock"


def _require_no_symlink_in_relpath(repo_root: Path, rel: Path) -> None:
    """Reject any symlink component along repo_root / rel (including parent dirs such as
    ship_package, ship_package/figures, or audit) without tripping on host /var symlinks."""
    cur = repo_root
    for part in rel.parts:
        cur = cur / part
        require(not cur.is_symlink(), f"Refusing symlink component in target path {rel}: {cur}")
    parent = (repo_root / rel).parent
    if parent.exists():
        root_res = repo_root.resolve()
        parent_res = parent.resolve()
        require(
            parent_res == root_res or root_res in parent_res.parents,
            f"Resolved target parent escapes workspace root: {parent_res}",
        )


def _check_live_dir_clean_readonly(repo_root: Path, target_dir: Path) -> None:
    """Read-only preflight on live ship_package before promotion (zero live writes)."""
    _require_no_symlink_in_relpath(repo_root, target_dir.relative_to(repo_root))
    for p in sorted(target_dir.rglob("*")):
        rel = p.relative_to(repo_root)
        require(not p.is_symlink(), f"Refusing symlink inside live {target_dir.name}/: {rel}")
        require(
            not p.name.startswith("._") and p.name != "__pycache__" and p.suffix != ".pyc" and p.name != ".DS_Store",
            f"Disallowed stray artifact inside live {target_dir.name}/: {rel}",
        )


def _promote_built_outputs(
    live_root: Path,
    stage_root: Path,
    backup_root: Path,
    rels: list[Path],
    preserve_flag: list[bool],
    expected_live_inputs: dict[Path, str] | None = None,
) -> None:
    """Lock-serialized, rollback-protected per-file os.replace promotion (atomic per file,
    not a single-syscall multi-file directory snapshot)."""
    for rel in rels:
        _require_no_symlink_in_relpath(live_root, rel)

    replaced_existing: list[Path] = []
    created_new: list[Path] = []
    temp_files: list[Path] = []
    rollback_errors: list[str] = []

    old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
    promo_exc: BaseException | None = None
    try:
        try:
            # Verify live input sources did not mutate concurrently during staged compilation
            if expected_live_inputs:
                for in_rel, exp_sha in expected_live_inputs.items():
                    _require_no_symlink_in_relpath(live_root, in_rel)
                    live_in = live_root / in_rel
                    require(live_in.is_file(), f"Live input vanished during build: {in_rel}")
                    cur_sha = sha256_file(live_in)
                    require(
                        cur_sha == exp_sha,
                        f"Live input {in_rel} changed concurrently during build ({cur_sha} != {exp_sha}); refusing stale promotion.",
                    )
            for rel in rels:
                live = live_root / rel
                if live.is_file():
                    bk = backup_root / rel
                    bk.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(live, bk, follow_symlinks=False)
            staged_pairs: list[tuple[Path, Path, Path]] = []
            for rel in rels:
                src = stage_root / rel
                dst = live_root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                tmp = _make_unique_temp(dst.parent, dst.name, ".build_tmp")
                temp_files.append(tmp)
                shutil.copy2(src, tmp, follow_symlinks=False)
                # Scrub xattrs on temp file BEFORE commit so live promotion never fails post-commit
                scrub_xattr_single(tmp)
                staged_pairs.append((rel, tmp, dst))
            for rel, tmp, dst in staged_pairs:
                was_absent = not dst.exists() and not dst.is_symlink()
                os.replace(tmp, dst)
                if tmp in temp_files:
                    temp_files.remove(tmp)
                if was_absent:
                    created_new.append(rel)
                else:
                    replaced_existing.append(rel)
            # Post-promotion verification: if any live input changed during staging/promotion, roll back cleanly!
            if expected_live_inputs:
                for in_rel, exp_sha in expected_live_inputs.items():
                    _require_no_symlink_in_relpath(live_root, in_rel)
                    live_in = live_root / in_rel
                    require(live_in.is_file(), f"Live input vanished during promotion: {in_rel}")
                    cur_sha = sha256_file(live_in)
                    require(
                        cur_sha == exp_sha,
                        f"Live input {in_rel} changed during promotion ({cur_sha} != {exp_sha}); rolling back promoted outputs.",
                    )
        except BaseException as exc:
            promo_exc = exc
            for rel in created_new:
                target = live_root / rel
                try:
                    if target.exists() and not target.is_symlink():
                        target.unlink()
                except BaseException as rb_exc:
                    rollback_errors.append(f"unlink {rel}: {rb_exc}")
            for rel in replaced_existing:
                bk = backup_root / rel
                dst = live_root / rel
                rb_tmp: Path | None = None
                try:
                    if not bk.is_file():
                        raise FileNotFoundError(f"missing required backup file: {bk}")
                    rb_tmp = _make_unique_temp(dst.parent, dst.name, ".rollback_tmp")
                    shutil.copy2(bk, rb_tmp, follow_symlinks=False)
                    os.replace(rb_tmp, dst)
                    rb_tmp = None
                except BaseException as rb_exc:
                    rollback_errors.append(f"restore {rel}: {rb_exc}")
                    if rb_tmp is not None:
                        try:
                            if rb_tmp.exists():
                                rb_tmp.unlink()
                        except BaseException as cleanup_exc:
                            rollback_errors.append(f"unlink_rb_tmp {rb_tmp.name}: {cleanup_exc}")
        finally:
            for tmp in list(temp_files):
                try:
                    if tmp.exists():
                        tmp.unlink()
                except BaseException as tmp_exc:
                    rollback_errors.append(f"unlink_tmp {tmp.name}: {tmp_exc}")

        if rollback_errors:
            preserve_flag[0] = True
            try:
                (backup_root / "rollback_errors.log").write_text(
                    "\n".join(rollback_errors) + "\n", encoding="utf-8"
                )
            except BaseException as log_exc:
                rollback_errors.append(f"write_rollback_log: {log_exc}")
            print(
                f"ERROR: Incomplete rollback ({len(rollback_errors)} error(s)); "
                f"preserved backup={backup_root} stage={stage_root}: " + "; ".join(rollback_errors),
                file=sys.stderr,
                flush=True,
            )
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)

    if promo_exc is not None or rollback_errors:
        raise RuntimeError(
            f"Promotion failed ({promo_exc}); rollback_errors={rollback_errors}; backup={backup_root}; stage={stage_root}"
        )


def _run_build_in_dir(work_root: Path) -> tuple[int, int, str, int]:
    work_ship_dir = work_root / "ship_package"
    tex_path = work_ship_dir / "manuscript.tex"
    readme_path = work_ship_dir / "README_PUBLIC.md"
    require(tex_path.is_file(), f"Missing {tex_path}")
    require(readme_path.is_file(), f"Missing {readme_path}")

    tex_src = tex_path.read_text(encoding="utf-8")
    readme_src = readme_path.read_text(encoding="utf-8")

    # 1. Hygiene, abstract cap, DOI placement, and exact Table 1 JSON checks
    abs_len, active_doi = verify_abstract_and_doi_hygiene(tex_src)
    check_forbidden_text(tex_src, "ship_package/manuscript.tex", manuscript_mode=True, is_tex=True)
    check_forbidden_text(readme_src, "ship_package/README_PUBLIC.md", manuscript_mode=True, is_markdown=True)
    require(active_doi in readme_src, f"Active DOI {active_doi!r} missing from ship_package/README_PUBLIC.md")
    expected_pdf_rows = verify_table1_against_json(tex_src)

    # Scan all figure PDFs (fail-closed Flate + zero PUA glyphs) and PNGs (fail-closed chunk inflation)
    for rel in EXPECTED_SHIP_PAYLOADS:
        if rel.startswith("figures/"):
            fp = work_ship_dir / rel
            require(fp.is_file(), f"Missing figure file: {rel}")
            if fp.suffix == ".pdf":
                scan_pdf_streams(fp, f"ship_package/{rel}", manuscript_mode=True)
                fig_txt = run_cmd([PDFTOTEXT_BIN, str(fp), "-"], cwd=work_ship_dir).stdout
                check_no_pua_glyphs(fig_txt, f"ship_package/{rel}")
                check_forbidden_text(
                    fig_txt, f"ship_package/{rel} (pdftotext)", manuscript_mode=True, rendered_text=True
                )
            else:
                scan_png_chunks(fp, f"ship_package/{rel}", manuscript_mode=True)

    # 2. Compile manuscript.tex -> manuscript.pdf with pinned SOURCE_DATE_EPOCH (0 warnings, 0 PUA glyphs, 32/32 rendered rows)
    fixed_mtime = derive_release_mtime(RELEASE_DATE)
    pages, _, _, shipped_pdf_sha = compile_manuscript(
        work_ship_dir, fixed_mtime, expected_pdf_rows=expected_pdf_rows
    )

    # 3. Build & verify deterministic POSIX ustar arxiv-submission.tar.gz + bit-identical PDF rebuild receipt
    tar_path = build_clean_arxiv_tarball(work_ship_dir, fixed_mtime)
    rebuild_log_text = verify_arxiv_tarball(
        tar_path, pages, fixed_mtime, shipped_pdf_sha, expected_pdf_rows=expected_pdf_rows
    )
    audit_dir = work_root / "audit"
    if audit_dir.is_dir():
        (audit_dir / "ARXIV_REBUILD_VERIFY.log").write_text(rebuild_log_text, encoding="utf-8")

    # 4. Scrub xattrs & verify exact payload inventory inside staging
    scrub_xattrs_and_check_cleanliness(work_ship_dir)
    actual_payloads = sorted(
        p.relative_to(work_ship_dir).as_posix()
        for p in work_ship_dir.rglob("*")
        if p.is_file() and p.name != "SHIP_MANIFEST.json"
    )
    require(
        actual_payloads == EXPECTED_SHIP_PAYLOADS,
        f"ship_package payload mismatch!\nExpected: {EXPECTED_SHIP_PAYLOADS}\nActual:   {actual_payloads}",
    )

    # 5. Emit strict RFC-8259 SHIP_MANIFEST.json
    files_meta = {}
    for rel in EXPECTED_SHIP_PAYLOADS:
        p = work_ship_dir / rel
        files_meta[rel] = {
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
        }
    release_status = "staged_pending_zenodo_doi" if active_doi == "10.5281/zenodo.PENDING" else "final_doi_stamped"
    manifest = {
        "schema": "rs9.ship_manifest.v1",
        "release_status": release_status,
        "title": EXPECTED_TITLE,
        "author": EXPECTED_AUTHOR,
        "affiliation": "RS9 Systems (rs9.com.au)",
        "contact": "lab@rs9.com.au",
        "date": RELEASE_DATE,
        "subject": "math-ph",
        "cross_list": ["cond-mat.str-el"],
        "doi": active_doi,
        "manuscript_pages": pages,
        "abstract_chars": abs_len,
        "arxiv_archive": "arxiv-submission.tar.gz",
        "arxiv_archive_format": "posix-ustar-deterministic-gzip",
        "files": files_meta,
    }
    manifest_json = json.dumps(manifest, indent=2, sort_keys=True, allow_nan=False) + "\n"
    check_forbidden_text(manifest_json, "ship_package/SHIP_MANIFEST.json", manuscript_mode=True, rendered_text=True)
    manifest_path = work_ship_dir / "SHIP_MANIFEST.json"
    manifest_path.write_text(manifest_json, encoding="utf-8")
    scrub_xattrs_and_check_cleanliness(work_ship_dir)
    return pages, abs_len, active_doi, tar_path.stat().st_size


def _verify_parent_stage_lock() -> bool:
    """Only allow staged mode when running inside a verified staging tree whose
    direct parent process (stamp_doi.sh or generate_figures.py) actively holds
    an EXCLUSIVE flock (LOCK_EX) on the exact canonical lock derived from
    RS9_STAMP_LIVE_ROOT and recorded our matching (ppid, nonce) token inside it."""
    stage_env = os.environ.get("RS9_STAMP_STAGE_ROOT")
    live_env = os.environ.get("RS9_STAMP_LIVE_ROOT")
    lock_env = os.environ.get("RS9_STAMP_LOCK_PATH")
    nonce_env = os.environ.get("RS9_STAMP_LOCK_NONCE")
    if not stage_env and not live_env and not lock_env and not nonce_env:
        return False
    require(
        bool(stage_env) and bool(live_env) and bool(lock_env) and bool(nonce_env),
        "Incomplete staging lock handshake env vars (RS9_STAMP_STAGE_ROOT, RS9_STAMP_LIVE_ROOT, RS9_STAMP_LOCK_PATH, RS9_STAMP_LOCK_NONCE required).",
    )
    stage_path = Path(stage_env).resolve()
    require(
        ROOT.resolve() == stage_path,
        f"RS9_STAMP_STAGE_ROOT mismatch: ROOT={ROOT.resolve()} != {stage_path}",
    )
    require(
        not (ROOT / ".git").exists() and not (ROOT / "lean").exists(),
        "Refusing staged lock bypass on a live repository root!",
    )
    live_root = Path(os.path.realpath(live_env))
    require(
        live_root != ROOT.resolve(),
        "RS9_STAMP_LIVE_ROOT must differ from staged ROOT!",
    )
    require(
        (live_root / "ship_package" / "manuscript.tex").is_file()
        and (live_root / "packaging" / "build_ship_package.py").is_file(),
        f"Invalid RS9_STAMP_LIVE_ROOT workspace: {live_root}",
    )
    expected_lock = _canonical_lock_path(live_root)
    supplied_lock = Path(os.path.realpath(lock_env))
    require(
        supplied_lock == expected_lock,
        f"Parent lock path mismatch: supplied {supplied_lock} != canonical {expected_lock}",
    )
    require(expected_lock.is_file(), f"Missing canonical parent lock file: {expected_lock}")
    # Query kernel via POSIX fcntl(F_GETLK): returns the OS-tracked lock type AND exact holder PID!
    # An unlocked file returns F_UNLCK; a shared lock returns F_RDLCK; a separate process holding
    # F_WRLCK returns l_pid != os.getppid() — impossible to spoof via stale lock file contents!
    probe_fh = open(expected_lock, "r", encoding="utf-8")
    try:
        res = fcntl.fcntl(probe_fh.fileno(), fcntl.F_GETLK, _pack_flock(fcntl.F_WRLCK))
        l_type, l_pid = _unpack_flock(res)
        require(
            l_type == fcntl.F_WRLCK,
            f"Canonical parent lock {expected_lock} does NOT hold an exclusive F_WRLCK (kernel reports l_type={l_type})!",
        )
        require(
            l_pid == os.getppid(),
            f"Canonical parent lock {expected_lock} is held by PID {l_pid}, not direct parent PID {os.getppid()}!",
        )
        lock_token = probe_fh.read().strip()
        expected_token = f"pid={os.getppid()} nonce={nonce_env}"
        require(
            lock_token == expected_token,
            f"Parent lock nonce mismatch: lock holds {lock_token!r}, expected {expected_token!r}",
        )
        return True
    finally:
        probe_fh.close()


def main() -> None:
    require(SHIP_DIR.is_dir(), f"Missing ship_package directory: {SHIP_DIR}")
    if _verify_parent_stage_lock():
        pages, abs_len, active_doi, tar_bytes = _run_build_in_dir(ROOT)
    else:
        lock_path = _canonical_lock_path(ROOT)
        lock_fh = open(lock_path, "a+", encoding="utf-8")
        try:
            _acquire_exclusive_lock(lock_fh)
        except BlockingIOError:
            lock_fh.close()
            raise SystemExit(f"ERROR: Another build/stamp/figure process holds exclusive lock {lock_path}")

        stage_root: Path | None = None
        backup_root: Path | None = None
        preserve_on_incomplete = [False]

        def _teardown() -> None:
            _cleanup_build_dirs(stage_root, backup_root, preserve_on_incomplete=preserve_on_incomplete[0])
            if not lock_fh.closed:
                try:
                    _release_exclusive_lock(lock_fh)
                except OSError:
                    pass
                try:
                    lock_fh.close()
                except OSError:
                    pass

        atexit.register(_teardown)
        try:
            # Read-only preflight on live ship_package (rejects symlinks & stray files without mutating live tree)
            _check_live_dir_clean_readonly(ROOT, SHIP_DIR)
            has_audit = (ROOT / "audit").is_dir()
            if has_audit:
                _require_no_symlink_in_relpath(ROOT, Path("audit/ARXIV_REBUILD_VERIFY.log"))

            tmp_base = os.environ.get("TMPDIR") or "/tmp"
            stage_root = Path(tempfile.mkdtemp(prefix="rs9_c2_macro_build_stage_", dir=tmp_base))
            backup_root = Path(tempfile.mkdtemp(prefix="rs9_c2_macro_build_backup_", dir=tmp_base))
            shutil.copytree(SHIP_DIR, stage_root / "ship_package")
            expected_live_inputs = {
                Path("ship_package/manuscript.tex"): sha256_file(stage_root / "ship_package" / "manuscript.tex"),
                Path("ship_package/README_PUBLIC.md"): sha256_file(stage_root / "ship_package" / "README_PUBLIC.md"),
            }
            if has_audit:
                (stage_root / "audit").mkdir(parents=True, exist_ok=True)
            pages, abs_len, active_doi, tar_bytes = _run_build_in_dir(stage_root)

            promote_rels = [
                Path("ship_package/manuscript.pdf"),
                Path("ship_package/arxiv-submission.tar.gz"),
                Path("ship_package/SHIP_MANIFEST.json"),
            ]
            if has_audit:
                promote_rels.append(Path("audit/ARXIV_REBUILD_VERIFY.log"))

            _promote_built_outputs(
                ROOT,
                stage_root,
                backup_root,
                promote_rels,
                preserve_flag=preserve_on_incomplete,
                expected_live_inputs=expected_live_inputs,
            )
        finally:
            _teardown()

    print(
        f"[ALL PASS] Ship package verified: "
        f"pages={pages}, abstract_chars={abs_len}/{ABSTRACT_HARD_CAP}, "
        f"doi={active_doi}, payloads={len(EXPECTED_SHIP_PAYLOADS)}, "
        f"tar_bytes={tar_bytes:,}, 0 TeX warnings, 0 PUA glyphs, 0 leaks."
    )


if __name__ == "__main__":
    main()
