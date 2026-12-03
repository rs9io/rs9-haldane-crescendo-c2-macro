#!/usr/bin/env python3
"""Exact int64 Cholesky + Gershgorin certification of tight open-chain ground-state
lower bounds E_shift = E_num / S_H (supporting S_H = 200 and S_H = 400) across ALL
34 archived Option A/B/C anchors D = p_D / S_H for the Spin-1 Heisenberg + D * (S^z)^2 chain.

Using endpoint-half site weights w = [1/2, 1, ..., 1, 1/2] on an L-site open chain
(m = L - 1 bonds), sliding the L-site window around ANY ring of length n >= L with
ANY axial seam g in {I, Rz, R4, Rx} subset O(2) covers every bond exactly m times
and every site with total weight (1/2) + (L - 2)*1 + (1/2) = m times. Because at
most one bond in an L-site window crosses the seam (n >= L) and g commutes with
(S^z)^2 while preserving S_i . S_{i+1}, each window is unitarily equivalent to the
untwisted open-chain Hamiltonian H_open(L, D).

Therefore, certifying
    B = scale * (H_open(L, p_D / S_H) + (m * E_num / S_H) * I) > I > 0
via exact overflow-checked int64 Cholesky (L_i64 L_i64^T vs S^2 (B - 2I)) and
Gershgorin bound ||R||_inf < S^2 proves rigorously:
    H_n(g, p_D / S_H) + (E_num / S_H) * n * I >= (n / (scale * m)) * I > 0
for EVERY ring length n >= L and EVERY axial seam g in {I, Rz, R4, Rx}!

We certify:
  - L = 4 (m = 3 bonds, dim = 81)  -> valid for all n >= 4 (used for n = 4, 5, 6)
  - L = 7 (m = 6 bonds, dim = 2187) -> valid for all n >= 7 (used for n = 7..14)

Run with `--check` to replay exact int64 Cholesky + Gershgorin verification across
all 34 archived entries in data/certified_open_cholesky_shifts.json without writing.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_S_H = 200

# Complete 34-anchor Option A/B/C shift inventory: (key, p_D, S_H)
DEFAULT_ANCHORS: list[tuple[str, int, int]] = [
    ("-30", -30, 200), ("-29", -29, 200), ("-28", -28, 200), ("-27", -27, 200),
    ("-26", -26, 200), ("-24", -24, 200), ("-22", -22, 200), ("-20", -20, 200),
    ("-18", -18, 200), ("-16", -16, 200), ("-13", -13, 200), ("-10", -10, 200),
    ("-5", -5, 200), ("0", 0, 200), ("5", 5, 200), ("10", 10, 200),
    ("15", 15, 200), ("20", 20, 200), ("23", 23, 200), ("25", 25, 200),
    ("28", 28, 200), ("30", 30, 200), ("33", 33, 200), ("36", 36, 200),
    ("39", 39, 200), ("42", 42, 200), ("44", 44, 200), ("45", 45, 200),
    ("46", 46, 200), ("47", 47, 200), ("48", 48, 200), ("49", 49, 200),
    ("50", 50, 200), ("-59_400", -59, 400),
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def verify_builder_against_kron(p_D: int, S_H: int = DEFAULT_S_H) -> None:
    """Independent cross-check of L=4 endpoint-half integer Hamiltonian vs explicit Kronecker matrices."""
    L = 4
    m = L - 1
    scale = 2 * S_H  # 1/2 * D * (2*S_H) = p_D (exact integer!)
    sz = np.diag([1.0, 0.0, -1.0])
    sp = np.array([[0.0, math.sqrt(2.0), 0.0], [0.0, 0.0, math.sqrt(2.0)], [0.0, 0.0, 0.0]])
    sm = sp.T
    sz2 = np.diag([1.0, 0.0, 1.0])
    I3 = np.eye(3)

    def kron_list(mats):
        out = mats[0]
        for mat in mats[1:]:
            out = np.kron(out, mat)
        return out

    bond = 0.5 * (np.kron(sp, sm) + np.kron(sm, sp)) + np.kron(sz, sz)
    H = np.zeros((3**L, 3**L), dtype=np.float64)
    for j in range(m):
        mats = [I3] * j + [bond] + [I3] * (L - 2 - j)
        H += kron_list(mats)
    D = p_D / S_H
    weights = [0.5] + [1.0] * (L - 2) + [0.5]
    for j, wj in enumerate(weights):
        mats = [I3] * L
        mats[j] = sz2
        H += (D * wj) * kron_list(mats)

    E_num = 2 * S_H  # arbitrary test shift = 2.0
    B_kron = np.rint(scale * (H + (m * E_num / S_H) * np.eye(3**L))).astype(np.int64)
    ev_kron = np.sort(np.linalg.eigvalsh(B_kron.astype(np.float64)))

    pw = [3**j for j in range(L)]
    B_dig = np.zeros((3**L, 3**L), dtype=np.int64)
    w2 = [1] + [2] * (L - 2) + [1]
    shift_int = 2 * m * E_num
    for code in range(3**L):
        x = code
        sz_v = []
        for _ in range(L):
            sz_v.append((x % 3) - 1)
            x //= 3
        zz = sum(sz_v[j] * sz_v[j + 1] for j in range(m))
        wsz2 = sum(w2[j] * sz_v[j] * sz_v[j] for j in range(L))
        B_dig[code, code] = shift_int + scale * zz + p_D * wsz2
        for j in range(m):
            if sz_v[j] < 1 and sz_v[j + 1] > -1:
                B_dig[code, code + pw[j] - pw[j + 1]] += scale
            if sz_v[j] > -1 and sz_v[j + 1] < 1:
                B_dig[code, code - pw[j] + pw[j + 1]] += scale
    ev_dig = np.sort(np.linalg.eigvalsh(B_dig.astype(np.float64)))
    diff = float(np.max(np.abs(ev_kron - ev_dig)))
    require(diff < 1e-10, f"Kron cross-check failed for p_D={p_D}, S_H={S_H}: diff={diff}")


def build_blocks(L: int):
    dim = 3**L
    blocks: dict[int, list[tuple[int, list[int]]]] = {}
    for code in range(dim):
        x = code
        sz = []
        for _ in range(L):
            sz.append((x % 3) - 1)
            x //= 3
        M = sum(sz)
        if M >= 0:
            blocks.setdefault(M, []).append((code, sz))
    return blocks


def certify_min_E_num(L: int, p_D: int, blocks: dict, S_H: int = DEFAULT_S_H) -> dict:
    """Find the tightest integer E_num (with E_shift = E_num / S_H) that passes
    exact overflow-checked int64 Cholesky + Gershgorin certification B > I > 0."""
    m = L - 1
    dim = 3**L
    pw = [3**j for j in range(L)]
    scale = 2 * S_H
    w2 = [1] + [2] * (L - 2) + [1]

    A0_blocks: dict[int, np.ndarray] = {}
    min_eig_all = float("inf")
    checked_dim = 0
    for M, items in sorted(blocks.items()):
        n = len(items)
        checked_dim += n if M == 0 else 2 * n
        idx_map = {code: i for i, (code, _) in enumerate(items)}
        A0 = np.zeros((n, n), dtype=np.int64)
        for i, (code, sz) in enumerate(items):
            zz = sum(sz[j] * sz[j + 1] for j in range(m))
            wsz2 = sum(w2[j] * sz[j] * sz[j] for j in range(L))
            A0[i, i] = scale * zz + p_D * wsz2
            for j in range(m):
                if sz[j] < 1 and sz[j + 1] > -1:
                    A0[i, idx_map[code + pw[j] - pw[j + 1]]] += scale
                if sz[j] > -1 and sz[j + 1] < 1:
                    A0[i, idx_map[code - pw[j] + pw[j + 1]]] += scale
        require(bool(np.array_equal(A0, A0.T)), f"Unshifted block M={M} not symmetric")
        A0_blocks[M] = A0
        ev0 = float(np.linalg.eigvalsh(A0.astype(np.float64))[0])
        if ev0 < min_eig_all:
            min_eig_all = ev0
    require(checked_dim == dim, f"Dimension accounting mismatch: {checked_dim} != {dim}")

    E_num_start = int(math.ceil((3.0 - min_eig_all) / (2 * m)))
    S = 1 << 20
    S2 = S * S

    for E_num in range(E_num_start, E_num_start + 10):
        shift_int = 2 * m * E_num
        require(S_H * shift_int == scale * m * E_num, "shift_int rational mismatch")
        ok = True
        worst_ratio = 0.0
        for M, A0 in A0_blocks.items():
            n = A0.shape[0]
            eye_i64 = np.eye(n, dtype=np.int64)
            A_minus_2I = A0 + (shift_int - 2) * eye_i64
            try:
                L_fp = np.linalg.cholesky(A_minus_2I.astype(np.float64))
            except np.linalg.LinAlgError:
                ok = False
                break
            L_i64 = np.rint(L_fp * S).astype(np.int64)
            max_L = int(np.max(np.abs(L_i64)))
            require(n * max_L * max_L < (1 << 62), f"int64 matmul overflow risk L={L}, p_D={p_D}, S_H={S_H}, M={M}")
            max_A2 = int(np.max(np.abs(A_minus_2I)))
            require(S2 * max_A2 < (1 << 62), f"int64 scaling overflow risk L={L}, p_D={p_D}, S_H={S_H}, M={M}")
            LLT = L_i64 @ L_i64.T
            R = S2 * A_minus_2I - LLT
            require(bool(np.array_equal(R, R.T)), "Residual R not symmetric")
            max_R = int(np.max(np.abs(R)))
            require(n * max_R < (1 << 62), "int64 row-sum overflow risk")
            max_row_l1 = int(np.max(np.sum(np.abs(R), axis=1)))
            if max_row_l1 >= S2:
                ok = False
                break
            ratio = max_row_l1 / S2
            if ratio > worst_ratio:
                worst_ratio = ratio
        if ok:
            e_open_per_bond = min_eig_all / (scale * m)
            return {
                "L": L,
                "m_bonds": m,
                "p_D": p_D,
                "S_H": S_H,
                "D": p_D / S_H,
                "E_num": E_num,
                "E_shift": E_num / S_H,
                "e_open_per_bond": e_open_per_bond,
                "margin_per_site": (E_num / S_H) + e_open_per_bond,
                "worst_gershgorin_ratio": worst_ratio,
                "certified_margin_lb_num": 1,
                "certified_margin_lb_den": scale * m,
            }
    raise RuntimeError(f"Failed to certify E_num for L={L}, p_D={p_D}, S_H={S_H}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true",
                    help="Read-only replay: re-certify all 34 archived shift entries and verify exact match")
    args = ap.parse_args()

    for p_test, sh_test in ((-30, 200), (0, 200), (25, 200), (50, 200), (-59, 400)):
        verify_builder_against_kron(p_test, sh_test)
    print("[OK] Explicit 81x81 Kronecker cross-checks passed for S_H=200 and S_H=400 (-59/400)")

    blocks4 = build_blocks(4)
    blocks7 = build_blocks(7)
    out_path = ROOT / "data" / "certified_open_cholesky_shifts.json"

    if args.check:
        saved = json.loads(out_path.read_text(encoding="utf-8"))["anchors"]
        expected_keys = {k for k, _, _ in DEFAULT_ANCHORS}
        require(set(saved.keys()) == expected_keys,
                f"Archived shift key mismatch: missing={sorted(expected_keys - set(saved))}, extra={sorted(set(saved) - expected_keys)}")
        for key, p_D, S_H in DEFAULT_ANCHORS:
            r4 = certify_min_E_num(4, p_D, blocks4, S_H=S_H)
            r7 = certify_min_E_num(7, p_D, blocks7, S_H=S_H)
            s_ent = saved[key]
            require(int(s_ent["L4"]["E_num"]) == int(r4["E_num"]) and int(s_ent["L4"]["S_H"]) == S_H,
                    f"L4 E_num mismatch at {key}: archived={s_ent['L4']['E_num']} vs replayed={r4['E_num']}")
            require(int(s_ent["L7"]["E_num"]) == int(r7["E_num"]) and int(s_ent["L7"]["S_H"]) == S_H,
                    f"L7 E_num mismatch at {key}: archived={s_ent['L7']['E_num']} vs replayed={r7['E_num']}")
        print(f"[CHECK PASS] Replayed & verified exact int64 Cholesky + Gershgorin shifts for ALL {len(DEFAULT_ANCHORS)}/34 archived entries (including -59_400)!")
        return

    results = {}
    print(f"\n{'key':>8} {'D':>8} | {'L=4 E_num/S_H':>15} {'margin':>8} | {'L=7 E_num/S_H':>15} {'margin':>8} {'gersh':>9}")
    print("-" * 82)
    for key, p_D, S_H in DEFAULT_ANCHORS:
        r4 = certify_min_E_num(4, p_D, blocks4, S_H=S_H)
        r7 = certify_min_E_num(7, p_D, blocks7, S_H=S_H)
        entry: dict = {"L4": r4, "L7": r7}
        if S_H != DEFAULT_S_H:
            entry = {"S_H": S_H, "p_D": p_D, "L4": r4, "L7": r7}
        results[key] = entry
        print(
            f"{key:>8} {p_D/S_H:>+8.4f} | "
            f"{r4['E_num']:>3d}/{S_H} ({r4['E_shift']:.4f}) {r4['margin_per_site']:>8.5f} | "
            f"{r7['E_num']:>3d}/{S_H} ({r7['E_shift']:.4f}) {r7['margin_per_site']:>8.5f} "
            f"{r7['worst_gershgorin_ratio']:>9.2e}"
        )

    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(
            {
                "S_H": DEFAULT_S_H,
                "method": "exact_int64_cholesky_gershgorin_endpoint_half_tiling",
                "anchors": results,
            },
            f,
            indent=2,
        )
    print(f"\nWrote {out_path} ({len(results)} anchors)")


if __name__ == "__main__":
    main()
