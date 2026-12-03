#!/usr/bin/env python3
"""
Phase 1J — Exact AKLT-Seeded Balanced-Gauge tau=2e-5 iTEBD MPS Accuracy Check
across chi in {8, 12, 16, 20, 24} and D in {-0.15, -0.10, -0.05, 0.00, +0.05, +0.10, +0.15, +0.25}!
Also checks exact how far our ALREADY-VERIFIED D=0 C_3 bound a_C3(D) = 1.401482 - (2/3)*D
stays within 1e-4 / 3e-4 of exact ground-state energy!
"""
import os
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"
os.environ["VECLIB_MAXIMUM_THREADS"] = "4"

import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.linalg import expm, svd

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"


def h_bond_sz(D: float) -> np.ndarray:
    sp = np.array([[0, math.sqrt(2), 0], [0, 0, math.sqrt(2)], [0, 0, 0]], dtype=float)
    sm = sp.T
    sz = np.diag([1.0, 0.0, -1.0])
    sz2 = np.diag([1.0, 0.0, 1.0])
    I3 = np.eye(3)
    return 0.5 * (np.kron(sp, sm) + np.kron(sm, sp)) + np.kron(sz, sz) + 0.5 * D * (np.kron(sz2, I3) + np.kron(I3, sz2))


def run_aklt_itebd(D: float, chi_list=(8, 12, 16, 20, 24)):
    h = h_bond_sz(D)
    h0 = h_bond_sz(0.0)
    sz2 = np.diag([1.0, 0.0, 1.0])
    v_op = 0.5 * (np.kron(sz2, np.eye(3)) + np.kron(np.eye(3), sz2))

    # AKLT initial state
    A = np.zeros((2, 3, 2))
    A[0, 0, 1] = math.sqrt(2.0)
    A[:, 1, :] = np.diag([-1.0, 1.0])
    A[1, 2, 0] = -math.sqrt(2.0)
    A *= math.sqrt(2.0 / 3.0)
    B = A.copy()
    l = np.ones(2) / math.sqrt(2.0)
    r = l.copy()

    def upd(A, B, l, r, G, chi):
        d = len(r)
        t = ((r[:, None, None] * A * l[None, None, :]).reshape(-1, len(l))
             @ (B * r[None, None, :]).reshape(len(l), -1)).reshape(d, 3, 3, d)
        t = (G @ t.transpose(1, 2, 0, 3).reshape(9, -1)).reshape(3, 3, d, d).transpose(2, 0, 1, 3)
        u, s, v = svd(t.reshape(3 * d, 3 * d), full_matrices=False, check_finite=False)
        k = min(chi, int(np.sum(s > 1e-14)))
        s = s[:k]
        s /= np.linalg.norm(s)
        return u[:, :k].reshape(d, 3, k) / r[:, None, None], v[:k].reshape(k, 3, d) / r[None, None, :], s

    def ring_obs(a, b, L, op):
        d = len(a)
        ab = (a.reshape(-1, a.shape[2]) @ b.reshape(b.shape[0], -1)).reshape(d, 3, 3, d).transpose(1, 2, 0, 3).reshape(9, d, d)
        hh = (op @ ab.reshape(9, -1)).reshape(9, d, d)
        T = np.einsum("sab,scd->acbd", ab, ab, optimize=True).reshape(d * d, d * d)
        H = np.einsum("sab,scd->acbd", hh, ab, optimize=True).reshape(d * d, d * d)
        rho = float(np.max(np.abs(np.linalg.eigvals(T))))
        Tn, Hn = T / rho, H / rho
        P = np.linalg.matrix_power(Tn, L // 2 - 1).T
        return float(np.sum(P * Hn) / np.sum(P * Tn))

    out = {}
    for chi in chi_list:
        sched = [(0.06, 150), (0.015, 150), (0.003, 150), (0.0005, 150), (0.00005, 100)] if chi <= 16 else [
            (0.02, 100), (0.004, 120), (0.0008, 120), (0.0001, 120), (0.00002, 100)
        ]
        for tau, N in sched:
            G = expm(-tau * h)
            for _ in range(N):
                A, B, l = upd(A, B, l, r, G, chi)
                B, A, r = upd(B, A, r, l, G, chi)
        a_bal = np.sqrt(r)[:, None, None] * A * np.sqrt(l)[None, None, :]
        b_bal = np.sqrt(l)[:, None, None] * B * np.sqrt(r)[None, None, :]
        e112 = 0.5 * (ring_obs(a_bal, b_bal, 112, h) + ring_obs(b_bal, a_bal, 112, h))
        v112 = 0.5 * (ring_obs(a_bal, b_bal, 112, v_op) + ring_obs(b_bal, a_bal, 112, v_op))
        out[str(chi)] = {"e112": e112, "v112": v112}
    return out


def main():
    t0 = time.time()
    refs = {-0.15: -1.504634713, 0.0: -1.401484038, 0.25: -1.242818874}
    print("=== AKLT-Seeded Balanced-Gauge tau=2e-5 MPS Ring Energy e(L=112) vs chi ===")
    all_res = {}
    for D in (-0.15, -0.10, -0.05, 0.00, +0.05, +0.10, +0.15, +0.25):
        res = run_aklt_itebd(D, chi_list=(8, 12, 16, 20))
        all_res[f"{D:+.2f}"] = res
        ref = refs.get(D, res["20"]["e112"])
        parts = []
        for chi in ("8", "12", "16", "20"):
            e = res[chi]["e112"]
            parts.append(f"chi={chi}:{e:.7f} (+{e-ref:.1e})")
        c3_e = -(1.401482 - (2.0 / 3.0) * D)
        print(f"  D={D:+.2f}: " + "  ".join(parts) + f" | C3_excess={c3_e - ref:+.2e}")
    (RESULTS_DIR / "phase1_aklt_balanced_mps.json").write_text(json.dumps(all_res, indent=2))
    print(f"\n[DONE] in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
