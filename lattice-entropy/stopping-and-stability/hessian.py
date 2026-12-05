from hessian_fn import kappa
import json
out = []
for sig in (0.3, 0.5, 0.7, 1.0, 1.5, 2.0, 3.0, 4.0):
    for m in (0.0, 0.25, 0.5):
        r = kappa(sig, m); out.append(r)
        print(f"σ={sig} m={m}: κ_max={r['kappa_max']:.5f} κ_min={r['kappa_min']:.5f} (v=0 だと {r['kappa_max_v0']:.4f}) ker={r['ker_dim_T(定数を除く)']} τmin={r['tau_min_kept']:.2e} 次数の重み={r['max方向の多項式次数の重み(0..8)']}")
json.dump(out, open("hessian.json", "w"), ensure_ascii=False, indent=1); print("7/12 =", 7 / 12)
