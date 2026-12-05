from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "stopping-and-stability"))
import lattice_laws as pk
import json, math, numpy as np
import stopfilter as sf
from stopfilter import Dist, gauss, unif, conv, scale, mixd, neg, shift, from_dict
ETA = 1 / 9; rows = []
def binom(n, q=0.5): return Dist(0, [math.comb(n, j) * q ** j * (1 - q) ** (n - j) for j in range(n + 1)], trim=1e-17)
def poisson(lam):
    n = int(lam + 12 * math.sqrt(lam) + 12); lp = [-lam + j * math.log(lam) - math.lgamma(j + 1) for j in range(n)]; return Dist(0, np.exp(lp), trim=1e-17)
def negbin(r, mean):
    q = mean / (mean + r); n = int(mean + 14 * math.sqrt(mean * (1 + mean / r)) + 20)
    lp = [math.lgamma(j + r) - math.lgamma(r) - math.lgamma(j + 1) + j * math.log(q) + r * math.log(1 - q) for j in range(n)]; return Dist(0, np.exp(lp), trim=1e-17)
def dlaplace(b, R=None):
    R = R or int(34 * b); x = np.arange(-R, R + 1); return Dist(-R, np.exp(-abs(x) / b))
def cosmod(sig, eps, Rs): g = gauss(sig, 0, Rs); return Dist(g.lo, g.p * (1 + eps * np.cos(2 * np.pi * g.xs() / 3)))
def herm(sig, eps, n, Rs):
    g = gauss(sig, 0, Rs); x = g.xs() / sig; h = {3: x ** 3 - 3 * x, 4: x ** 4 - 6 * x ** 2 + 3}[n]; return Dist(g.lo, np.clip(g.p * (1 + eps * h), 0, None))
def nfold(p, m):
    a = p
    for _ in range(m - 1): a = conv(a, p)
    return a
def dust(g, t, pts): return mixd([g, Dist(min(pts), np.bincount(np.array(pts) - min(pts)).astype(float))], [1 - t, t])
def row(id_, p1, p2=None, R=None, pair="iid", heavy=None, cls="", keep=True):
    iid = p2 is None; p2 = p1 if iid else p2
    if heavy is None: heavy = max(len(p1), len(p2)) <= 420
    r = sf.stop_filter(p1, p2, ETA, heavy=heavy); k = r["k"]
    rr = sf.sub(p1, p2); mpi = sf.dkb(rr, rr); dxx = sf.dkb(p1, p2)
    ratio = None
    if iid and dxx > 1e-5:
        m, sd = sf.mean_sd(p1); best = dxx
        for f in (0.5, 0.7, 0.85, 1.0, 1.2, 1.41, 2.0):
            for c in (0.0, 0.5):
                best = min(best, sf.dkb(p1, gauss(max(0.3, f * sd), m + c, 6.0)))
        ratio = best / dxx
    best_ = (ratio * dxx if ratio is not None else None)
    d = dict(id=id_, pair=pair, eta=ETA, R=R, k=k, e2_slack=r["e2_slack"], J_slack_min=r["J_slack_min"], filter_set=r["filter_set"],
             bound=r["bound"], filter_min=r["filter_min"], filter_worst=r["filter_worst"], passes=r["passes"],
             SigmaJ_over_k=(r["SigmaJ"] / k if heavy and k > 1e-9 else None), m_pi_over_k=(mpi / k if k > 1e-9 else None),
             pair_defect=dxx, comparison_search_ratio=ratio, H1=r["H1"], H2=r["H2"], cls=cls, eta_crit=r["eta_crit"], eta_crit_test=r["eta_crit_test"], Jc=r.get("Jc"), top3=[(t[0], t[1], t[2]) for t in r["tests"][:3]], L=max(len(p1), len(p2)))
    d["_raw"] = dict(SigmaJ=r.get("SigmaJ"), mpi=mpi, best=best_)
    if not keep: return d
    rows.append(d)
    f = lambda v: "null" if v is None else f"{v:+.4f}"
    print(f"| {id_} | {pair} | {k:.4f} | {r['H1']:.3f} | {f(d['e2_slack'])} | {f(d['J_slack_min'])} | {f(d['filter_min'])} | {d['filter_worst']} [{d['bound']}] | {'通' if d['passes'] else '落'} | {f(d['eta_crit'])} ({d['eta_crit_test']}) | {f(d['SigmaJ_over_k'])} | {f(d['m_pi_over_k'])} | {dxx:.2e} | {f(ratio)} | {cls} |", flush=True)
    return d
HEAD = "| id | 対 | k | H(X1) | e2_slack | J_slack_min | filter_min | 最悪の比較対 [上界] | 合否 | η_crit（最悪の試験） | ΣJ/k | m_π/k | δ_KB | 比較探索の比 | 分類 |\n|---|---|---:|---:|---:|---:|---:|---|---|---|---:|---:|---:|---:|---|"
def embed2(p, M):
    out = {}
    for (x, y), v in p.items():
        if v > 1e-13: out[(y + M * x,)] = out.get((y + M * x,), 0) + v
    return from_dict(out)
which = sys.argv[1] if len(sys.argv) > 1 else "all"
if which in ("suite", "all"):
    print("## A. kit の standard_suite（iid、η=1/9）\n" + HEAD)
    for nm, p, note in pk.standard_suite():
        if nm == "点質量":
            rows.append(dict(id="suite:点質量", pair="iid", eta=ETA, R=None, k=0.0, e2_slack=0.0, J_slack_min=0.0, filter_set="紙", bound="tri", filter_min=0.0, filter_worst="（k=0：全ての試験で slack ≥ 0 は d ≥ 0 から自明）", passes=True, SigmaJ_over_k=None, m_pi_over_k=None, pair_defect=0.0, comparison_search_ratio=None, cls="k=0（自明な停止例）"))
            print("| suite:点質量 | iid | 0 | 0 | 0 | 0 | 0 | （k=0、自明） | 通 | null | null | 0 | null | k=0 |"); continue
        d = embed2(p, 17) if len(next(iter(p))) == 2 else from_dict(p)
        row("suite:" + nm, d, R="kit既定", cls=note)
if which in ("r2", "all"):
    print("\n## B. 第2回 E・F の族（代表の助変数、iid）\n" + HEAD)
    for t in (0.01, 0.001): row(f"E:dust_sym{{0,±1}}:t={t}", Dist(-1, [t, 1 - 2 * t, t]))
    for t in (0.01,): row(f"E:dust_one{{0,1,2}}:t={t}", Dist(0, [1 - 2 * t, t, t])); row(f"E:dust_{{0,±1,±2}}:t={t}", Dist(-2, [t, t, 1 - 4 * t, t, t]))
    for s in (0.35, 0.8, 1.0, 1.5): row(f"E:G:sigma={s}", gauss(s, 0, 8), R="8σ+2")
    for t in (0.1, 0.01): row(f"E:2G_1.2+Bern:t={t}", conv(scale(gauss(1.2, 0, 8), 2), Dist(0, [1 - t, t])), R="8σ+2")
    for e in (0.4, 0.1): row(f"E:G_3(1+εcos(2πx/3)):eps={e}", cosmod(3, e, 8), R="8σ+2")
    row("E:G_1.5+Bern(1/2)", conv(gauss(1.5, 0, 8), Dist(0, [.5, .5])), R="8σ+2"); row("E:binom16", binom(16)); row("E:unif12", unif(12))
    for N in (5, 10, 20): row(f"F:unif[0,N):N={N}", unif(N))
    row("F:binom(40,1/2)", binom(40)); row("F:binom(40,0.1)", binom(40, 0.1)); row("F:poisson(3)", poisson(3.0)); row("F:geometric(1/2)", Dist(0, 0.5 ** np.arange(1, 60)))
    for n in (3, 4):
        for e in (0.05,): row(f"F:G3(1+εh{n}):eps={e}", herm(3, e, n, 8), R="8σ+2")
    for N in (4, 8): row(f"F:N²U_N+G2:N={N}", conv(scale(unif(N), N * N), gauss(2, 0, 8)), R="8σ+2")
    for t in (0.03, 0.0003): row(f"F:(1-t)G3+t·unif[-200,200]:t={t}", mixd([gauss(3, 0, 8), Dist(-200, np.ones(401))], [1 - t, t]), R="8σ+2")
if which in ("gauss", "all"):
    print("\n## C. 離散 Gauss（予想どおり通るはずの族）と打ち切り半径\n" + HEAD)
    for s in (5.0, 5.5, 6.0, 8.0, 12.0):
        for Rs in (5, 7): row(f"gauss:sigma={s}:R={Rs}σ", gauss(s, 0, Rs), R=f"{Rs}σ+2", cls="Gauss 型")
    row("gauss:sigma=6:mean=0.3:R=6σ", gauss(6, 0.3, 6), R="6σ+2", cls="Gauss 型")
if which in ("cand", "all"):
    print("\n## D. 候補（Gauss 以外）\n" + HEAD)
    for n in (150, 400): row(f"binom:n={n}", binom(n), cls="Gauss の近く（対称）")
    for lam in (40, 100): row(f"poisson:lam={lam}", poisson(lam), cls="歪み")
    row("negbin:r=10:mean=60", negbin(10, 60), cls="歪み大")
    for N, m in ((12, 2), (10, 3), (10, 4), (8, 6)): row(f"irwinhall:N={N}:m={m}", nfold(unif(N), m), cls="一様の m 重の和")
    for N in (40, 120): row(f"unif:N={N}", unif(N), cls="一様")
    for b in (4, 8): row(f"dlaplace:b={b}", dlaplace(b), R="34b", cls="裾が重い対数凹")
    for Rs in (5, 7):
        row(f"gmix:0.5G8+0.5G12:R={Rs}σ", mixd([gauss(8, 0, Rs), gauss(12, 0, Rs)], [.5, .5]), R=f"{Rs}σ+2", cls="幅の混合")
    for t, w in ((0.03, 40), (0.03, 24), (0.1, 24), (0.2, 24), (0.03, 80), (0.3, 16), (0.5, 20)):
        row(f"cfp:(1-t)G8+tG{w}:t={t}:R=5σ", mixd([gauss(8, 0, 5), gauss(w, 0, 5)], [1 - t, t]), R="5σ+2", cls="CFP 型（Gauss の混合）")
    row("bimodal:G8(±12):R=6σ", mixd([gauss(8, -12, 6), gauss(8, 12, 6)], [.5, .5]), R="6σ+2", cls="二峰（重なる）")
    row("bimodal:G8(±40):R=6σ", mixd([gauss(8, -40, 6), gauss(8, 40, 6)], [.5, .5]), R="6σ+2", cls="二峰（離れる）")
    for e in (0.1, 0.4):
        for Rs in (5, 7): row(f"cos3:G8(1+εcos(2πx/3)):eps={e}:R={Rs}σ", cosmod(8, e, Rs), R=f"{Rs}σ+2", cls="mod 3 の変調")
    for e in (0.05, 0.15): row(f"herm:G8(1+εh3):eps={e}:R=6σ", herm(8, e, 3, 6), R="6σ+2", cls="歪みの摂動"); row(f"herm:G8(1+εh4):eps={e/3:.3f}:R=6σ", herm(8, e / 3, 4, 6), R="6σ+2", cls="尖りの摂動")
    for t in (0.01, 0.001): row(f"gdust:G8+塵(±2^j,j=6..8):t={t}", dust(gauss(8, 0, 6), t, [s * 2 ** j for j in (6, 7, 8) for s in (1, -1)]), R="6σ+2", heavy=True, cls="Gauss＋塵")
    row("gG+Bern:2G6+Bern(1/2)", conv(scale(gauss(6, 0, 6), 2), Dist(0, [.5, .5])), R="6σ+2", cls="格子＋Bernoulli")
    row("gG+Bern:2G6+Bern(0.1)", conv(scale(gauss(6, 0, 6), 2), Dist(0, [.9, .1])), R="6σ+2", cls="格子＋Bernoulli")
    for beta, b in ((0.6, 3), (0.8, 5), (1.5, 9), (3, 14), (4, 16), (8, 20)):
        x = np.arange(-int(b * (40 / 1.0) ** (1 / beta)) - 2, int(b * (40 / 1.0) ** (1 / beta)) + 3) if beta < 1 else np.arange(-int(b * 34 ** (1 / beta)) - 2, int(b * 34 ** (1 / beta)) + 3)
        row(f"gengauss:beta={beta}:b={b}", Dist(int(x[0]), np.exp(-np.abs(x / b) ** beta)), cls="exp(-|x/b|^β)")
    row("triangle+G:U20+U20", conv(unif(20), unif(20)), cls="三角")
    row("bimodal:G8(±10):R=6σ", mixd([gauss(8, -10, 6), gauss(8, 10, 6)], [.5, .5]), R="6σ+2", cls="二峰（重なる）")
    row("2G:2G6", scale(gauss(6, 0, 6), 2), R="6σ+2", cls="粗い格子の Gauss")
if which in ("two", "all"):
    print("\n## E. 二尺度・GAP の埋め込み（1次元の配列でそのまま計算）\n" + HEAD)
    row("twoscale:N²U_N+G6:N=6", conv(scale(unif(6), 36), gauss(6, 0, 5)), R="5σ+2", cls="二尺度（一様×Gauss）")
    row("twoscale:G_w+17G_s:w=6:s=1", conv(gauss(6, 0, 5), scale(gauss(1, 0, 6), 17)), R="5σ+2", cls="二尺度（重なる）")
    row("twoscale:G_w+17G_s:w=6:s=3", conv(gauss(6, 0, 5), scale(gauss(3, 0, 5), 17)), R="5σ+2", cls="二尺度（重なる）")
    row("twoscale:G_w+17G_s:w=2:s=6", conv(gauss(2, 0, 6), scale(gauss(6, 0, 5), 17)), R="5σ+2", cls="二尺度（重なる）")
    row("gap:G6+400G6:R=4σ", conv(gauss(6, 0, 4), scale(gauss(6, 0, 4), 400)), R="4σ+2", heavy=False, cls="Gauss 型（2次元の埋め込み）")
    row("gap:U8+100U8", conv(unif(8), scale(unif(8), 100)), heavy=False, cls="GAP の一様")
if which in ("pair", "all"):
    print("\n## F. 非 iid の対\n" + HEAD)
    for s1, s2 in ((6, 8), (6, 12), (6, 24), (8, 8.5), (8, 8.8), (8, 9.2), (8, 10)):
        row(f"pairG:s1={s1}:s2={s2}", gauss(s1, 0, 6), gauss(s2, 0, 6), R="6σ+2", pair=f"非iid：G_{s1}, G_{s2}", cls="幅の違う Gauss")
    row("pairG:s=8:shift=0.5", gauss(8, 0, 6), gauss(8, 0.5, 6), R="6σ+2", pair="非iid：G_8, G_8(平均0.5)", cls="中心のずれ")
    for t in (0.01, 0.001):
        row(f"pairGdust:s=8:t={t}", gauss(8, 0, 6), dust(gauss(8, 0, 6), t, [s * 2 ** j for j in (6, 7, 8) for s in (1, -1)]), R="6σ+2", pair="非iid：G_8, G_8+塵", heavy=True, cls="Gauss と Gauss＋塵")
    row("pairGbinom:G10,binom400", gauss(10, 200, 6), binom(400), R="6σ+2", pair="非iid：G_10, B(400)", cls="Gauss と二項")
    row("pairGpois:G10,poisson100", gauss(10, 100, 6), poisson(100), R="6σ+2", pair="非iid：G_10, Poisson(100)", cls="Gauss と Poisson")
    row("pairPtG:δ,G8", sf.point(), gauss(8, 0, 6), R="6σ+2", pair="非iid：点質量, G_8", cls="p*=1 と広い Gauss")
    row("pairNarrowWide:G0.5,G8", gauss(0.5, 0, 8), gauss(8, 0, 6), R="6σ+2", pair="非iid：G_0.5, G_8", cls="狭いと広い")
if which in ("extra", "all"):
    print("\n## G. 第1回 D の「線形の橋」の反例の族と、cos 族の小さい ε\n" + HEAD)
    for t in (0.1, 0.01, 0.001): row(f"D:2G6+Bern(t):t={t}", conv(scale(gauss(6, 0, 6), 2), Dist(0, [1 - t, t])), R="6σ+2", cls="D の反例1（格子）")
    for t in (0.01, 0.001): row(f"D:2G6+奇数の塵:t={t}", mixd([scale(gauss(6, 0, 6), 2), Dist(1, [1.0])], [1 - t, t]), R="6σ+2", cls="D の反例1 の変種")
    row("D:G_w+q·G_s:w=8:q=17:s=1", conv(gauss(8, 0, 5), scale(gauss(1, 0, 6), 17)), R="5σ+2", cls="D の反例2（q 奇数）")
    for sg, e in ((8, 0.03), (8, 0.05), (8, 0.07), (16, 0.03), (16, 0.05), (16, 0.07), (32, 0.03)): row(f"D:cos3:G{sg}(1+εcos(2πx/3)):eps={e}", cosmod(sg, e, 6), R="6σ+2", cls="D の反例3（cos 族）")
    print("\n## H. 積（成分ごとの計算からの加法性。積型の比較）\n" + HEAD)
    fac = {"poisson100": poisson(100), "gmix": mixd([gauss(8, 0, 6), gauss(12, 0, 6)], [.5, .5]), "herm4": herm(8, 0.05, 4, 6), "cfp.3": mixd([gauss(8, 0, 5), gauss(16, 0, 5)], [.7, .3]),
           "ih6": nfold(unif(8), 6), "gg1.5": Dist(-110, np.exp(-np.abs(np.arange(-110, 111) / 9) ** 1.5)), "unif40": unif(40)}
    fd = {n: row("factor:" + n, p, keep=False) for n, p in fac.items()}
    for name, parts in (("(poisson100)^3", ["poisson100"] * 3), ("(herm4)^3", ["herm4"] * 3), ("poisson100×gmix×ih6×gg1.5", ["poisson100", "gmix", "ih6", "gg1.5"]),
                        ("(cfp.3)^10", ["cfp.3"] * 10), ("(herm4)^40", ["herm4"] * 40), ("poisson100×unif40", ["poisson100", "unif40"])):
        P = [fd[n] for n in parts]; k = sum(x["k"] for x in P); ms = [x["filter_min"] for x in P]
        fmin = min(ms) if min(ms) >= 0 else sum(min(0.0, m) for m in ms); iw = int(np.argmin(ms))
        Jc = {c: sum(x["Jc"][c] for x in P) for c in P[0]["Jc"]}; SJ = sum(x["_raw"]["SigmaJ"] for x in P); dxx = sum(x["pair_defect"] for x in P)
        best = sum(x["_raw"]["best"] if x["_raw"]["best"] is not None else x["pair_defect"] for x in P)
        d = dict(id="product:" + name, pair="iid", eta=ETA, R="成分と同じ", k=k, e2_slack=sum(x["e2_slack"] for x in P), J_slack_min=min(Jc.values()), filter_set=P[0]["filter_set"] + "⊗（成分ごとの試験と恒等の積）",
                 bound=P[iw]["bound"], filter_min=fmin, filter_worst=f"成分 {parts[iw]}：" + P[iw]["filter_worst"], passes=bool(fmin >= -1e-9), SigmaJ_over_k=SJ / k, m_pi_over_k=sum(x["_raw"]["mpi"] for x in P) / k,
                 pair_defect=dxx, comparison_search_ratio=(best / dxx if dxx > 1e-5 else None), H1=sum(x["H1"] for x in P), H2=sum(x["H1"] for x in P), cls=f"Z^{len(parts)} の積（紙の加法性）", eta_crit=max(x["eta_crit"] for x in P), eta_crit_test="成分の最大")
        rows.append(d); print(f"| {d['id']} | iid | {k:.4f} | {d['H1']:.3f} | {d['e2_slack']:+.4f} | {d['J_slack_min']:+.4f} | {fmin:+.4f} | {d['filter_worst']} | {'通' if d['passes'] else '落'} | {d['eta_crit']:+.4f} | {d['SigmaJ_over_k']:+.4f} | {d['m_pi_over_k']:+.4f} | {dxx:.2e} | {d['comparison_search_ratio']} | {d['cls']} |")
if which in ("scan", "all"):
    print("\n## I. 通過の境界の走査（iid、1次元）\n" + HEAD)
    for sg in (8, 12):
        for t in (0.1, 0.2, 0.3, 0.4, 0.5):
            for wf in (1.5, 1.75, 2.0, 2.25, 2.5): row(f"scan:cfp:s={sg}:t={t}:w={wf*sg:g}", mixd([gauss(sg, 0, 5), gauss(wf * sg, 0, 5)], [1 - t, t]), R="5σ+2", cls="Gauss の混合")
        for e in (0.03, 0.04, 0.06, 0.07, 0.08): row(f"scan:herm4:s={sg}:eps={e}", herm(sg, e, 4, 6), R="6σ+2", cls="尖りの摂動")
        for e in (0.03, 0.07, 0.09, 0.11): row(f"scan:herm3:s={sg}:eps={e}", herm(sg, e, 3, 6), R="6σ+2", cls="歪みの摂動")
    for beta, b in ((1.2, 8), (1.7, 10), (2.5, 13), (3.5, 15)):
        x = np.arange(-int(b * 34 ** (1 / beta)) - 2, int(b * 34 ** (1 / beta)) + 3); row(f"scan:gengauss:beta={beta}:b={b}", Dist(int(x[0]), np.exp(-np.abs(x / b) ** beta)), cls="exp(-|x/b|^β)")
    for r_, mean in ((40, 80), (25, 80), (15, 80)): row(f"scan:negbin:r={r_}:mean={mean}", negbin(r_, mean), cls="歪み")
    for N, m in ((14, 3), (12, 4), (10, 5)): row(f"scan:irwinhall:N={N}:m={m}", nfold(unif(N), m), cls="一様の m 重の和")
for d in rows: d.pop("_raw", None)
json.dump({"rows": rows}, open(f"numbers_{which}.json", "w"), ensure_ascii=False, indent=1)
