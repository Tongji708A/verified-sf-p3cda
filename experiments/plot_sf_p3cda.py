# -*- coding: utf-8 -*-
"""Generate evaluation figure from benchmark_results.json (local Ed25519 G_L C11 simulation).

Author: Hao Xu, College of Electronic and Information Engineering, Tongji University
Preliminary academic research artifact (December 2026), provided strictly "AS IS".
"""
import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

EXP_DIR = pathlib.Path(__file__).resolve().parent
ROOT_DIR = EXP_DIR.parent
data = json.loads((EXP_DIR / "benchmark_results.json").read_text(encoding="utf-8"))

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.0,
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.7,
    "ytick.labelsize": 7.7,
    "legend.fontsize": 7.1,
})

fig, axes = plt.subplots(1, 3, figsize=(10.8, 3.2), constrained_layout=True)

# Panel (a): Confirmed algebraic observations — Paper Text vs. Official C Repo vs. Candidate SF-P3CDA
ax = axes[0]
labels = [
    "ATK-2\n2-Key PFS",
    "ATK-3a\nTA {r_DA,w}",
    "ATK-3b\nr_root Coll.",
    "ATK-4b\nMHT Pad",
]

def pct(pair):
    return 100.0 * float(pair[0]) / float(pair[1])

atk2 = data["atk2_forward_secrecy"]
atk3 = data["atk3_insider"]
atk4 = data["atk4_revocation_and_privacy"]

paper_rates = [
    pct(atk2["p3cda_paper_two_key_recovery"]),
    pct(atk3["p3cda_paper_msk_extraction"]),
    pct(atk3["p3cda_paper_and_code_rroot_collision"]),
    pct(atk4["p3cda_paper_merkle_adjacent_leaf_linked"]),
]
code_rates = [
    pct(atk2["p3cda_code_two_key_recovery"]),
    100.0 if atk3["p3cda_code_stores_rda_w"] else 0.0,
    pct(atk3["p3cda_paper_and_code_rroot_collision"]),
    pct(atk4["p3cda_code_proof_seed_linked"]),
]
sf_rates = [
    pct(atk2["sf_p3cda_two_key_schedule_sanity"]),
    100.0 if atk3["sf_p3cda_stores_rda_w"] else 0.0,
    pct(atk3["sf_p3cda_rroot_key_cancel_regression"]),
    pct(atk4["sf_p3cda_merkle_linked"]),
]

x = np.arange(len(labels)) * 1.15
w = 0.28
b_paper = ax.bar(x - w, paper_rates, width=w, color="#c0392b", edgecolor="#7b241c",
                 linewidth=0.7, label=r"$\mathrm{P}^3\mathrm{CDA}$ Paper Text")
b_code = ax.bar(x, code_rates, width=w, color="#d68910", edgecolor="#7e5109",
                linewidth=0.7, label=r"$\mathrm{P}^3\mathrm{CDA}$ Official C Repo")
b_sf = ax.bar(x + w, sf_rates, width=w, color="#1f618d", edgecolor="#154360",
              linewidth=0.7, label="Candidate SF-P3CDA")

for idx_s, (bars, col) in enumerate([(b_paper, "#7b241c"), (b_code, "#7e5109"), (b_sf, "#154360")]):
    for rect in bars:
        val = rect.get_height()
        y_off = 2.2 if not (idx_s == 1 and val > 50.0) else 8.8
        ax.text(rect.get_x() + rect.get_width() / 2.0, val + y_off,
                f"{val:.0f}%", ha="center", va="bottom", fontsize=6.1, color=col, fontweight="bold")

ax.set_ylim(0, 162)
ax.set_xticks(x)
ax.set_xticklabels(labels)
ax.set_ylabel("Observed Trigger Rate (%)")
ax.set_title("(a) Paper Text vs. Official C Repo vs. Repair")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.93)

# Panel (b): Post-revocation surviving batch tokens (%) across m in {2, 4, 8, 16}
ax = axes[1]
batches = atk4["batch_sizes"]
totals = atk4["total_batch_tokens"]
p3_paper_surv = [100.0 * s / tot for s, tot in zip(atk4["p3cda_paper_single_del_surviving_tokens"], totals)]
p3_code_surv = [100.0 * s / tot for s, tot in zip(atk4["p3cda_code_all_del_surviving_tokens"], totals)]
sf_surv = [100.0 * s / tot for s, tot in zip(atk4["sf_p3cda_surviving_tokens"], totals)]

xb = np.arange(len(batches))
r_paper = ax.bar(xb - w, p3_paper_surv, width=w, color="#c0392b", edgecolor="#7b241c",
                 linewidth=0.7, label=r"$\mathrm{P}^3\mathrm{CDA}$ Paper (§V-F, 1-del)")
r_code = ax.bar(xb, p3_code_surv, width=w, color="#d68910", edgecolor="#7e5109",
                linewidth=0.7, label=r"$\mathrm{P}^3\mathrm{CDA}$ Official C Repo (all-del)")
r_sf = ax.bar(xb + w, sf_surv, width=w, color="#1e8449", edgecolor="#145a32",
              linewidth=0.7, label="Candidate SF-P3CDA (bitmap)")

for rect, val in zip(r_paper, p3_paper_surv):
    ax.text(rect.get_x() + rect.get_width() / 2.0, val + 2.2,
            f"{val:.1f}%", ha="center", va="bottom", fontsize=6.5, color="#7b241c", fontweight="bold")
for bars, col in [(r_code, "#7e5109"), (r_sf, "#145a32")]:
    for rect in bars:
        ax.text(rect.get_x() + rect.get_width() / 2.0, 2.0,
                "0%", ha="center", va="bottom", fontsize=6.4, color=col, fontweight="bold")

ax.set_ylim(0, 128)
ax.set_xticks(xb)
ax.set_xticklabels([f"m = {m}" for m in batches])
ax.set_xlabel("Authorized Pseudonyms per Drone (m)")
ax.set_ylabel("Surviving Batch Tokens (%)")
ax.set_title("(b) Surviving Tokens After Revocation (ATK-4a)")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.93)

# Panel (c): Revocation computation scaling in our local Ed25519 G_L simulation
ax = axes[2]
lat = data["latency_ed25519_model_ms"]
p3_dea = lat["seq_acc_model_dea_rev_ms"]
p3_upd = lat["seq_acc_model_survivor_8tok_upd_ms"]
sf_dea = lat["sf_p3cda_dea_rev_ms"]
sf_gcs = lat["sf_p3cda_gcs_rev_ms"]

ax.plot(batches, p3_upd, marker="s", linewidth=1.8, markersize=5.0, color="#c0392b",
        label="Seq. Acc. Model: Survivor 8-Tok Upd")
ax.plot(batches, p3_dea, marker="^", linewidth=1.8, markersize=5.0, color="#d68910",
        label="Seq. Acc. Model: DEA m-Step Rev")
ax.plot(batches, sf_gcs, marker="o", linewidth=1.8, markersize=4.8, color="#1f618d",
        label="Candidate SF-P3CDA: GCS Delta Verify")
ax.plot(batches, sf_dea, marker="d", linewidth=1.8, markersize=4.8, color="#1e8449",
        label="Candidate SF-P3CDA: DEA Delta Sign")

ax.set_yscale("log")
ax.set_ylim(0.03, 1400.0)
ax.set_xticks(batches)
ax.set_xlabel("Revoked Drone Batch Size (m)")
ax.set_ylabel(r"Simulated Latency on $G_L$ (ms, log)")
ax.set_title(r"(c) Revocation Scaling (Local Ed25519 $G_L$ Model)")
ax.grid(True, which="both", linestyle="--", alpha=0.32)
ax.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.93, fontsize=6.6)

out_dirs = []
if (ROOT_DIR / "figures").exists() or not (ROOT_DIR / "paper").exists():
    out_dirs.append(ROOT_DIR / "figures")
if (ROOT_DIR / "paper").exists():
    out_dirs.append(ROOT_DIR / "paper" / "figures")

for fdir in out_dirs:
    fdir.mkdir(parents=True, exist_ok=True)
    fig.savefig(fdir / "fig_sf_p3cda_eval.pdf", bbox_inches="tight")
    if not (ROOT_DIR / "paper").exists():
        fig.savefig(fdir / "fig_sf_p3cda_eval.png", dpi=220, bbox_inches="tight")
print("SAVED_FIG_DIRS:", [str(d) for d in out_dirs])
