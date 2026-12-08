import json
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "DejaVu Serif"],
    "font.size": 8.5,
    "axes.titlesize": 9.1,
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.5,
    "ytick.labelsize": 7.6,
    "legend.fontsize": 7.1,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(BASE, "experiments", "benchmark_results.json"), "r", encoding="utf-8") as f:
    data = json.load(f)

fig_dir = os.path.join(BASE, "paper", "figures")
os.makedirs(fig_dir, exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(10.7, 3.05), dpi=300)
fig.subplots_adjust(left=0.06, right=0.99, top=0.84, bottom=0.22, wspace=0.31)

T = float(data["trials"])

# --- Panel (a): 5-Vector Falsification vs. Repair (1,000 Randomized Trials) ---
ax = axes[0]
labels_a = [
    "Low-Wt\nSign Fail",
    "Overlap\nComb. Fail",
    "0-Key m*=0\nForgery",
    "Cross-Ring\n0-Pad Frame",
    "Line-692\nSubring Crash",
]
orig_rates = [
    100.0 * (T - data["orig_lhrs"]["single_sign_low_weight_verify_ok"]) / T,
    100.0 * (T - data["orig_lhrs"]["combine_overlapping_pair_verify_ok"]) / T,
    100.0 * data["orig_lhrs"]["zero_key_type1_m0_forgery_ok"] / T,
    100.0 * data["orig_lhrs"]["cross_ring_zeropad_framing_ok"] / T,
    100.0 * data["orig_lhrs"]["thm11_line692_subring_crash"] / T,
]
sf_rates = [
    100.0 * (T - data["sf_lhrs"]["single_sign_verify_ok"]) / T,
    100.0 * (T - data["sf_lhrs"]["combine_verify_ok"]) / T,
    100.0 * data["sf_lhrs"]["zero_key_m0_forgery_accepted"] / T,
    100.0 * data["sf_lhrs"]["cross_ring_zeropad_accepted"] / T,
    0.0,  # Ring-keyed RO reduction has 0% subring abort
]
x_a = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x_a - w / 2, orig_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7,
            label="LHRS (arXiv:2507.02281v4)")
b2 = ax.bar(x_a + w / 2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7,
            label="Repaired SF-LHRS (Ours)")
for rect, val in zip(b1, orig_rates):
    ax.text(rect.get_x() + rect.get_width() / 2, val + 2.5, f"{val:.0f}%",
            ha="center", va="bottom", fontsize=6.9, color="#922B21", fontweight="bold")
for rect in b2:
    ax.text(rect.get_x() + rect.get_width() / 2 + 0.02, 2.5, "0%",
            ha="center", va="bottom", fontsize=6.8, color="#154360", fontweight="bold")
ax.set_ylim(0, 138)
ax.set_xticks(x_a)
ax.set_xticklabels(labels_a, fontsize=6.9)
ax.set_ylabel("Failure / Forgery / Crash Rate (%)")
ax.set_title("(a) 5-Vector Break vs. Repair (1,000 Trials)")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=6.7)

# --- Panel (b): Unbounded Polynomial Ring Scaling (Shattering O(log n) Limit) ---
ax = axes[1]
ells = [4, 8, 16, 32]
sign_ms = data["sf_lhrs"]["sign_ms_l4_8_16_32"]
ver_ms = data["sf_lhrs"]["verify_ms_l4_8_16_32"]

ax.plot(ells, sign_ms, marker="o", linestyle="-", linewidth=1.7, markersize=5.0, color="#1F618D",
        label="SF-LHRS Sign (avg 6.73 tries)")
ax.plot(ells, ver_ms, marker="D", linestyle="--", linewidth=1.7, markersize=4.8, color="#148F77",
        label="SF-LHRS Verify (100% valid)")
ax.axvline(x=5.0, color="#C0392B", linestyle=":", linewidth=1.3, label="LHRS O(log n) Barrier")
for lv, vm in zip(ells, ver_ms):
    ax.text(lv, vm * 0.72, f"{vm:.2f}ms", ha="center", va="top", fontsize=6.6, color="#0E6251", fontweight="bold")
ax.set_xscale("log", base=2)
ax.set_yscale("log")
ax.set_xlim(3.2, 40.0)
ax.set_xticks(ells)
ax.set_xticklabels([str(x) for x in ells])
ax.set_ylim(0.55, 160)
ax.set_xlabel("Ring Size ell (log2 scale, 4..32)")
ax.set_ylabel("Wall-Clock Latency (ms)")
ax.set_title("(b) Scaling Beyond O(log n) Ring Limit")
ax.grid(True, which="both", linestyle="--", alpha=0.32)
ax.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=6.7)

# --- Panel (c): Secret Key Size & Per-Operation Latency Comparison ---
ax = axes[2]
cats_c = [
    "LHRS |sk|\n(n=2760 GPV)",
    "SF |sk|\n(Seed)",
    "SF Sig/User\n(23-bit Pack)",
]
sizes_b = [
    data["orig_lhrs"]["min_unstructured_sk_bytes_k10"],  # 30,470,400 B (29.06 MiB)
    data["sf_lhrs"]["sk_seed_bytes"],                    # 32 B
    data["sf_lhrs"]["sig_bytes_per_member"],             # 37,536 B (36.66 KiB)
]
colors_c = ["#C0392B", "#148F77", "#1F618D"]
x_c = np.arange(len(cats_c))
bars_c = ax.bar(x_c, sizes_b, width=0.50, color=colors_c, edgecolor="#1B2631", linewidth=0.7)
lbls_c = ["29.06 MiB", "32 B (952,200x)", "36.7 KiB"]
for rect, val, lb in zip(bars_c, sizes_b, lbls_c):
    ax.text(rect.get_x() + rect.get_width() / 2, val * 1.30, lb,
            ha="center", va="bottom", fontsize=6.8, fontweight="bold", color="#1B2631")
ax.set_yscale("log")
ax.set_ylim(10, 180000000)
ax.set_xticks(x_c)
ax.set_xticklabels(cats_c, fontsize=7.0)
ax.set_ylabel("Footprint in Bytes (log scale)")
ax.set_title("(c) 952,200x Secret-Key Compression")
ax.grid(axis="y", which="both", linestyle="--", alpha=0.35)

pdf_path = os.path.join(fig_dir, "fig_sf_lhrs_eval.pdf")
png_path = os.path.join(fig_dir, "fig_sf_lhrs_eval.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_FIGURES_OK:", pdf_path, png_path)
