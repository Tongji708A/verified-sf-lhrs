# `[Preliminary Work]` `verified-sf-lhrs`: Characteristic-Carry Collapse & Forgery Cryptanalysis of `LHRS` (`arXiv:2507.02281v4`) and Unbounded-Ring Module-MP12 Repair (`SF-LHRS`) in Lean 4.31.0 & C11

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, Disclaimer & Original Authors' Rights Notice**
> - **Preliminary Work Status**: This repository and its companion manuscript (`paper/main.pdf`) constitute an **unrefereed preliminary working draft** (December 2026, not yet peer-reviewed), shared strictly `"AS IS"` without warranty of any kind for academic verification and discussion.
> - **Original Authors' Rights**: All intellectual property, credit, and rights for the external scheme analyzed in this study — **`LHRS`** (*"Linearly Homomorphic Ring Signature Scheme over Lattices"*, `arXiv:2507.02281v4`, by Heng Guo, Jia Li, Yanan Wang, Fengxia Liu, Zhiyong Zheng, and Kun Tian) — belong exclusively to its original authors. This repository provides an independent machine-checked Lean 4.31.0 formalization, reproducible C11 cryptanalysis benchmarks, and a repaired unbounded-ring Module-MP12 construction (`SF-LHRS`).
> - **Author & Affiliation**: **Hao Xu** (`hxu@tongji.edu.cn`), College of Electronic and Information Engineering, Tongji University, Shanghai, China.

---

## 1. What Problems We Found in `LHRS` (`arXiv:2507.02281v4`) & How We Improved It (`SF-LHRS`)

`LHRS` (`arXiv:2507.02281v4`) claims to present the first provably secure lattice-based linearly homomorphic ring signature scheme (`Theorem 9` correctness, `Theorem 10` full-key-exposure anonymity, and `Theorem 11` insider-corruption unforgeability for ring sizes $\ell \le \mathcal{O}(\log n)$), while identifying arbitrary polynomial ring scaling $\ell = \mathrm{poly}(\lambda)$ as an open problem (§5.3 line 804). Our line-by-line formal and empirical audit uncovered **five polynomial-time breaks (`1,000 / 1,000` across `1,000` randomized C11 trials)** refuting correctness, unforgeability, and the security reduction:

| Failure ID | Target in `LHRS` (`arXiv:2507.02281v4`) | Root Mathematical / Algorithmic Defect | Empirical Break (`1,000` C11 Trials on AMD Ryzen TR 7960X) | Our Improvement in `SF-LHRS` |
| :--- | :--- | :--- | :--- | :--- |
| **`ATK-1a`** | `HR-Sign` (§4.1 lines 465–477) & **`Theorem 9(1)` (`t6.1` lines 526–533)** | Applies $\mathbb{F}_2$-decomposition $\mathbf{m} = \mathbf{u} \oplus \mathbf{v} \pmod 2$ (`Theorem 2`) while evaluating syndromes modulo **odd** $q \ge (nk)^3$; overlapping carry bits $u_j = v_j = 1$ add $2\sum \boldsymbol{\alpha}_j \not\equiv \mathbf{0} \pmod q$ | **`0 / 1000` (`0.0%`)** honest `HR-Sign` verification on low-weight messages ($1 \le \|\mathbf{m}\|_1 \le 3$) | Characteristic-aligned $\mathbb{Z}_q^k$ homomorphism over $\mathcal{R}_{1073750017}$ (`q = 2^30 + 2^13 + 1`) without $\mathbb{F}_2$ carry mismatch -> **`1000 / 1000` (`100.0%`)** |
| **`ATK-1b`** | `Combine` (§4.1 lines 483–488) & **`Theorem 9(2)` (lines 536–562)** | Sums $\sum c_j \mathbf{e}_j$ over $\mathbb{Z}$ while verifying against binary $\sum c_j \mathbf{m}_j \in \mathbb{F}_2^k$; any overlapping `1`-bit ($\mathbf{m}_1 \wedge \mathbf{m}_2 \neq \mathbf{0}$) fails modulo odd $q$ | **`0 / 1000` (`0.0%`)** honest `Combine` verification on overlapping valid binary pairs | Exact modular $\mathbb{Z}_q$ linear combinations up to depth $k_0 = 7$ (`9.14×` wrap-free MSIS margin) -> **`1000 / 1000` (`0.179 ms`)** |
| **`ATK-2`** | `HR-Verify` (line 499), Definition 8 (line 423), **`Theorem 11` (lines 742–749)** | `HR-Verify` omits $\|\mathbf{e}\| > 0$ while Type-1 forgery permits $\mathbf{m}^* = \mathbf{0} \in \mathbb{F}_2^k$; $\mathbf{e}^* = \mathbf{0}$ passes `HR-Verify`, and $\mathcal{C}_2$ computes $\mathbf{h}^* = \mathbf{0} \implies \mathbf{e}^* - \mathbf{h}^* = \mathbf{0}$ | **`1000 / 1000` (`100.0%`)** `0`-key, `0`-query Type-1 forgery (`0 / 1000` SIS witnesses extracted by $\mathcal{C}_2$) | Mandatory non-zero message and non-zero signature guards ($\mathbf{m} \not\equiv \mathbf{0} \land \sigma \neq \mathbf{0}$) -> **`0 / 1000`** |
| **`ATK-3`** | `HR-Sign` (line 463) & `HR-Verify` (line 496): $\boldsymbol{\alpha}_i = \mathcal{H}(\tau \mid i)$ | Hash omits ring $R_\ell$ and ordering $L_{R_\ell}$; zero-padding $\mathbf{e}^* = [\mathbf{e}_1; \mathbf{0}]$ frames arbitrary uninvolved super-rings $R^* \supsetneq R_1$ and exposes $R_1$ via trailing zeros | **`1000 / 1000` (`100.0%`)** `0`-key cross-ring framing & **`1000 / 1000`** signing-subring exposure | Sorted ring-bound hashing $\mathcal{H}(\mathsf{sort}(R_\ell) \parallel \tau \parallel i)$ + canonical UID ordering -> **`0 / 1000`** framing & **`0 / 1000`** permutation forgery |
| **`ATK-4`** | **`Theorem 11` Proof** (lines 622, 665–667, 692, 756) & `Setup` (line 448) | Case 3 (line 692) seeks $s^* \in R_{\mathbf{w}^*} \setminus \mathbf{w} = \emptyset$ on every proper subring $R_{\mathbf{w}^*} \subsetneq R_{\mathbf{w}}$; Case 1 (line 665) fixes $\mathbf{h}^{(j)}$; $n \ge 2760$ GPV basis needs `29.06 MiB` SK and restricts $\ell \le \mathcal{O}(\log n)$ | **`1000 / 1000` (`100.0%`)** subring simulator abort, **`0 / 1000`** Case-1 sim verify, **`30,470,400 B`** SK | Ring-keyed RO + rerandomized keys eliminate $\binom{q_E}{\ell}$ guessing (**arbitrary $\ell \in \{4, 8, 16, 32\}$**), `32 B` seeded base-`16` Module-MP12 (**`952,200×` smaller SK**), exact $\Delta_{\mathrm{TV}} = 0$ split-box anonymity (`Adv = 0.024`) |

---

## 2. What We Accomplished (`28` Machine-Checked Lean 4.31.0 Theorems, Zero `sorry`)

All `28` public theorems across four modules compile cleanly under Lean `v4.31.0` + Mathlib `v4.31.0` with `-DwarningAsError=true` and pass `#print axioms` audit in `VerifiedSFLHRS/Audit/Axioms.lean` (`0 sorryAx`, `0` custom axioms):

| Module | Lean Theorem Identifier | Formalized Statement |
| :--- | :--- | :--- |
| `CharacteristicCarryAndCompletenessFalsification` | `lhrs_solinas_modulus_and_ntt_congruence` | $q = 2^{30} + 2^{13} + 1 = 1{,}073{,}750{,}017$ is odd, $512 \mid (q-1)$, and $10314658^{256} \equiv -1 \pmod q$ |
| `CharacteristicCarryAndCompletenessFalsification` | `f2_xor_vs_integer_carry_identity` | $(u + v) - (u + v - 2uv) = 2uv$ (exact carry gap between $\mathbb{Z}$ sum and $\mathbb{F}_2$ XOR) |
| `CharacteristicCarryAndCompletenessFalsification` | `odd_modulus_carry_nonzero_mismatch` | Odd $q$ never divides $2c$ for any non-zero carry $0 < c < q$ |
| `CharacteristicCarryAndCompletenessFalsification` | `boneh_freeman_decompose_forced_overlap` | $\mathrm{wt}(u)=k_0-1 \land \mathrm{wt}(v) \ge k_0 \land \mathrm{wt}(m) < 2k_0-1 \implies \mathrm{wt}_{\mathrm{carry}} \ge 1$ |
| `CharacteristicCarryAndCompletenessFalsification` | `lhrs_hr_sign_carry_syndrome_failure` | $(\mathrm{syn} + 2 \cdot \mathrm{carry}) \bmod q \neq \mathrm{syn} \bmod q$ (`Theorem 9(1)` falsified) |
| `CharacteristicCarryAndCompletenessFalsification` | `lhrs_combine_overlapping_bits_failure` | $(A e_1 + A e_2) \bmod q \neq t_{\mathrm{xor}} \bmod q$ whenever $0 < t_{\mathrm{and}} < q$ (`Theorem 9(2)` falsified) |
| `CharacteristicCarryAndCompletenessFalsification` | `sf_lhrs_zq_linear_homomorphism_exact` | $c_1 (m_1 \alpha) + c_2 (m_2 \alpha) = (c_1 m_1 + c_2 m_2)\alpha$ over any commutative ring |
| `ZeroMessageAndCrossRingForgeryFalsification` | `lhrs_zero_vector_passes_verbatim_hr_verify` | $(\mathbf{m}^*=\mathbf{0}, \mathbf{e}^*=\mathbf{0})$ passes verbatim `HR-Verify` (`0` keys, `0` queries) |
| `ZeroMessageAndCrossRingForgeryFalsification` | `lhrs_type1_reduction_zero_entropy_collapse` | $\mathbf{m}^* = \mathbf{0} \implies \mathbf{h}^* = \mathbf{0} \land \mathbf{e}^* - \mathbf{h}^* = \mathbf{0}$ (refuting line 749) |
| `ZeroMessageAndCrossRingForgeryFalsification` | `lhrs_ring_oblivious_hash_invariance` | $\mathcal{H}(\tau \mid i)$ produces identical target syndromes across $R_1 \neq R_2$ |
| `ZeroMessageAndCrossRingForgeryFalsification` | `lhrs_cross_ring_zeropad_framing_accepts` | Zero-padded $(e_1, 0)$ satisfies $A_1 e_1 + A_2 \cdot 0 = t$ and $e_{1,\mathrm{sq}} + 0 \le B_2$ |
| `ZeroMessageAndCrossRingForgeryFalsification` | `lhrs_zeropad_exposes_signing_subring` | $(e_1, 0)$ with $e_1 \neq 0$ distinguishes active subring $R_1$ from padded decoys $R_2$ |
| `ZeroMessageAndCrossRingForgeryFalsification` | `lhrs_block_permutation_forgery` | Block-permuted $(e_2, e_1)$ against $(A_2, A_1)$ preserves syndrome and Euclidean norm |
| `ZeroMessageAndCrossRingForgeryFalsification` | `sf_lhrs_nonzero_and_ring_bound_guards` | Non-zero guard + ring-separated hash reject $(0,0)$ and cross-ring zero-padding |
| `SubringReductionCrashAndUnboundedRepair` | `lhrs_thm11_line692_proper_subring_empty_complement` | $R_{\mathrm{sub}} \subseteq R_{\mathbf{w}} \implies \neg \exists s^* \in R_{\mathrm{sub}}, s^* \notin R_{\mathbf{w}}$ (`100%` Case-3 crash) |
| `SubringReductionCrashAndUnboundedRepair` | `lhrs_thm11_line665_simulator_index_bug` | Fixed-index sum $u_1 \alpha_1 + u_2 \alpha_1 \neq u_1 \alpha_1 + u_2 \alpha_2$ for $u_2 = 1, \alpha_1 \neq \alpha_2$ |
| `SubringReductionCrashAndUnboundedRepair` | `lhrs_ordered_ring_guessing_factorial_blowup` | Ordered ring tuples exceed $2 q_E \binom{q_E}{q_E/2}$ (`518,918,400` at $q_E=16, \ell=8$) |
| `SubringReductionCrashAndUnboundedRepair` | `lhrs_unstructured_gpv_megabyte_key_lower_bound` | $k=10 \implies n_{\min} = 2760 \implies 4 n^2 = 30{,}470{,}400\,\mathrm{B} > 29\,\mathrm{MiB}$ |
| `SubringReductionCrashAndUnboundedRepair` | `sf_lhrs_rerandomized_key_homomorphism` | $(A_{\mathrm{sis}} U_1)e_1 + (A_{\mathrm{sis}} U_2)e_2 = A_{\mathrm{sis}}(U_1 e_1 + U_2 e_2)$ (zero subset guessing) |
| `SubringReductionCrashAndUnboundedRepair` | `sf_lhrs_ring_keyed_ro_eliminates_subring_crash` | Per-ring programmed $\alpha_{R',p} = A_{R'} h_p$ simulates all subrings without trapdoors |
| `SubringReductionCrashAndUnboundedRepair` | `sf_lhrs_unbounded_ring_msis_extraction` | Valid forgery against rerandomized ring yields $A_{\mathrm{sis}}(\sum U_i(e_i^* - h_i^*)) = 0$ |
| `SFLHRSModuleMP12SplitBoxSoundness` | `sf_base16_8digit_covers_centered_solinas_modulus` | $8(16^8-1)/15 = 2{,}290{,}649{,}224 > (q-1)/2 = 536{,}875{,}008$ |
| `SFLHRSModuleMP12SplitBoxSoundness` | `sf_module_mp12_gadget_cancellation_identity` | $[\bar{A} \mid G - \bar{A}R_s][p_1 + R_s u; p_2 + u] = t_s$ when $Gu = t_s - A_s p$ |
| `SFLHRSModuleMP12SplitBoxSoundness` | `sf_split_box_preimage_bijection_top_and_bottom` | Unique mask preimage $(e_1-\delta_1, e_2-\delta_2) \in [-2^{22}, 2^{22}]^2$ for split-box shifts |
| `SFLHRSModuleMP12SplitBoxSoundness` | `sf_split_box_syndrome_recovery_invariance` | $t_s - A_s(e_s - \delta_w) = w$ (`1`-to-`1` $S_{\mathrm{good}}(\mathbf{R}_s)$ bijection, $\Delta_{\mathrm{TV}} = 0$) |
| `SFLHRSModuleMP12SplitBoxSoundness` | `sf_k0_combine_norm_and_wrap_free_margin` | Depth-$7$ MSIS bound $58{,}720{,}144$ satisfies $9 \cdot B_{\mathrm{sis}} < (q-1)/2$ |
| `SFLHRSModuleMP12SplitBoxSoundness` | `sf_23bit_signed_packing_sufficiency` | $2 \cdot 4{,}194{,}296 + 1 < 2^{23}$ (`37,536 B` packed per ring member) |
| `SFLHRSModuleMP12SplitBoxSoundness` | `sf_secret_key_compression_over_950000x` | $32 \times 952{,}200 = 30{,}470{,}400$ (exact `952,200×` secret-key reduction) |

---

## 3. Open Problems Encountered During Verification & Our Solutions

1. **Open Problem 1 — Solving `arXiv:2507.02281v4` Line 804's Unbounded-Ring Barrier ($\ell \le \mathcal{O}(\log n) \to \ell = \mathrm{poly}(\lambda)$)**:
   - *Challenge*: Because `LHRS` omitted $R_\ell$ from $\mathcal{H}(\tau \mid i)$, its reduction could only program $\mathcal{H}$ for one pre-guessed ring $R_{\mathbf{w}}$, incurring exponential $\ell!\binom{q_E}{\ell}$ loss and crashing whenever $\mathcal{A}_2$ queried a proper subring $R_{\mathbf{w}^*} \subsetneq R_{\mathbf{w}}$.
   - *Our Solution*: Binding $\mathsf{sort}(R_\ell)$ inside $\mathcal{H}(\mathsf{sort}(R_\ell) \parallel \tau \parallel i)$ and rerandomizing uncorrupted keys as $\mathbf{A}_i = \mathbf{A}_{\mathrm{sis}}\mathbf{U}_i$ allows programming $\mathcal{H}$ independently on every ring (subrings, super-rings, and target ring simultaneously) with zero subset guessing, scaling cleanly across $\ell \in \{4, 8, 16, 32\}$ in C11 (`1.33–9.89 ms` verification).
2. **Open Problem 2 — Split-Box Rejection over Module-MP12 Gadget Trapdoors Without Floating-Point Gaussians**:
   - *Challenge*: Under a `23`-bit modulus ($q = 8{,}380{,}417$) with $B_{\mathrm{mask}} = 2^{17}$, the top-block shift $\|\mathbf{R}_s \mathbf{u}\|_\infty \le 1400$ across `1,280` coordinates yields acceptance survival $e^{-13.7} \approx 10^{-6}$.
   - *Our Solution*: Moving to the `30`-bit Solinas NTT prime $q = 2^{30} + 2^{13} + 1 = 1{,}073{,}750{,}017$ ($\zeta = 10{,}314{,}658$) with $B_{\mathrm{mask}} = 2^{22}$ and asymmetric split-box bounds ($B_1 = 2^{22}-2800$ on the `11` top polynomials and $B_2 = 2^{22}-8$ on the `40` base-`16` gadget polynomials) raises acceptance survival to `15.0%` (`6.73` mean tries, `6.92 ms` sign, `1.24 ms` verify at $\ell=4$) while achieving exact $\Delta_{\mathrm{TV}} = 0$ full-key-exposure anonymity (`149.8`-bit MLWE, `173.4`-bit MSIS).

---

## 4. Repository Layout & Reproducibility

- `VerifiedSFLHRS/` — 4 Lean 4.31.0 proof modules (`28` zero-`sorry` theorems) + `Audit/Axioms.lean`.
- `experiments/` — Standalone C11 benchmark suite (`sf_lhrs_math.h`, `sf_lhrs_eval.c`, `build_c11.bat`, `benchmark_results.json`, `generate_figures.py`).
- `paper/` — Preliminary working paper (`main.pdf`, `main.tex`, `refs.bib`, `figures/fig_sf_lhrs_eval.pdf`).

```bash
lake build
lake env lean VerifiedSFLHRS/Audit/Axioms.lean
```
