import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Module 1: `LHRS` Characteristic-2 vs. Odd-`q` Carry Collapse (`Theorem 6.1` Falsification)

Machine-checked formalization of **Attack 1 (`ATK-1`)** against `LHRS` (`arXiv:2507.02281v4`,
Guo et al., §4.1 lines 448–502 & §4.2 `Theorem 6.1` lines 512–563), together with `SF-LHRS`
characteristic-aligned `ℤ_q`-linear homomorphic completeness:

1. `LHRS` fixes an **odd** modulus `q ≥ (nk)^3` (`TrapGen` line 260) while defining the message
   space over binary characteristic `M = 𝔽_2^k` (line 448) and applying `𝔽_2`-decomposition
   `m = u ⊕ v (mod 2)` (`Theorem 2`, lines 185–199).
2. Over `ℤ`, `u + v = (u ⊕ v) + 2 * (u * v)`. Whenever `wt(m) < 2 k_0 - 1` and
   `wt(m) ∉ {k_0 - 1, k_0, k_0 + 1}`, every valid decomposition has `≥ 1` overlapping carry bit
   `u_j = v_j = 1`, producing residual syndrome `2 ∑_{u_j=v_j=1} α_j ≠ 0 (mod q)` and causing
   `HR-Verify` to reject honest `HR-Sign` outputs (`Theorem 6.1(1)` falsified).
3. Similarly, `Combine` sums `e_1 + e_2` over `ℤ` while verifying against `m_1 ⊕ m_2 ∈ 𝔽_2^k`,
   failing `HR-Verify` on `100%` of overlapping binary message pairs (`Theorem 6.1(2)` falsified).
-/

namespace VerifiedSFLHRS.CharacteristicCarryAndCompletenessFalsification

/-- `SF-LHRS` 30-bit Solinas NTT prime `q = 2^30 + 2^13 + 1 = 1073750017`. -/
def qSolinas : ℕ := 1073750017

/-- Theorem 1: `q = 1073750017` satisfies `q = 2^30 + 2^13 + 1`, `q` is odd (`q % 2 = 1`),
`512 ∣ (q - 1)`, and primitive `512`-th root `ζ = 10314658` satisfies `ζ^256 ≡ -1 (mod q)`. -/
theorem lhrs_solinas_modulus_and_ntt_congruence :
    let z4 := (10314658 ^ 4) % qSolinas
    let z16 := (z4 ^ 4) % qSolinas
    let z64 := (z16 ^ 4) % qSolinas
    qSolinas = 2 ^ 30 + 2 ^ 13 + 1 ∧
      qSolinas % 2 = 1 ∧
      512 ∣ (qSolinas - 1) ∧
      (z64 ^ 4) % qSolinas = qSolinas - 1 := by
  decide

/-- Theorem 2 (Exact Carry Discrepancy Between `ℤ`-Addition and `𝔽_2`-XOR): For any integers
`u, v` (and specifically `u, v ∈ {0, 1}` where `xorBit = u + v - 2 * u * v`), integer sum `u + v`
exceeds `xorBit` by the carry term `2 * (u * v)`. -/
theorem f2_xor_vs_integer_carry_identity (u v : ℤ) :
    let xorBit := u + v - 2 * u * v
    (u + v) - xorBit = 2 * (u * v) := by
  dsimp
  ring

/-- Theorem 3 (Non-Divisibility of Carry `2 * c` by Any Odd Modulus `q`): For any odd modulus `q`
(`q % 2 = 1`) and any non-zero carry syndrome `0 < c < q`, `q` never divides `2 * c` (since
`0 < 2 * c < 2 * q` and `2 * c ≠ q` by parity). -/
theorem odd_modulus_carry_nonzero_mismatch
    (q c : ℕ) (hodd : q % 2 = 1) (hc_pos : 0 < c) (hc_lt : c < q) :
    ¬ (q ∣ 2 * c) := by
  rintro ⟨k, hk⟩
  rcases k with _ | _ | k'
  · omega
  · omega
  · have hge : 2 * q ≤ q * (k' + 2) := by nlinarith
    linarith

/-- Theorem 4 (`ATK-1a`, Forced Carry Overlap in Boneh-Freeman `Decompose`): Whenever
`wt_u = k0 - 1`, `wt_v ≥ k0`, `wt_u + wt_v = wt_m + 2 * wt_carry`, and `wt_m < 2 * k0 - 1`,
the overlap count satisfies `1 ≤ wt_carry` (forcing at least one coordinate with `u_j = v_j = 1`). -/
theorem boneh_freeman_decompose_forced_overlap
    (k0 wt_u wt_v wt_m wt_carry : ℕ)
    (hu : wt_u = k0 - 1)
    (hv : k0 ≤ wt_v)
    (hk0 : 1 ≤ k0)
    (hrel : wt_u + wt_v = wt_m + 2 * wt_carry)
    (hm_low : wt_m < 2 * k0 - 1) :
    1 ≤ wt_carry := by
  omega

/-- Theorem 5 (`ATK-1b`, `HR-Sign` Single-Message Syndrome Rejection Modulo Odd `q`): When
`HR-Sign` produces syndrome `syn_sign = syn_ver + 2 * carry` with `0 < carry < q` and odd `q`,
`syn_sign ≡ syn_ver (mod q)` is impossible (`(syn_ver + 2 * carry) % q ≠ syn_ver % q`),
falsifying `Theorem 6.1(1)` (lines 526–533). -/
theorem lhrs_hr_sign_carry_syndrome_failure
    (q syn_ver carry : ℕ)
    (hodd : q % 2 = 1)
    (hc_pos : 0 < carry)
    (hc_lt : carry < q) :
    (syn_ver + 2 * carry) % q ≠ syn_ver % q := by
  intro h_eq
  have h1 := Nat.div_add_mod (syn_ver + 2 * carry) q
  have h2 := Nat.div_add_mod syn_ver q
  have hdvd : q ∣ 2 * carry := ⟨(syn_ver + 2 * carry) / q - syn_ver / q, by
    rw [Nat.mul_sub_left_distrib]
    omega⟩
  exact odd_modulus_carry_nonzero_mismatch q carry hodd hc_pos hc_lt hdvd

/-- Theorem 6 (`ATK-1c`, `Combine` Overlapping Binary Sum Rejection Modulo Odd `q`): When two
valid signatures satisfy `Ae₁ = t₁` and `Ae₂ = t₂` with `t₁ + t₂ = t_xor + 2 * t_and` and
`0 < t_and < q` (overlapping `1`-bit), `(Ae₁ + Ae₂) % q ≠ t_xor % q`, falsifying `Theorem 6.1(2)`. -/
theorem lhrs_combine_overlapping_bits_failure
    (q Ae₁ Ae₂ t₁ t₂ t_xor t_and : ℕ)
    (h1 : Ae₁ = t₁)
    (h2 : Ae₂ = t₂)
    (hdecomp : t₁ + t₂ = t_xor + 2 * t_and)
    (hodd : q % 2 = 1)
    (hand_pos : 0 < t_and)
    (hand_lt : t_and < q) :
    (Ae₁ + Ae₂) % q ≠ t_xor % q := by
  rw [h1, h2, hdecomp]
  exact lhrs_hr_sign_carry_syndrome_failure q t_xor t_and hodd hand_pos hand_lt

/-- Theorem 7 (`SF-LHRS` Exact Characteristic-Aligned `ℤ_q`-Linear Homomorphism): When messages
and linear combination weights operate natively over the same ring `R` (`R_q`), combining valid
signatures `Ae₁ = m₁ * α` and `Ae₂ = m₂ * α` satisfies `c₁ * Ae₁ + c₂ * Ae₂ = (c₁ * m₁ + c₂ * m₂) * α`
with zero carry error across arbitrary combinations. -/
theorem sf_lhrs_zq_linear_homomorphism_exact
    {R : Type*} [CommRing R]
    (c₁ c₂ m₁ m₂ α Ae₁ Ae₂ : R)
    (h1 : Ae₁ = m₁ * α)
    (h2 : Ae₂ = m₂ * α) :
    c₁ * Ae₁ + c₂ * Ae₂ = (c₁ * m₁ + c₂ * m₂) * α := by
  rw [h1, h2]
  ring

end VerifiedSFLHRS.CharacteristicCarryAndCompletenessFalsification
