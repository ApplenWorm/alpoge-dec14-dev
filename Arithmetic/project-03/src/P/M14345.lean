module
public import P.M39842

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)

namespace w204123

theorem w604011 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem w366709 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem w642000 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

theorem v476605 (m b : ℕ) : m * b ≤ (m + 2) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : 1 ≤ (m + 2) ^ b := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith

theorem w633169 (m T : ℕ) (hT : 2 ≤ T) : m * (T * 2 ^ T) ≤ (m + 2) ^ (T * T) := by
  calc m * (T * 2 ^ T) = (m * T) * 2 ^ T := by ring
    _ ≤ (m + 2) ^ T * (m + 2) ^ T :=
        Nat.mul_le_mul (v476605 m T) (Nat.pow_le_pow_left (by omega) T)
    _ = (m + 2) ^ (T + T) := (pow_add _ _ _).symm
    _ ≤ (m + 2) ^ (T * T) := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem w775949 {σ : Type} (P : MvPolynomial σ ℤ) (d : σ →₀ ℕ) :
    (P.coeff d).natAbs ≤ w526300 P := by
  unfold w526300
  by_cases h : d ∈ P.support
  · exact Finset.single_le_sum (f := fun c => (P.coeff c).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [MvPolynomial.notMem_support_iff.mp h]
    simp

theorem w345721 {σ : Type} {N b : ℕ} (hN : 1 ≤ N) {P : MvPolynomial σ ℤ}
    (hP : w526300 P ≤ N ^ b) (d : σ →₀ ℕ) : w439130.v023688 (P.coeff d) ≤ b * Real.log N := by
  unfold w439130.v023688
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (((P.coeff d).natAbs : ℕ) : ℝ) ≤ (N : ℝ) ^ b := by
    exact_mod_cast (w775949 P d).trans hP
  have h2 : max 1 |((P.coeff d : ℤ) : ℝ)| ≤ (N : ℝ) ^ b := by
    refine max_le (one_le_pow₀ hN') ?_
    rwa [Nat.cast_natAbs, Int.cast_abs] at h1
  calc Real.log (max 1 |((P.coeff d : ℤ) : ℝ)|) ≤ Real.log ((N : ℝ) ^ b) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h2
    _ = b * Real.log N := Real.log_pow N b

theorem w570430 {σ : Type} {X e b S m : ℕ} {J : ℝ} (hX : 1 ≤ X)
    (w513829 : (((m + 2) ^ S : ℕ) : ℝ) * Real.log X ≤ J) (hb : b ≤ S) (hm : m * (b * e) ≤ (m + 2) ^ S)
    {H : MvPolynomial σ ℤ} (hH : v721114 (X ^ e) b H) : w439130.v665907 S m J H := by
  refine ⟨hH.1.trans hb, fun d => ?_⟩
  have w463900 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have h1 := w345721 (Nat.one_le_pow _ _ hX) hH.2 d
  have h2 : ((m * (b * e) : ℕ) : ℝ) ≤ (((m + 2) ^ S : ℕ) : ℝ) := by exact_mod_cast hm
  calc (m : ℝ) * w439130.v023688 (H.coeff d) ≤ m * (b * Real.log ((X ^ e : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * (b * e) : ℕ) : ℝ) * Real.log X := by
        push_cast
        rw [Real.log_pow]
        ring
    _ ≤ (((m + 2) ^ S : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_right h2 w463900
    _ ≤ J := w513829

end w204123

open w204123 in
theorem w124986 : w204123 := by
  intro F _ 𝒢 a X L L' J hD a₁ L₁ k hs ha
  obtain ⟨-, -, -, hX, m, w513829, hH⟩ := hD
  have hX1 : 1 ≤ X := by omega
  refine ⟨fun hle => ⟨hs, ha, hX, fun H h0 hS => hH H h0 ?_⟩,
    fun hlt => ⟨hs, ha, ?_, fun H h0 hS => hH H h0 ?_⟩⟩
  · have hb := w604011 hle
    refine w570430 (e := 1) hX1 w513829 hb ?_ (by rwa [pow_one])
    calc m * (size (L₁ + w353121 a₁ k) * 1) ≤ m * size L' := by
          rw [mul_one]
          exact Nat.mul_le_mul_left m hb
      _ ≤ (m + 2) ^ size L' := v476605 m _
  · exact hX.trans (Nat.le_self_pow (by positivity) X)
  · obtain ⟨n, rfl⟩ : ∃ n, L' = n + 1 := ⟨L' - 1, by omega⟩
    have hb : size (L₁ + w353121 a₁ k) ≤ size n := w604011 (by omega)
    have he : 2 ^ size L₁ ≤ 2 ^ size n := Nat.pow_le_pow_right (by norm_num) (w604011 (by omega))
    refine w570430 hX1 w513829 (hb.trans ?_) ?_ hS
    · rw [w642000]
      exact Nat.le_mul_of_pos_right _ (by have := w366709 n; omega)
    · rw [w642000]
      calc m * (size (L₁ + w353121 a₁ k) * 2 ^ size L₁) ≤ m * (size n * 2 ^ size n) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul hb he)
        _ ≤ (m + 2) ^ (size n * size n) := w633169 m _ (w366709 n)

end w439130.V.w121505
