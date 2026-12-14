import P.M46522
import P.M06192
import P.M96933
import P.M26499
import P.M20321
import P.M89775
import P.M39212

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w605868
open w439130.w906888.v602443.w514021.v262492

theorem w581320 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem w157777 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (w904492.w369979 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold w904492.w369979
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := w581320 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem w058772 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (w904492.w428476 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold w904492.w428476
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := w581320 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : v166225) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem w073068 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 A.F (s * t) = w837720 A.F s * w837720 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem w225191 [DecidableEq ι] (q : ℤ) : w837720 A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w192228 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (w837720 A.F l)).map (w837720 A.F t) = S := by
  rw [v747052.Sub.v708928, ← w073068, h, w225191,
    v747052.Sub.w583701 (Int.cast_ne_zero.2 hq).isUnit, v747052.Sub.v117787]

theorem w587067 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (w837720 A.F l) ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← v747052.Sub.w394889, v747052.Sub.v915491, ← w073068, h, w225191,
    v747052.Sub.w956577 (Int.cast_ne_zero.2 hq).isUnit, v747052.Sub.w814341, inf_bot_eq, v747052.Sub.v985778]

theorem w902402 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (w837720 A.F l) ≤ v747052.Sub.v663963 (w837720 A.F t - w837720 A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [v747052.Sub.v750146, v747052.Sub.v915491, ← w627754.w737063, ← w073068, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show w837720 A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
    v747052.Sub.v306500]
  exact le_top

theorem w464055 [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.tow058570.v968609 (S.map (w837720 A.F l))) :
    padicValInt ℓ q * w322504.w553964 S ≤ (A.B.w546686 ℓ t (S.map (w837720 A.F l))).toReal := by
  have w713276 : A.B.w546686 ℓ t (S.map (w837720 A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have w721173 : (S.map (w837720 A.F l)).map (w837720 A.F s) = S := by
    simpa using w192228 A one_ne_zero (by rw [hs, one_smul]) S
  have e := w448521 w289298 A ℓ t (q • s) (S.map (w837720 A.F l)) (w902402 A h hs S)
  rw [e, w679781 w289298 A ℓ q s _ hq, w721173] at w713276 ⊢
  rw [ENNReal.toReal_add (fun h' => w713276 (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem w091702 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.tow058570.v968609 (S.map (w837720 A.F l))) :
    w322504.w553964 S * Real.log |(q : ℝ)| ≤ A.B.v918804 t (S.map (w837720 A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.w546686 ℓ t (S.map (w837720 A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((w000981 q).mul_left (w322504.w553964 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (w464055 A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem w381188 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem w404248 (w858821 : w439130.w906888.v602443.w514021.w538283) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.tow058570.v968609 S) :
    A.dg.deg (S.map (w837720 A.F l)) ≤ A.dg.deg S - w322504.w553964 S * Real.log (c.natAbs : ℝ) + 2 * w894435 (2 * e + 1) := by
  have hX : A.B.tow058570.v968609 (S.map (w837720 A.F l)) := v747052.v968609.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := w858821 A t (S.map (w837720 A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [w587067 A hq h, w192228 A hq h, (w511907 A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := w091702 A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := w381188 e (L := w322504.w553964 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [v747052.Sub.w791961 S ⊥, w322504.w629957]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end w605868

open w605868 in
theorem w987530 : ∀ (_ : w439130.w906888.v602443.w514021.w538283), w011423 := by
  intro w858821 A p e S hcop hS
  obtain ⟨s, hs⟩ := w904492.w915827 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := w404248 A w858821 hc hs (w904492.w998862 _ _ e)
      (w157777 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := w404248 A w858821 hc hs (w904492.w008266 _ _ e)
      (w058772 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end w439130.w906888.v602443.w237942
