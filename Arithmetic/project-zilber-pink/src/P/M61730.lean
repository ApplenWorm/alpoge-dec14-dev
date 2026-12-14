import P.M40222
import P.M89270
import P.M26596
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w810138.w645496.T (w798397 w009280 w351777 up)
open w964983.P (w350410 w911733 v201174 E v879687)
open v568754 (v795964)
open W (w467740)
open w581521.w926680.T (v185148)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y v : w295602 D.n ℝ} {ξ : w295602 D.n ℂ}
  {σ : w300491 g} {T : ℝ} {B₀ : w196953 D.L D.y₀}
section
variable (hB : w012146 D.L D.y₀ D.y₀ B₀)
include hB
end
section
variable (h : w775528 D l r τ B q) (hB : w012146 D.L D.y₀ D.y₀ B₀) {𝒥 : w295602 D.n ℝ → ℂ} {p b : ℕ}
include h hB
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem w645900 (sp : w239772) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 9) w399838.w930260.w943200 fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (w163463 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (w163463 u)ᵀ * Q = -(Q * w163463 u)) →
    w943200 (T ^ c) P P' (I • v708981 A) := by
  obtain ⟨c₀, sp⟩ := w399838.w930260.w908866 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : w163463 P * w163463 P' = 1 := by rw [← w798397, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, w163463 ((P' * u * P).submatrix ε ε) = (w163463 P' * w163463 u * w163463 P).submatrix ε ε := fun u => by
    rw [← w798397, ← w798397]; rfl
  have w571971 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((w163463 P)ᴴ * Q * w163463 P).submatrix ε ε) ((w163463 P' * A * w163463 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine w571971 ?_
      linear_combination (norm := noncomm_ring) w163463 P' * (hA + A * e' * A * w163463 P * w163463 P' * A + A * A * e' * A) * w163463 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (w163463 P) ∘ₗ
      LinearMap.mulLeft ℝ (w163463 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine w571971 ?_
        linear_combination (norm := noncomm_ring) (w163463 P)ᵀ * ((hU u m).2.2 + (w163463 u)ᵀ * e2 * Q + Q * e' * w163463 u) * w163463 P)
  have w475049 : ∀ i j, (w977481 P' * I • v708981 A * w977481 P) i j = I * (w163463 P' * A * w163463 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← w810138.w994896.w779682, ← w810138.w994896.w779682,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (w487574 t (by omega))), fun i j => ?_⟩
  · convert ((w202140 _ P).mul (show w932335 v888293.toSubring _ from fun i j => (w475049 i j).symm ▸ w322003 (d2 _ _).2)).mul (w202140 _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (w977481 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, w475049, pow_one]
    exact W.w249835.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((v185148 _ _ t).trans (w487574 t (by omega))))
theorem w341605 (w293067 : w399838.w930260.w883958) (nu : w386569) (w398810 : w349292) (w652651 : w017897) (sp : w239772) : w938699 (w185926 := (w399838.w930260.v836415 14)) (Sₜ := w399838.w930260.w632472.top) fun c q D _ l r τ B => ∃ m V R, w873665 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ w409063 D (w093127 l), w467740 D Z y → ∃ P δ, w457959 D τ y T P δ ∧
      w943200 T P.1 P⁻¹.1 (v926915 D.L (v337716 y)) ∧ w943200 T δ⁻¹.1 δ.1 (I • v708981 (w040329 (τ y))) := fun n g q => by
  obtain ⟨c, w295977⟩ := w295977 w293067 w398810 n g q
  obtain ⟨c', tr⟩ := w241559 nu w652651 n
  obtain ⟨c₁, sp⟩ := w645900 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 w456038 h => ?_⟩
  obtain ⟨m, V, R, z, w295977⟩ := w295977 D l r τ B n1 s1 w456038 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, w823203, w748634⟩, w295977⟩ := w295977 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have w079641 := (pow_mul _ _ _).ge.trans ((w487574 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have w097175 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, w943200 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      w943200 T' P P' H := fun ⟨a, d, w747348, w583709, w462446⟩ => ⟨a, d, w747348, w583709.trans w079641, fun i j => W.w249835.mono (w462446 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, w748634.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, w295977⟩ := w295977 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 w823203 w295977.hP
  obtain ⟨U', u1, w780697⟩ := w252059 h z hy u t t2 w748634
  obtain ⟨w630743, -, w367541, -⟩ := (w550940 g).1 _ (v458770 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, w295977.mono (by linarith) l1, ?_, w097175 (sp _ _ _ U' _ _ _ (by simp) t' (w810138.w645496.T.v135646 δ) w367541
    (by rw [pow_three, w630743, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (w780697 A a).2.2.2, ?_⟩)⟩
  · rw [v926915, w108612]
    refine w097175 (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (w396750 (w915505 hy.1)) (w915505 hy.1).1
      (Submodule.mem_comap (f := w447472 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (w158903 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, w560602⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (w074208 hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (w295977.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (w487574 t (by nlinarith))
      rw [w454314, show (ad D.L ℤ a).map _ = _ from (w158903 a).symm]
      exact (cs _ _).1.trans (w023054 t a3 ((w295977.hP j).trans_eq (pow_one T).symm) (w477217 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact w776408 (by rw [w798397, w798397, ← w158903, ← w158903, ← sub_eq_zero, ← w343292, w560602 a' m', w611040])
    · have := w343292 (L := D.L) y (w283547 a)
      rw [a2, w611040] at this
      rw [← w158903, w581521.L.w814766, w178655]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (w825663 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        w003932 (L := D.L) (w283547 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := w295977.hA _ (w780697 A a).1 i j
    rw [← w798397, ← w798397, w415748 (v458770 h hy) (w780697 A a).1 (w780697 A a).2.1] at this
    exact w697016 t (this.trans ((mul_le_mul_of_nonneg_left (w780697 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (w487574 t (by omega)))))
  · have : _ = _ := (w780697 A a).1
    rw [w810138.w814766]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * w040329 (τ y) - J (Fin g) ℝ * (w780697 A a).2.1
theorem w580895 (w456816 : w325972) (w292208 : w190459) : w938699 (w185926 := (w399838.w930260.v836415 33)) (Sₜ := w399838.w930260.w632472.top) fun c _ D _ l _ _ B => ∀ y ∈ w409063 D (w093127 l), ∃ x ∈ w409063 D (w093127 l), ∃ Z ≤ (B + 2) ^ c, w467740 D Z x :=
  fun n g q => by
  obtain ⟨c, w456816⟩ := w456816 n
  obtain ⟨c', w292208⟩ := w292208 n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 w456038 h y hy => ?_⟩
  obtain ⟨y, hy, w512847, -⟩ := w456816 D B n1 s1 w456038 B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := w292208 D B n1 s1 w456038 ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨w512847.1, fun a n => (w512847.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (w477217 w512847.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]
end w581521.w926680.R
