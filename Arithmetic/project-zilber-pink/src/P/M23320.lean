import P.M68061
import P.M88167
import P.M43489
import P.M49511

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w769078
open Matrix w810138 v747052 NormedSpace
open W (w039537 w093127 w997872 w409063 Pair w921278)
open w926680 (w576462 w806956 w770535 w300119 w775528 v153280)
open w926680.A
variable {D : w063846} {m g g' X Y : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a e' : w427199 m ℚ} {z A : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {h : w427199 D.n ℝ} {x y v : w295602 D.n ℝ} {q : ℚ} {i : Fin 2} {l α : w427199 D.n ℚ}
theorem w083786 {n : ℕ} (b c : w427199 n ℚ) : w093127 (b * c) = w093127 b * w093127 c := map_mul w735801 b c
theorem w908488 (b : w427199 m ℚ) : (w093127 b).trace = b.trace := (AddMonoidHom.map_trace (Rat.castHom ℝ) b).symm
theorem w325014.r {b b' : w427199 m ℚ} (j : w325014 ψ b b') : w325014 (w093127 ψ) (w093127 b) (w093127 b') := (w083786 bᵀ ψ).symm.trans ((congrArg w093127 j).trans (w083786 _ _))
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem w934084 (f : w039537 (t i) v = v) : Commute (v647467 ρ v) (w093127 (e i)) := by
  have := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulRight ℝ (w093127 (e i)) ∘ₗ w258383 ρ ∘ₗ (w093127 (1 + t i)).mulVecLin)
    (f₂ := LinearMap.mulLeft ℝ (w093127 (e i)) ∘ₗ w258383 ρ ∘ₗ (w093127 (1 + t i)).mulVecLin) fun k => by
      have u : Pi.basisFun ℝ _ k = w729349 (Pi.single k 1) := funext fun j => by by_cases c : j = k <;> simp [w729349, c]
      have := congrArg w093127 (((p.inv i).2.2.2.2.2.2 ((1 + t i) *ᵥ Pi.single k 1)).1 (by
        rw [mulVec_mulVec, mul_add, mul_one, (p.inv i).2.1, add_comm]))
      rwa [w083786, w083786, w894227, ← w529007, ← u] at this) ((2 : ℝ)⁻¹ • v)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, w364151 (1 + _), map_add,
    map_one, mulVec_smul, add_mulVec, one_mulVec, show w735801 (t i) *ᵥ v = v from f, ← two_smul ℝ v, inv_smul_smul₀ two_ne_zero] at this
theorem w545319 (v) : w325014 (w093127 ψ) (v647467 ρ v) (-v647467 ρ v) := (w751745 p v).trans (mul_neg _ _).symm
theorem w035468 (v) : w325014 (w093127 ψ) (w269734 ρ z v) (-w269734 ρ z v) := by
  rw [w325014, w269734, transpose_add, transpose_smul, add_mul, smul_mul_assoc, w751745 p, w681043.2 p.cm.2.2.2.2.1]; simp [mul_add, add_comm]
omit p in
theorem w316233 {x'} (u : A * w269734 ρ z x = w269734 ρ z x' * A) : A * w961203 ρ z x = w961203 ρ z x' * A := by
  have : A * (Real.pi / 2) • w269734 ρ z x = (Real.pi / 2) • w269734 ρ z x' * A := by rw [mul_smul_comm, u, smul_mul_assoc]
  open scoped Matrix.Norms.Operator in exact SemiconjBy.exp_right this
theorem w668397 (u : w062698 ρ ψ a h (e i) e') : e' * e' = e' ∧ w325014 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨w674330, w399631, -⟩ := w890894 p u
  obtain ⟨-, -, -, w747348, w583709, w462446, -⟩ := p.inv i
  have k : w093127 e' = w391106 w674330 (w093127 (e i)) := by rw [← mul_one (w093127 e'), ← w399631, ← mul_assoc, w]; rfl
  have j : w325014 (w093127 ψ) A A⁻¹ := by rw [w325014, ← mul_one (_ * _), ← w399631, ← mul_assoc, u.1]
  have j' : w325014 (w093127 ψ) A⁻¹ A := by rw [w325014, ← congrArg (A⁻¹ᵀ * ·) u.1, ← mul_assoc, ← mul_assoc, ← transpose_mul, w399631, transpose_one, one_mul]
  have d : e' * e' = e' := w823840 ((w083786 _ _).trans (by rw [k, ← map_mul, ← w083786, w747348, ← k]; rfl))
  have c : w093127 a = w391106 w674330 (w093127 a) := show w093127 a = A * w093127 a * A⁻¹ by rw [u.2.1, mul_assoc, w399631, mul_one]
  refine ⟨d, w823840 ((w083786 _ _).trans (.trans ?_ (w083786 _ _).symm)), w823840 ((w083786 _ _).trans (.trans ?_ (w083786 _ _).symm)),
    Nat.cast_injective (R := ℚ) (Rat.cast_injective (α := ℝ) ?_)⟩
  · have := (j.mul (w325014.r w583709)).mul j'
    rw [← mul_assoc] at this
    exact (congrArg (fun E => w325014 (w093127 ψ) E E) k).mpr this
  · rw [k, c, ← map_mul, ← map_mul, ← w083786, w462446, w083786]
  · rw [← w777707 d, ← w777707 w747348, ← w908488, ← w908488, k]
    exact (trace_mul_cycle A _ A⁻¹).trans (by rw [w674330, one_mul])
omit p in
theorem w601501 (hh : h ∈ w997872 D) (c : w093127 l * h = h * w093127 (t i)) (f : w039537 l v = v) : ∃ w, h *ᵥ w = v ∧ w039537 (t i) w = w :=
  have I := w586945 (w239370 hh)
  ⟨_, I.symm.v153197 v, by rw [← I.v153197 (w039537 _ _), w039537, mulVec_mulVec _ h]; exact congrArg _ (by rw [← w093127, ← c, ← mulVec_mulVec, I.symm.v153197]; exact f)⟩
theorem w918628 (hh : h ∈ w997872 D) (c : w093127 l * h = h * w093127 (t i)) (u : w062698 ρ ψ a h (e i) e') (f : w039537 l v = v) : Commute (v647467 ρ v) (w093127 e') := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨v, rfl, f'⟩ := w601501 hh c f
  exact (IsUnit.of_mul_eq_one _ (w890894 p u).2.1).mul_right_cancel (by
    rw [mul_assoc, w, ← mul_assoc, ← u.2.2, mul_assoc, (w934084 p f').eq, mul_assoc, ← u.2.2, ← mul_assoc, ← mul_assoc, w])
end
variable (ρ ψ a z y e q i l e') in
structure v080436 : Prop where
  id : e' * e' = e' ∧ w325014 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank
  w067924 : ∀ v, w039537 l v = v → Commute (v647467 ρ v) (w093127 e')
  ne : (w409063 D (w093127 l)).Nonempty
  mv : ∀ x ∈ w409063 D (w093127 l), (∃ h ∈ w997872 D, h *ᵥ y = x ∧ w062698 ρ ψ a h (e i) e') ∧ w269734 ρ z x ^ 2 * w093127 e' = -w093127 e' ∧
    Commute (w093127 e') (w269734 ρ z x) ∧ w093127 ψ * w961203 ρ z x * w093127 e' = w093127 ψ * w269734 ρ z x * w093127 e' ∧
    ∀ v ∈ D.pp x, w039537 l v = v → (v647467 ρ v ^ 2 * w093127 e').trace = q * w770535 D x v
variable (R : w765278 ρ ψ a z y t e X q)
include R
theorem w603763 (hx : x ∈ D.X) : (w093127 ψ * w961203 ρ z x).PosDef := w366948 R.pair.1 R.cut.2.1 R.pair.2.2 hx
theorem w564880 (hx : x ∈ D.X) : w325014 (w093127 ψ * w961203 ρ z x) (w093127 a) (-w093127 a) := by
  rw [w325014, ← mul_assoc, w161975 R.pair.1, mul_neg, neg_mul, mul_assoc, mul_assoc, (w175835 R.pair.1 (.refl _) (w220290 R.pair.1 x).symm).eq]
theorem v836415 (n : w300119 D Y α) (c : l * α = α * t i) (r : w964983.w379299 D (w093127 l)) (u : w062698 ρ ψ a (w093127 α) (e i) e') : v080436 ρ ψ a e' z e y q i l := by
  have p := R.pair.1
  replace c := (w083786 _ _).symm.trans ((congrArg w093127 c).trans (w083786 _ _))
  have cm := fun v => w918628 (v := v) p n.2.1 c u
  have x0 : w093127 α *ᵥ y ∈ w409063 D (w093127 l) := ⟨(w239370 n.2.1).2 y R.cut.2.1, by
    rw [mulVec_mulVec, c, ← mulVec_mulVec]; exact congrArg _ (R.cut.2.2.2 i)⟩
  refine ⟨w668397 p u, cm, ⟨_, x0⟩, fun x hx => ?_⟩
  obtain ⟨v, -, rfl, f⟩ := w224524 x0.1 hx.1
  replace f := f _ r hx.2 x0.2
  have w986238 : Commute (w093127 e') (w093127 a) := (w083786 _ _).symm.trans ((congrArg w093127 (w668397 p u).2.2.1.symm).trans (w083786 _ _))
  obtain ⟨A, u, w⟩ := u
  have u' := v438869 (w029953 p v) u
  have w' : w093127 e' * (exp (v647467 ρ v) * A) = exp (v647467 ρ v) * A * w093127 (e i) := by
    rw [← mul_assoc, ← (cm v f).exp_left.eq, mul_assoc, w, mul_assoc]
  have c' : w093127 l * (exp (ad D.L ℝ v) * w093127 α) = exp (ad D.L ℝ v) * w093127 α * w093127 (t i) := by
    rw [← mul_assoc, (Commute.exp_right (show Commute (w093127 l) _ from (r.1.2 v).trans (by rw [f]))).eq, mul_assoc, c, mul_assoc]
  have hh := w745806 (w535715 v) n.2.1
  rw [mulVec_mulVec] at hx ⊢
  generalize exp (v647467 ρ v) * A = A at u' w'
  generalize exp (ad D.L ℝ v) * w093127 α = h at u' c' hh hx
  obtain ⟨w674330, w399631, -⟩ := w890894 p u'
  have two : w269734 ρ z (h *ᵥ y) ^ 2 * w093127 e' = -w093127 e' := (IsUnit.of_mul_eq_one _ w399631).mul_right_cancel (by
    rw [mul_assoc, neg_mul, w', ← mul_assoc, ← (SemiconjBy.pow_right (w046691 p u' y) 2).eq, mul_assoc, ← mul_neg]
    exact congrArg _ (p.two i y R.cut.2.1 (R.cut.2.2.2 i)).1)
  refine ⟨⟨h, hh, rfl, A, u', w'⟩, two, w544379 p w986238 (cm _ hx.2).symm, ?_, fun v w165243 f => ?_⟩
  · rw [mul_assoc, mul_assoc, ← congrArg (w961203 ρ z _ * ·) (LT.A.v288669.w055457 ((mul_assoc _ _ _).symm.trans (sq (w269734 ρ z _) ▸ two))),
      ← mul_assoc (w961203 ρ z _), L.w755093, one_mul]
  obtain ⟨v, rfl, f'⟩ := w601501 hh c' f
  have I := w586945 (w239370 hh)
  obtain ⟨s, b⟩ := w165243
  rw [show w770535 D _ _ = w770535 D y v from I.w770535 y v, ← R.w033404.2.1 i v ⟨h⁻¹ *ᵥ s, by
    rw [← I.v153197 v, ← b, mulVecLin_apply, mulVecLin_apply, I.ad, ← mulVec_mulVec, ← mulVec_mulVec, I.v153197]⟩ f', ← mul_one (_ * w093127 e'), ← w399631,
    ← mul_assoc, mul_assoc _ _ A, w', ← mul_assoc, ← (SemiconjBy.pow_right (u'.2.2 v) 2).eq, mul_assoc A, trace_mul_cycle, w674330, one_mul]
theorem v280951 : z ∈ Submodule.span ℝ {b | ∃ k ≤ m, Odd k ∧ b = w093127 a ^ k} := by
  have p := R.pair.1
  obtain ⟨P, k⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ (w093127 a)).le p.cm.2.2.2.2.2.1
  replace k : z = _ := k.symm.trans ((aeval_eq_aeval_mod_charpoly _ P).trans (Polynomial.aeval_eq_sum_range' (n := m + 1)
    (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le P (charpoly_monic _)).trans_eq (by simp))) _))
  generalize P %ₘ (w093127 a).charpoly = P at k
  have j : -z = ∑ k ∈ Finset.range (m + 1), P.coeff k • (-w093127 a) ^ k := (w913380 p).mul_left_cancel (by
    rw [← w681043.2 p.cm.2.2.2.2.1, k, transpose_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, w325014.pow ((w161975 p).trans (mul_neg _ _).symm) k])
  rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℝ), two_smul, ← sub_neg_eq_add, j, k, ← Finset.sum_sub_distrib]
  refine sum_mem fun k b => ?_
  rcases k.even_or_odd with o | o <;> rw [o.neg_pow]
  · rw [sub_self]; exact zero_mem _
  · have := Submodule.subset_span (R := ℝ) (s := {b | ∃ k ≤ m, Odd k ∧ b = w093127 a ^ k}) ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 b), o, rfl⟩
    exact sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ (neg_mem this))
theorem w073506 (V : v080436 ρ ψ a e' z e y q i l) {k : ℕ} (b : k ≤ m) : ((-a) ^ k * a ^ k * e').trace ≤ (X + 2) ^ (2 * (m * (1 + m) + m)) := by
  have p := R.pair.1
  obtain ⟨x, hx⟩ := V.ne
  have j : w325014 (w093127 ψ) (w093127 a) (-w093127 a) := (w161975 p).trans (mul_neg _ _).symm
  have w := w175835 p (.refl _) (w220290 p x).symm
  obtain ⟨P, P', o, Q⟩ := w534913 (w603763 R hx.1)
  have w468464 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have j' : w325014 (Pᵀ * P) (w093127 a) (-w093127 a) := Q ▸ w564880 R hx.1
  have w747348 := w814977 o j' (by linarith) (T := X + 2) (by
    have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
    rw [neg_mul, trace_neg, ← w083786, w908488]
    push_cast at this
    nlinarith [X.cast_nonneg (α := ℝ)])
  have w583709 : ∀ k, w488775 (X + 2) (k * (1 + m)) (w391106 (mul_eq_one_comm.1 o) (w093127 a ^ k)) := fun k => by
    induction k with
    | zero => exact fun a b => by rw [pow_zero, map_one, one_apply]; split_ifs <;> simp
    | succ k ih => rw [pow_succ, map_mul, add_mul, one_mul, ← add_assoc]; exact ih.mul w468464 w747348
  have := (v804236 (w603763 R hx.1) (w603763 R hx.1) (w.pow_left k).eq (j.pow k) ((w083786 _ _).symm.trans (congrArg w093127 V.id.1)) V.id.2.1.r
    ((V.mv x hx).2.2.1.smul_right _).exp_right).trans ((w088935 o (j'.pow k) w468464 (w583709 k)).trans (w487574 w468464 (b := 2 * (m * (1 + m) + m)) (by nlinarith)))
  rw [w364151 a, w364151 e', ← map_neg, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← w364151, w908488] at this
  exact_mod_cast this

end w581521.w569026.w769078
