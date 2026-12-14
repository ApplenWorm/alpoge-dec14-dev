import P.M62711
import P.M92282
set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix w249175 w249175.P.w044580
open Fintype (card)

theorem w249175.P.w814753 (w661475 : w249175.w573538) (w626225 : w249175.w392073) : w249175.w435170 := by
  intro ι κ μ _ _ _ R δ β F G hR hz
  let s : κ ⊕ μ → MvPolynomial ι Q := Sum.elim (fun i => v662648 (F i)) fun i => v662648 (G i)
  obtain ⟨t, w933174, hm⟩ := w626225 ι R (Set.range s) (by omega) (by
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨δ, by omega, w182276 _⟩, ⟨β, by omega, w182276 _⟩]) fun y h =>
    hz y (funext fun i => (w556762 y (G i)).symm.trans (h _ ⟨.inr i, rfl⟩))
      (funext fun i => (w556762 y (F i)).symm.trans (h _ ⟨.inl i, rfl⟩))
  have x1 := w661475.2.1 1 R
  have w838305 := w661475.2.2.1 1 R (w731930 1 R) le_rfl
  rw [one_add_one_eq_two] at w838305
  generalize w731930 1 R = x at w933174 x1 w838305
  generalize w731930 2 R = Y at w838305 ⊢
  have w698452 : 4 ≤ x ∧ card ι ≤ x ∧ δ ≤ x ∧ β ≤ x := by
    clear w838305
    omega
  have x0 : 0 < x := lt_of_lt_of_le four_pos w698452.1
  obtain ⟨W, _, _, c, γ, j, M, w333408, c1, c2, w915672, hM, d0⟩ := v537254 t s hm
  obtain ⟨n1, w570428⟩ := v952775 x t (card ι) (card W) w698452.1 w933174 w698452.2.1 w333408
  replace n1 := n1.trans w838305
  replace w570428 := w570428.trans w838305
  clear w838305
  refine ⟨M.det, d0, fun k hk => ?_, fun v => ?_⟩
  · rw [det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => ?_)
    rw [hM]
    generalize j (σ i) = q
    rcases q with l | l
    exacts [w616247 k _ (fun w => hk (some (.inl (l, w)))) _ _, w616247 k _ (fun w => hk (some (.inr (l, w)))) _ _]
  have w966260 : 1 ≤ v558972 v (co F G) := (map_one v).ge.trans (w393342 v (co F G) none)
  have w314287 := zero_le_one.trans w966260
  have w857491 : ∀ e ≤ x, wt v (card ι ^ e) * v558972 v (co F G) ≤ wt v (x ^ x) * v558972 v (co F G) := fun e h =>
    mul_le_mul_of_nonneg_right (w322135 v ((Nat.pow_le_pow_left w698452.2.1 e).trans (Nat.pow_le_pow_right x0 h))) w314287
  have en : ∀ a b, v (M a b) ≤ wt v (x ^ x) * v558972 v (co F G) := fun a b => by
    rw [hM]
    generalize j a = q
    rcases q with l | l
    · exact (w412452 v (F l) _ w314287 (fun w => w393342 v (co F G) (some (.inl (l, w)))) _ _).trans (w857491 δ w698452.2.2.1)
    · exact (w412452 v (G l) _ w314287 (fun w => w393342 v (co F G) (some (.inr (l, w)))) _ _).trans (w857491 β w698452.2.2.2)
  have w926895 : 1 ≤ wt v (x ^ x) * v558972 v (co F G) := w966260.trans (le_mul_of_one_le_left w314287 (w294602 v (pow_pos x0 x)))
  have tot : wt v (card W).factorial * (wt v (x ^ x) * v558972 v (co F G)) ^ card W ≤ wt v Y * v558972 v (co F G) ^ Y := by
    rw [mul_pow, ← mul_assoc, ← w386313]
    exact mul_le_mul (w322135 v w570428) (pow_le_pow_right₀ w966260 n1) (pow_nonneg w314287 _) (w716387 v _)
  generalize wt v (x ^ x) * v558972 v (co F G) = E at en w926895 tot
  generalize wt v Y * v558972 v (co F G) ^ Y = K at tot ⊢
  refine ⟨(v743440 v M (fun _ => E) en).trans (by rw [Finset.prod_const, Finset.card_univ]; exact tot), fun y w253539 hG => ?_⟩
  obtain ⟨i0, w802658⟩ := Function.ne_iff.1 w253539
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨i, hi⟩ : ∃ i, v (y i) = v558972 v y := exists_eq_ciSup_of_finite (f := fun i => v (y i))
  have m0 : 0 < v558972 v y := (v.pos w802658).trans_le (w393342 v y i0)
  obtain ⟨w, hw⟩ := c2 (Finsupp.single i t) (Finsupp.degree_single _ _)
  obtain ⟨z, hz⟩ : ∃ z : W → Q, ∀ b, z b = eval y (monomial (c b) 1) := ⟨_, fun _ => rfl⟩
  have w174216 : v (z w) = v558972 v y ^ t := by rw [hz, hw, ← X_pow_eq_monomial, map_pow, eval_X, map_pow, hi]
  have hom : ∀ (P : MvPolynomial ι Q) d, P.IsHomogeneous d → ∑ b, z b • P.coeff (c b) = if d = t then eval y P else 0 := fun P d hP => by
    split_ifs with q
    · rw [q] at hP
      refine Eq.trans ?_ (congrArg (eval y) (w915672 P hP)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hz, eval_monomial, eval_monomial, one_mul, smul_eq_mul, mul_comm]
    · exact Finset.sum_eq_zero fun b _ => by rw [hP.coeff_eq_zero fun e => q (e.symm.trans (c1 b)), smul_zero]
  have w858269 : 0 ≤ v558972 v y ^ t * v558972 v (F *ᵥ v454453 δ y) / v558972 v y ^ δ :=
    div_nonneg (mul_nonneg (pow_pos m0 t).le (w986438 v _)) (pow_pos m0 δ).le
  have hb : ∀ a, v (∑ b, z b • M a b) ≤ v558972 v y ^ t * v558972 v (F *ᵥ v454453 δ y) / v558972 v y ^ δ := fun a => by
    simp only [hM]
    generalize j a = q
    rcases q with l | l
    · change v (∑ b, z b • (monomial (γ a) 1 * v662648 (F l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (w182276 (F l)))]
      split_ifs with q
      · rw [map_mul, map_mul, w556762, le_div_iff₀ (pow_pos m0 δ), ← q, pow_add, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (v319936 v y _) (pow_pos m0 δ).le) (w393342 v (F *ᵥ v454453 δ y) l) (v.nonneg _)
          (mul_nonneg (pow_pos m0 _).le (pow_pos m0 δ).le)
      · exact (map_zero v).trans_le w858269
    · change v (∑ b, z b • (monomial (γ a) 1 * v662648 (G l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (w182276 (G l)))]
      have w586492 : G l ⬝ᵥ v454453 β y = 0 := congrFun hG l
      rw [map_mul, w556762, w586492, mul_zero, ite_self]
      exact (map_zero v).trans_le w858269
  have dl := v743440 v (M.updateCol w fun a => ∑ b, z b • M a b)
    (fun b => E * if b = w then v558972 v y ^ t * v558972 v (F *ᵥ v454453 δ y) / v558972 v y ^ δ else 1) fun a b => by
      rw [updateCol_apply]
      split_ifs
      · exact (hb a).trans (le_mul_of_one_le_left w858269 w926895)
      · exact (en a b).trans_eq (mul_one E).symm
  rw [det_updateCol_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    smul_eq_mul, map_mul, w174216, ← mul_assoc] at dl
  have d2 := dl.trans (mul_le_mul_of_nonneg_right tot w858269)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos m0 δ), mul_assoc, mul_left_comm K] at d2
  exact le_of_mul_le_mul_left d2 (pow_pos m0 t)
