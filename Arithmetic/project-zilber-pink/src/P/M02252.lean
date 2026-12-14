import P.M73508
import P.M32523
import P.M40728
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open MvPolynomial (aeval eval X)
variable {g r M : ℕ}

theorem w344779 : w540499 := by
  classical
  intro r 𝔲 s hs
  let q : w892880 r → 𝔲 →ₗ[ℚ] ℚ := fun μ =>
    ⟨⟨fun S => w693447 S.1 μ, fun _ _ => by simp [w693447, add_mulVec]⟩, fun _ _ => by simp [w693447, smul_mulVec]⟩
  let L := LinearEquiv.ofBijective (LinearMap.pi fun m : s => q m.1) hs
  refine (Classical.skolem (p := fun μ (e : w570889 r → ℤ) =>
    w728383 𝔲 e ∧ (μ ∉ s → e (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e (some μ') = 0)).1 fun μ => ?_
  obtain ⟨c, hc⟩ : ∃ c : s → ℚ, ∀ S : 𝔲, w693447 S.1 μ = ∑ m, c m * w693447 S.1 m.1 := by
    refine ⟨fun m => q μ (L.symm fun j => if m = j then 1 else 0), fun S => ?_⟩
    have := LinearMap.pi_apply_eq_sum_univ ((q μ).comp L.symm.toLinearMap) (L S)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, L.symm_apply_apply] at this
    exact this.trans (Finset.sum_congr rfl fun m _ => mul_comm _ _)
  obtain ⟨F, hF, z, hz⟩ := w047994.w004446 (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : w892880 r → ℚ)
  have off : ∀ μ' ∉ s, (z μ' : ℚ) = F * (Pi.single μ 1 : w892880 r → ℚ) μ' := fun μ' h => by
    rw [← hz, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_eq_zero fun (m : s) _ => Pi.single_eq_of_ne (fun e : μ' = m.1 => h (e ▸ m.2)) _, sub_zero]
  refine ⟨fun o => o.elim (-∑ m, z m) z, ⟨by simp, fun S hS => ?_⟩, fun h e => ?_, fun μ' h e => ?_⟩
  · have a1 : (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : w892880 r → ℚ) ⬝ᵥ w693447 S = 0 := by
      simp only [sub_dotProduct, sum_dotProduct, single_dotProduct, one_mul]
      exact sub_eq_zero.2 (hc ⟨S, hS⟩)
    generalize (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : w892880 r → ℚ) = a at hz a1
    rw [dotProduct] at a1
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add, ← hz, mul_assoc,
      ← Finset.mul_sum, a1]
  · have := off μ h
    rw [show z μ = 0 from e, Pi.single_eq_same, mul_one, Int.cast_zero] at this
    exact hF.ne' (Nat.cast_eq_zero.1 this.symm)
  · have := off μ' h
    rw [Pi.single_eq_of_ne e, mul_zero] at this
    exact Int.cast_eq_zero.1 this

theorem w485238 (S : Matrix (Fin r) (Fin r) ℚ) (o : w570889 r) : v821038 o ⬝ᵥ S *ᵥ v821038 o = o.elim 0 (w693447 S) := by
  cases o
  · exact zero_dotProduct _
  · rfl
theorem w490455 (p : Fin 2 → Polynomial ℂ) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ ∀ t, eval (fun i => (p i).eval t) P = 0 := by
  have : ¬ AlgebraicIndependent ℂ p := fun h => by
    have := h.cardinalMk_le_trdeg
    rw [Polynomial.trdeg_of_isDomain] at this
    simp at this
  rw [algebraicIndependent_iff] at this
  push Not at this
  obtain ⟨P, h1, h2⟩ := this
  refine ⟨P, h2, fun t => ?_⟩
  have := MvPolynomial.comp_aeval_apply p (Polynomial.aeval t) P
  rw [h1, map_zero] at this
  simpa [MvPolynomial.coe_aeval_eq_eval] using this.symm
theorem w561709 {𝔲 : Sub r} (hs : ∀ S ∈ 𝔲, S.IsSymm) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {S : w300491 r} (hS : S ∈ w821985 ℂ 𝔲)
    (c₀ : w570889 r → w529675 g M) {Y : Type} {e : Y → w570889 r → ℤ} (he : ∀ χ, w728383 𝔲 (e χ)) : w902116 c₀ e (T + v394629 g S) = w902116 c₀ e T := by
  have a0 : S.IsSymm ∧ ∀ χ, ∑ o, (e χ o : ℂ) * v385319 S o = 0 := by
    induction hS using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      refine ⟨(hs S hS).map _, fun χ => ?_⟩
      have : ∀ o, v385319 (S.map (Rat.cast : ℚ → ℂ)) o = ((o.elim 0 (w693447 S) : ℚ) : ℂ) / 2 := fun o => by
        rw [← w485238]; simp [v385319, w427383, dotProduct, mulVec]
      simp only [this, ← mul_div_assoc, ← Finset.sum_div]
      rw [div_eq_zero_iff]
      exact .inl (by exact_mod_cast (he χ).2 S hS)
    | zero => exact ⟨isSymm_zero, by simp [v385319]⟩
    | add _ _ _ _ h h' =>
      refine ⟨h.1.add h'.1, fun χ => ?_⟩
      have := congrArg₂ (· + ·) (h.2 χ) (h'.2 χ)
      simpa only [v385319, add_mulVec, dotProduct_add, add_div, mul_add, Finset.sum_add_distrib, add_zero] using this
    | smul c _ _ h =>
      refine ⟨h.1.smul c, fun χ => ?_⟩
      have := congrArg (c * ·) (h.2 χ)
      simpa only [v385319, smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_zero, mul_div_assoc,
        mul_left_comm c] using this
  have a1 : ∀ p : w247873 g r M, w228282.co M (T + v394629 g S) p = w228282.co M T p * ex (v385319 S p.1) := fun ⟨o, c⟩ => by
    rw [← w498731, (w329186 hT isSymm_zero rfl a0.1 1).2, w210605 hT.1, mul_assoc, ← w994896.w958366]
    simp [w226452, v546566, w476996, v385319]
  funext j
  rcases j with p | χ
  · simp only [w902116, Sum.elim_inl, a1]
    exact mul_div_mul_right _ _ (exp_ne_zero _)
  · simp only [w902116, Sum.elim_inr, a1, mul_zpow, Finset.prod_mul_distrib, ex, ← exp_int_mul, ← exp_sum,
      mul_left_comm (e χ _ : ℂ), ← Finset.mul_sum, a0.2, mul_zero, exp_zero, mul_one]

theorem v477196 (w743280 : w008834) : w410146 := by
  classical
  rintro g r M 𝔲 D E _ c₀ ⟨𝒯, w228200, rfl⟩
  rcases isEmpty_or_nonempty (Fin D.n) with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨0, ∅, fun i => h0.elim i, fun T hT => absurd (Subsingleton.elim _ _) (D.model.ne T hT.1)⟩
  let b : Fin D.n → w570889 r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, {f | ∀ T, (T ∈ w982834 g r ∧ ∀ f ∈ 𝒯, f T = 0) → (∀ o, w228282.co M T (o, c₀ o) ≠ 0) →
    aeval (w902116 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T) f = 0}, fun i => ?_,
    fun T hT w713276 => ⟨fun f hf => hf T hT w713276, fun Δ S h1 h2 h3 hN h𝒢 Y e' w681963 j => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [w485238, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have ac := w329186 (M := M) hT.1 h1 h2 h3
  have w309973 : ∀ p : w247873 g r M, Differentiable ℂ fun s => w228282.co M (w754461 T Δ S s) p := fun ⟨o, c⟩ => by
    simp only [fun s => (ac s).2 o c]
    exact (w915305 hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  have w422123 : ∀ (T : w300491 (g + r)) i, D.θ T i = ∏ k, w228282.co M T k ^ D.α i k := fun T i =>
    Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have w129337 : ∀ f ∈ 𝒯, ∀ s, f (w754461 T Δ S s) = 0 := by
    intro f hf
    obtain ⟨k, P, p1, p2, rfl⟩ := w228200 hf
    obtain ⟨Q, rfl⟩ := (v109832 (K := E.toSubfield)).1 p2
    have key : ∀ T : w300491 (g + r), (∀ o, w228282.co M T (o, c₀ o) ≠ 0) →
        (aeval (w902116 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T) (MvPolynomial.bind₁
          (fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i)) Q) = 0 ↔ eval (D.θ T) (Q.map E.toSubfield.subtype) = 0) := by
      intro T w713276
      have a1 : D.θ T = (∏ o, w228282.co M T (o, c₀ o) ^ b i₀ o) • fun i => aeval (w902116 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)
          ((∏ k, X (.inl k) ^ D.α i k) * X (.inr i) : MvPolynomial (w247873 g r M ⊕ Fin D.n) E.toSubfield) := funext fun i => by
        have n1 : ∀ i, ∏ o, w228282.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i =>
          Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (w713276 o)
        have w570428 : ∏ k : w247873 g r M, w228282.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, w228282.co M T (o, c₀ o) ^ b i o := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (w228282.co M T (o, c₀ o))
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, w902116, Sum.elim_inl,
          Sum.elim_inr, div_pow, zpow_sub₀ (w713276 _), zpow_natCast, Finset.prod_div_distrib, w422123, w570428]
        rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
      rw [a1, w145791 p1, MvPolynomial.aeval_bind₁, MvPolynomial.eval_map, mul_eq_zero,
        or_iff_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (w713276 o)))]
      rfl
    have a2 : AnalyticOnNhd ℂ (fun s => eval (D.θ (w754461 T Δ S s)) (Q.map E.toSubfield.subtype)) Set.univ := fun s _ =>
      AnalyticAt.aeval_mvPolynomial (fun i => by
        simp only [w422123]
        exact Finset.analyticAt_fun_prod _ fun k _ => ((w309973 k).analyticAt s).fun_pow _) _
    refine congrFun (a2.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := 0) ?_)
    filter_upwards [h𝒢 _ fun T' hT' hne' => (key T' hne').2 (hT'.2 _ hf), eventually_all.2 fun o =>
      (w309973 (o, c₀ o)).continuous.continuousAt.eventually_ne (by rw [w486723]; exact w713276 o)] with s s1 s2
    exact (key _ s2).1 s1
  have w499379 : w750543 (w536605 (w754461 T Δ S)) := fun p => Differentiable.differentiableOn (by
    simp only [w536605, w754461, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop)
  have := hN (w754461 T Δ S) ⟨w499379, fun t _ => (ac t).1⟩ (w486723 _ _ _) (fun t _ => ⟨(ac t).1, fun f hf => w129337 f hf t⟩)
    fun j => (w490455 fun i => .C (T (j i).1 (j i).2) + .X * .C (Δ (j i).1 (j i).2) +
      .X ^ 2 * .C (v394629 g S (j i).1 (j i).2)).imp fun P hP => ⟨hP.1, fun t _ => by
        rw [← hP.2 t]
        simp only [w536605, w754461, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]⟩
  rw [(((w743280 g r).2.2 T hT.1).2.2.2.2.2 𝔲 D.symm).2.2.2] at this
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs
  obtain ⟨S', a1, a2⟩ := this s hs
  rw [a2, w561709 D.symm hT.1 a1 c₀ w681963]

end w228282.w642562.w231710
