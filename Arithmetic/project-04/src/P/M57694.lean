import Mathlib
set_option autoImplicit false

namespace w232442.w654792
open Set Filter MvPolynomial

section w382937
variable {A A' ι ν ρ Y : Type} [CommRing A] [CommRing A'] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ρ] [DecidableEq ρ]
  (u : (ρ → ν) → A) (c : ι × ν → Y → A) (J₀ : ρ → ν)
def w382937 (x : ι × ν) : Y ⊕ ι × ν → A := Sum.elim (fun y => c x y * u J₀) fun y =>
  (if x = y then u J₀ else 0) - ∑ i, if x = (y.1, J₀ i) then u (Function.update J₀ i y.2) else 0
omit [Fintype ι] [Fintype ν] in
theorem w186668 (f : A →+* A') (x : ι × ν) (y : Y ⊕ ι × ν) : f (w382937 u c J₀ x y) = w382937 (fun J => f (u J)) (fun x y => f (c x y)) J₀ x y := by
  cases y <;> simp [w382937, apply_ite f]
theorem w761295 (a : ι × ν → A) (y : Y) : ∑ x, a x * w382937 u c J₀ x (.inl y) = (∑ x, a x * c x y) * u J₀ := by
  simp [w382937, Finset.sum_mul, mul_assoc]
theorem w679409 (a : ι × ν → A) (o : ι) (j : ν) :
    ∑ x, a x * w382937 u c J₀ x (.inr (o, j)) = a (o, j) * u J₀ - ∑ i, a (o, J₀ i) * u (Function.update J₀ i j) := by
  simp only [w382937, Sum.elim_inr, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp
end w382937

section pass
variable {Ω X Y σ G : Type} [Field Ω] [AddCommMonoid G] {wt : σ → G} {d : G} {U : Filter ℕ} {κ : ℕ → Type} [∀ p, Field (κ p)]
  {O : ℕ → ValuationSubring Ω} (r : ∀ p, O p →+* κ p) (hr : ∀ p a, r p a = 0 → (O p).valuation a < 1) {t : ℕ → σ → Ω} {t' : σ → Ω}
  (H : ∀ (P : MvPolynomial σ Ω) d, P.IsWeightedHomogeneous wt d → (∀ᶠ p in U, (O p).valuation (eval (t p) P) < 1) → eval t' P = 0)
include hr H
theorem v616128 [Fintype X] [DecidableEq X] (w430093 : ∀ B : X → Y → Ω, LinearIndependent Ω B → ∃ J : X → Y, (Matrix.of fun x y => B x (J y)).det ≠ 0)
    (P : X → Y → MvPolynomial σ Ω) (hP : ∀ x y, (P x y).IsWeightedHomogeneous wt d)
    (h : ∀ᶠ p in U, ∃ (E : X → Y → O p) (a : X → κ p), (∀ x y, eval (t p) (P x y) = E x y) ∧ a ≠ 0 ∧ ∀ y, ∑ x, a x * r p (E x y) = 0) :
    ∃ a : X → Ω, a ≠ 0 ∧ ∀ y, ∑ x, a x * eval t' (P x y) = 0 := by
  have : ¬ LinearIndependent Ω fun x y => eval t' (P x y) := fun li => by
    obtain ⟨J, w513829⟩ := w430093 _ li
    refine w513829 (((eval t').map_det (Matrix.of fun x y => P x (J y))).symm.trans (H _ (∑ _x : X, d) ?_ (h.mono ?_)))
    · rw [Matrix.det_apply']
      refine .sum _ _ _ fun π _ => ?_
      rw [← map_intCast (C : Ω →+* MvPolynomial σ Ω)]
      exact .C_mul (.prod _ _ _ fun _ _ => hP _ _) _
    · rintro p ⟨E, a, e, a0, z⟩
      have e' : eval (t p) (Matrix.of fun x y => P x (J y)).det = ((Matrix.of fun x y => E x (J y)).det : O p) := by
        rw [RingHom.map_det]
        refine Eq.trans (congrArg Matrix.det ?_) ((O p).subtype.map_det _).symm
        ext x y
        exact e x (J y)
      rw [e']
      refine hr p _ ?_
      rw [RingHom.map_det]
      exact Matrix.exists_vecMul_eq_zero_iff.1 ⟨a, a0, funext fun y => z (J y)⟩
  obtain ⟨a, z, x, hx⟩ := Fintype.not_linearIndependent_iff.1 this
  exact ⟨a, fun e => hx (congrFun e x), fun y => by simpa using congrFun z y⟩

theorem w699035 {ι ν ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ρ] [DecidableEq ρ]
    (w430093 : ∀ B : ι × ν → Y ⊕ ι × ν → Ω, LinearIndependent Ω B → ∃ J : ι × ν → Y ⊕ ι × ν, (Matrix.of fun x y => B x (J y)).det ≠ 0)
    (q : (ρ → ν) → MvPolynomial σ Ω) (hq : ∀ J, (q J).IsWeightedHomogeneous wt d) (c : ι × ν → Y → Ω) (J₀ : ρ → ν) {u' : (ρ → ν) → Ω}
    (e' : ∀ J, eval t' (q J) = u' J) (u0 : u' J₀ ≠ 0)
    (h : ∀ᶠ p in U, ∃ (u : (ρ → ν) → O p) (c' : ι × ν → Y → O p) (a : ι × ν → κ p), (∀ J, eval (t p) (q J) = u J) ∧ (∀ x y, c x y = c' x y) ∧ a ≠ 0 ∧
      (∀ y, ∑ x, a x * r p (c' x y) = 0) ∧ ∀ o j, a (o, j) * r p (u J₀) - ∑ i, a (o, J₀ i) * r p (u (Function.update J₀ i j)) = 0) :
    ∃ a : ι × ν → Ω, a ≠ 0 ∧ (∀ y, ∑ x, a x * c x y = 0) ∧ ∀ o j, a (o, j) * u' J₀ - ∑ i, a (o, J₀ i) * u' (Function.update J₀ i j) = 0 := by
  have it : ∀ (b : Prop) [Decidable b] J, (if b then q J else 0).IsWeightedHomogeneous wt d := fun b _ J => by
    split_ifs
    exacts [hq J, isWeightedHomogeneous_zero _ _ _]
  obtain ⟨a, a0, z⟩ := v616128 r hr H w430093 (w382937 q (fun x y => C (c x y)) J₀) (d := d) (fun x y => by
    cases y with
    | inl y => exact (hq _).C_mul _
    | inr y => exact (it _ _).sub (.sum _ _ _ fun _ _ => it _ _)) (h.mono (by
      rintro p ⟨u, c', a, e1, e2, a0, w617143, w020316⟩
      refine ⟨w382937 u c' J₀, a, fun x y => ?_, a0, fun y => ?_⟩
      · rw [w186668]
        simp only [e1, eval_C, e2]
        exact (w186668 u c' J₀ (O p).subtype x y).symm
      · simp only [w186668]
        rcases y with y | ⟨o, j⟩
        · rw [w761295, w617143, zero_mul]
        · rw [w679409]
          exact w020316 o j))
  simp only [w186668, e', eval_C] at z
  exact ⟨a, a0, fun y => (mul_eq_zero.1 ((w761295 u' c J₀ a y).symm.trans (z _))).resolve_right u0, fun o j => (w679409 u' c J₀ a o j).symm.trans (z _)⟩
end pass

theorem v957874 {Q Ω : Type} [Field Q] [Field Ω] [Algebra Q Ω] {n : ℕ → ℕ} {Z : Type} (N : ℕ) (w : Fin (n N) → Z → Ω) :
    ∃ q : Z → MvPolynomial (Σ a, Fin (n a)) Ω,
      (∀ J, (q J).IsWeightedHomogeneous (fun v => (Finsupp.single v.1 1 : ℕ →₀ ℕ)) (Finsupp.single N 1)) ∧
      ∀ (t : (Σ a, Fin (n a)) → Q) J, eval (algebraMap Q Ω ∘ t) (q J) = (∑ i, t ⟨N, i⟩ • w i) J := by
  refine ⟨fun J => ∑ i, C (w i J) * X ⟨N, i⟩, fun J => ?_, fun t J => ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    exact (isWeightedHomogeneous_X Ω (fun v : Σ a, Fin (n a) => (Finsupp.single v.1 1 : ℕ →₀ ℕ)) ⟨N, i⟩).C_mul _
  · simp only [Function.comp_apply, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]

theorem v956908 {Ω R κ ν : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype ν] (ψ : ν → R) (y : κ → R) :
    ∃ (μ : ℕ) (φ : Fin μ → R) (c : Option κ × ν → κ × Fin μ → Ω), LinearIndependent Ω φ ∧ ∀ (a : Option κ × ν → Ω) i,
      ∑ k, (∑ x, a x * c x (i, k)) • φ k = ∑ j, a (some i, j) • ψ j - (∑ j, a (none, j) • ψ j) * y i := by
  let Φ : (Option κ × ν) × κ → R := fun z => z.1.1.elim (-(ψ z.1.2 * y z.2)) fun i => if i = z.2 then ψ z.1.2 else 0
  have := Module.Finite.span_of_finite Ω (finite_range Φ)
  let β := Module.finBasis Ω (Submodule.span Ω (range Φ))
  refine ⟨_, fun k => β k, fun x z => β.repr ⟨Φ (x, z.1), Submodule.subset_span ⟨_, rfl⟩⟩ z.2,
    β.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _), fun a i => ?_⟩
  have e : ∀ x, ∑ k, β.repr ⟨Φ (x, i), Submodule.subset_span ⟨_, rfl⟩⟩ k • (β k : R) = Φ (x, i) := fun x => by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (β.sum_repr ⟨Φ (x, i), Submodule.subset_span ⟨_, rfl⟩⟩)
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, e]
  rw [Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_comm]
  simp [Φ, Finset.sum_mul, sub_eq_neg_add]

section w460362
variable {L L' : Type} [Field L] [Field L'] {O : ValuationSubring L'} {α : L →+* L'}
variable (O α) in
def w765278 (γ : (O.comap α).ValueGroup) (γ' : O.ValueGroup) : Prop := ∃ c, (O.comap α).valuation c = γ ∧ O.valuation (α c) = γ'
variable {γ δ : (O.comap α).ValueGroup} {γ' δ' : O.ValueGroup}
theorem w765278.val (c : L) : w765278 O α ((O.comap α).valuation c) (O.valuation (α c)) := ⟨c, rfl, rfl⟩
theorem w765278.v122109 : w765278 O α 1 1 := ⟨1, by simp, by simp⟩
theorem w765278.mul (a : w765278 O α γ γ') (b : w765278 O α δ δ') : w765278 O α (γ * δ) (γ' * δ') := by
  obtain ⟨c, rfl, rfl⟩ := a
  obtain ⟨d, rfl, rfl⟩ := b
  exact ⟨c * d, by simp, by simp⟩
theorem w765278.pow (a : w765278 O α γ γ') (n : ℕ) : w765278 O α (γ ^ n) (γ' ^ n) := by
  obtain ⟨c, rfl, rfl⟩ := a
  exact ⟨c ^ n, by simp, by simp⟩
theorem w765278.le (a : w765278 O α γ γ') (b : w765278 O α δ δ') : γ ≤ δ ↔ γ' ≤ δ' := by
  obtain ⟨c, rfl, rfl⟩ := a
  obtain ⟨d, rfl, rfl⟩ := b
  have : (O.comap α).valuation.IsEquiv (O.valuation.comap α) := Valuation.isEquiv_iff_val_le_one.2 fun {x} => by
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl
  exact this c d
theorem w765278.v269580 (a : w765278 O α γ γ') (b : w765278 O α δ δ') : γ < δ ↔ γ' < δ' := lt_iff_lt_of_le_iff_le (b.le a)
theorem w765278.max (a : w765278 O α γ γ') (b : w765278 O α δ δ') : w765278 O α (max γ δ) (max γ' δ') := by
  rcases le_total γ δ with l | l
  · rwa [max_eq_right l, max_eq_right ((a.le b).1 l)]
  · rwa [max_eq_left l, max_eq_left ((b.le a).1 l)]
theorem w765278.v479243 {ι : Type} (s : Finset ι) {f : ι → L} {f' : ι → L'} (e : ∀ i, α (f i) = f' i) :
    w765278 O α (s.sup fun i => (O.comap α).valuation (f i)) (s.sup fun i => O.valuation (f' i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero _, by rw [map_zero, map_zero]; rfl⟩
  | insert i s _ h => rw [Finset.sup_insert, Finset.sup_insert, ← e i]; exact (w765278.val _).max h
theorem w765278.w373349 {ι : Type} [DecidableEq L] [DecidableEq L'] (s : Finset ι) {f : ι → L} {f' : ι → L'} (e : ∀ i, α (f i) = f' i) :
    w765278 O α ((s.image f).sup (O.comap α).valuation) ((s.image f').sup O.valuation) := by
  rw [Finset.sup_image, Finset.sup_image]
  exact w765278.v479243 s e
theorem w765278.v227210 {I I' : Type} [Fintype I] [Fintype I'] (e : I ≃ I') {f : I → (O.comap α).ValueGroup} {f' : I' → O.ValueGroup}
    (h : ∀ i, w765278 O α (f i) (f' (e i))) : w765278 O α (∏ i, f i) (∏ i, f' i) := by
  choose c c1 c2 using h
  exact ⟨∏ i, c i, by simp [c1], by simp [c2, e.prod_comp f']⟩
theorem w408590 (h : IsDiscreteValuationRing O) (s : Function.Surjective α) : ¬ ∀ x, α x ∈ O := fun o => by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨x, e⟩ := s (π : L')⁻¹
  exact hπ.not_isUnit (IsUnit.of_mul_eq_one ⟨_, o x⟩ (Subtype.ext (by
    show (π : L') * α x = 1
    rw [e, mul_inv_cancel₀ (fun z => hπ.ne_zero (Subtype.ext z))])))
end w460362

theorem w766262 {Ω R L L' I I' : Type} [Field Ω] [Field R] [Field L] [Field L'] [Algebra Ω R] [Algebra Ω L] [Algebra Ω L'] {ι : I → R →ₐ[Ω] L}
    {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L') (h : ∀ i a, α (ι i a) = ι' (e i) a) (p : ⨆ i, (ι' i).fieldRange = ⊤) :
    Function.Surjective α := fun x => by
  have : ⨆ i, (ι' i).fieldRange ≤ α.fieldRange := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι (e.symm i) a, (h _ a).trans (by rw [e.apply_symm_apply]; rfl)⟩
  exact this (p ▸ IntermediateField.mem_top)

end w232442.w654792
