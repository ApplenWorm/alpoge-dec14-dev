import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w128203 : w821903 := by
  intro hc hK hSK w962639 k F _ _ _ _ X hg Q
  have hM := hc.w633397
  have hA := hc.w252861
  have hC := hc.w041664
  have hV := hc.w701526
  have hK0 : ∀ P', Q.w345138 P' → Q.Y.K P' = 0 := fun P' hm => ((hSK k F X hg Q).2 P' hm).1
  have uniq : ∀ Δ₁ Δ₂ : w877358 Q.Φ Q.G, Q.v976404 Δ₁ → Q.v976404 Δ₂ → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h₁ h₂
    by_contra w713276
    have hm₁ : ∀ f, Δ₁.v494659 0 (Q.j f) := h₁.1
    have hm₂ : ∀ f, Δ₂.v494659 0 (Q.j f) := h₂.1
    obtain ⟨E, hE⟩ : ∃ E : v211053 Q.Φ Q.G, E = (3 : ℤ) • Q.Y.K - Finsupp.single Δ₂ 1 := ⟨_, rfl⟩
    have hg' : (2 : ℤ) ≤ w236986 Q.Φ Q.G := by rw [Q.w858492]; exact_mod_cast hg
    have w795580 : 2 * (w236986 Q.Φ Q.G : ℤ) ≤ E.v957260 := by
      rw [hE, w670036, w706039, w221478, hc.w350606 _ _ Q.Y]
      linarith
    obtain ⟨q, w880555, w190203, w884245⟩ := ((hK Q.Φ Q.G Q.Y).2 E).2.2.2.2.1 w795580 Δ₁
    have w463963 : E Δ₂ = -1 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₂ h₂.1, Finsupp.single_eq_same]
      norm_num
    have w371426 : E Δ₁ = 0 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₁ h₁.1, Finsupp.single_eq_of_ne w713276]
      norm_num
    have hq3 : q ∈ Q.Y.R 3 0 := by
      refine w916034 hc.w335429 ?_ w880555
      rw [Finsupp.le_def]
      intro P
      have h0 : (0 : ℤ) ≤ Finsupp.single Δ₂ 1 P := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      rw [hE, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      linarith
    rw [(w962639 k F X hg Q).2.2 3 (by norm_num)] at hq3
    have w415429 : ∀ g ∈ Submodule.span Q.Φ (Q.j '' X.R 3 0), Δ₁.v494659 0 g ∧ Δ₂.v494659 0 g ∧ Δ₁.val g = Δ₂.val g := by
      intro g hgs
      induction hgs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, -, rfl⟩ := hx
        exact ⟨hm₁ f, hm₂ f, by rw [h₁.2 f, h₂.2 f]⟩
      | zero =>
        have e₁ := Δ₁.w154774 hM hA hC hV 0
        have e₂ := Δ₂.w154774 hM hA hC hV 0
        rw [map_zero] at e₁ e₂
        exact ⟨Δ₁.w919951 0, Δ₂.w919951 0, by rw [e₁, e₂]⟩
      | add x y _ _ hx hy =>
        exact ⟨hA _ _ Δ₁ 0 _ _ hx.1 hy.1, hA _ _ Δ₂ 0 _ _ hx.2.1 hy.2.1, by
          rw [Δ₁.v854966 hM hA hC hV hx.1 hy.1, Δ₂.v854966 hM hA hC hV hx.2.1 hy.2.1, hx.2.2, hy.2.2]⟩
      | smul c x _ hx =>
        rw [Algebra.smul_def]
        have g₁ := Δ₁.w133803 hC c
        have g₂ := Δ₂.w133803 hC c
        refine ⟨by simpa using Δ₁.w058150 hM g₁ hx.1, by simpa using Δ₂.w058150 hM g₂ hx.2.1, ?_⟩
        rw [Δ₁.v939105 hM hA hC hV g₁ hx.1, Δ₂.v939105 hM hA hC hV g₂ hx.2.1, Δ₁.w154774 hM hA hC hV,
          Δ₂.w154774 hM hA hC hV, hx.2.2]
    have key := w415429 q hq3
    have w112245 := (hc.w335429 _ _ E q).1 w880555
    have h2 : Δ₂.v494659 1 q := by have := w112245 Δ₂; rwa [w463963, neg_neg] at this
    have w291978 : Δ₂.val q = 0 := Δ₂.v994837 hM hA hC hV (by rwa [map_zero, sub_zero])
    have h1 := Δ₁.w086193 hV key.1
    rw [key.2.2, w291978, map_zero, sub_zero, Δ₁.w428718 w190203] at h1
    rw [w371426, add_zero] at w884245
    omega
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
  let ev := Algebra.TensorProduct.productMap (AlgHom.id k Q.Φ) Q.i
  let ψ := AlgEquiv.ofInjective φ Q.inj
  let w521630 : φ.range.toSubring →+* Q.Φ := ev.toRingHom.comp (ψ.symm : φ.range →+* Q.Φ ⊗[k] F)
  have hφ : ∀ (c : Q.Φ) (f : F), φ (c ⊗ₜ f) = algebraMap Q.Φ Q.G c * Q.j f := fun c f => by
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have w000881 : ∀ (c : Q.Φ) (f : F), ev (c ⊗ₜ f) = c * Q.i f := fun c f => by
    simp [ev, Algebra.TensorProduct.productMap_apply_tmul]
  have hI : RingHom.ker w521630 ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have w207513 : ∀ x, φ x ∈ φ.range.toSubring := fun x => AlgHom.mem_range_self φ x
  have hdiff : ∀ f : F, Q.j f - algebraMap Q.Φ Q.G (Q.i f) ∈ B.nonunits := by
    intro f
    refine hIB ⟨ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1), ?_, ?_⟩
    · show ev (ψ.symm (ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1))) = 0
      rw [AlgEquiv.symm_apply_apply, map_sub, w000881, w000881, one_mul, map_one, mul_one, sub_self]
    · show ((ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1) : φ.range) : Q.G) = _
      rw [AlgEquiv.ofInjective_apply, map_sub, hφ, hφ, map_one, one_mul, map_one, mul_one]
  have w496850 : ∀ f : F, Q.j f ∈ B := fun f => by
    have := hAB (w207513 (1 ⊗ₜ f))
    rwa [hφ, map_one, one_mul] at this
  have w536415 : ∀ c : Q.Φ, algebraMap Q.Φ Q.G c ∈ B := fun c => by
    have := hAB (w207513 (c ⊗ₜ 1))
    rwa [hφ, map_one, mul_one] at this
  have w713276 : B ≠ ⊤ := by
    intro htop
    have h := (B.mem_nonunits_iff_or).1 (hdiff X.x)
    rw [htop] at h
    rcases h with h | h
    · have := congrArg Q.Y.D h
      rw [map_sub, ← Q.frame.1, Q.Y.hD, Derivation.map_algebraMap, sub_zero, map_zero] at this
      exact one_ne_zero this
    · exact h (ValuationSubring.mem_top _)
  let Δ : w877358 Q.Φ Q.G := ⟨B, w536415, w713276⟩
  have w124322 : ∀ x ∈ B.nonunits, Δ.v494659 1 x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    have hxB : x ∈ B := (B.valuation_le_one_iff x).1 ((B.mem_nonunits_iff.1 hx).le)
    have hinv : x⁻¹ ∉ B := ((B.mem_nonunits_iff_or).1 hx).resolve_left hx0
    have h0 : 0 ≤ Δ.v121985 x := (Δ.w428718 hx0).1 ((hc.w130204 _ _ Δ x).1 hxB)
    right
    by_contra hlt
    have hx1 : Δ.v121985 x⁻¹ = 0 := by rw [Δ.w926864 hM hx0]; omega
    exact hinv ((hc.w130204 _ _ Δ x⁻¹).2 (Or.inr hx1.symm.le))
  have hΔ : Q.v976404 Δ := by
    refine ⟨fun f => (hc.w130204 _ _ Δ (Q.j f)).1 (w496850 f), fun f => Δ.v994837 hM hA hC hV (w124322 _ (hdiff f))⟩
  exact ⟨Δ, hΔ, fun Δ' h' => uniq Δ' Δ h' hΔ⟩

end w439130.w902588.v878938
