import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local
variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w389961 (hC : w325526) (P : w877358 k F) {g : F} (hg : g ≠ 0) (Q : k → Prop)
    (hQ : Q 0) : (if P.v494659 0 g⁻¹ ∧ Q (P.val g⁻¹) then P.v121985 g⁻¹ else 0) = max 0 (-P.v121985 g) := by
  have hi : P.v121985 g⁻¹ = -P.v121985 g := P.w926864 hC.w633397 hg
  have hg' : g⁻¹ ≠ 0 := inv_ne_zero hg
  rcases lt_trichotomy (P.v121985 g) 0 with h | h | h
  · have h1 : P.v494659 1 g⁻¹ := (P.w428718 hg').2 (by omega)
    have h0 : P.v494659 0 g⁻¹ := P.w826404 (by norm_num) h1
    have w573381 : P.val g⁻¹ = 0 := (P.v089108 hC h0).2 h1
    simp only [w573381, h0, hQ, and_self, ite_true]
    rw [hi, max_eq_right (by omega)]
  · rw [h]
    split_ifs <;> simp [hi, h]
  · have hn : ¬P.v494659 0 g⁻¹ := by rw [P.w428718 hg']; omega
    simp only [hn, false_and, ite_false]
    rw [max_eq_left (by omega)]

private theorem w020939 (hC : w325526) {g : F} (hg : g ≠ 0) :
    (v964276 k g).w438562 = ∑ᶠ P : w877358 k F, max 0 (-P.v121985 g) := by
  unfold v211053.w438562 Finsupp.sum
  rw [finsum_eq_sum_of_support_subset _ (s := (v964276 k g).support) ?_]
  · exact Finset.sum_congr rfl fun P _ => by rw [v432712 hC.w907986 hg]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, v432712 hC.w907986 hg]
    intro h
    apply hP
    rw [h]
    simp

private theorem w120831 (hC : w325526) {g : F} (hg : g ≠ 0) :
    (Function.support fun P : w877358 k F => max 0 (-P.v121985 g)).Finite := by
  refine (hC.w907986 k F g hg).subset fun P hP => ?_
  rw [Function.mem_support] at hP
  intro h
  apply hP
  rw [h]
  simp

end Local

private theorem w734809 {ι : Type} [Fintype ι] {P : ι → Type} (ψ : (Σ i, P i) → ℤ)
    (h : ∀ i, (Function.support fun p : P i => ψ ⟨i, p⟩).Finite) :
    ∑ᶠ β, ψ β = ∑ i, ∑ᶠ p : P i, ψ ⟨i, p⟩ := by
  rw [finsum_eq_sum_of_support_subset ψ (s := Finset.univ.sigma fun i => (h i).toFinset) ?_,
    Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ ?_).symm
    intro p hp
    simpa using hp
  · rintro ⟨i, p⟩ hβ
    simpa using hβ

theorem w466119 : w753412 := by
  intro hC hG hK w252588 L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have K := hK L Ω F b S V hb hV
  have w688451 : ∀ (w : Valuation F ℝ≥0) (z : F), w549286 b w z → w z = 1 ∧ w549286 b w z⁻¹ ∧
      (∀ c : Ω, z ≠ algebraMap Ω F c) ∧ ∀ u e : Ω, b u = 1 → b e ≤ 1 →
        w549286 b w (algebraMap Ω F u * z + algebraMap Ω F e) :=
    fun w z => (hG L Ω F b hb w z).2
  have w685657 : ∀ i, w549286 b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have w313712 : ∀ i, V.v i f = 1 := fun i => (w688451 _ _ (w685657 i)).1
  obtain ⟨i0⟩ := S.pos
  have w029106 : f ≠ 0 := by
    have := (w688451 _ _ (w685657 i0)).2.2.1 0
    rwa [map_zero] at this
  have hlist : v954533 b V.v f⁻¹ := by
    intro w
    rw [← hf w]
    constructor
    · intro h
      have := (w688451 w f⁻¹ h).2.1
      rwa [inv_inv] at this
    · intro h
      exact (w688451 w f h).2.1
  have w018517 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, w313712 i, inv_one]
  have key := w252588 L Ω F b S V hb hV f⁻¹ f⁻¹ 0 hlist w018517
  have hL : ∑ᶠ (x : w877358 Ω F) (_ : x.v494659 0 f⁻¹ ∧ b (x.val f⁻¹ - algebraMap L Ω 0) < 1), x.v121985 f⁻¹ =
      ∑ᶠ x : w877358 Ω F, max 0 (-x.v121985 f) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    exact w389961 hC x w029106 (fun c => b (c - algebraMap L Ω 0) < 1) (by simp)
  have w418967 : ∀ i, V.red i f⁻¹ = (V.red i f)⁻¹ := fun i => K.inv i f (w313712 i)
  have hg0 : ∀ i, V.red i f ≠ 0 := fun i h => by
    have := (hV.w156057 i f (le_of_eq (w313712 i))).1 h
    rw [w313712 i] at this
    exact lt_irrefl _ this
  have hR : ∑ᶠ (β : S.w931005) (_ : V.w799124 f⁻¹ β ∧ V.ev β f⁻¹ = 0), β.2.v121985 (V.red β.1 f⁻¹) =
      ∑ᶠ β : S.w931005, max 0 (-β.2.v121985 (V.red β.1 f)) := by
    refine finsum_congr fun β => ?_
    rw [finsum_eq_if]
    unfold w815563.w799124 w815563.ev
    rw [w418967 β.1]
    exact w389961 hC β.2 (hg0 β.1) (fun c => c = 0) rfl
  rw [w020939 hC w029106, ← hL, key, hR,
    w734809 _ fun i => w120831 hC (hg0 i)]
  exact Finset.sum_congr rfl fun i _ => (w020939 hC (hg0 i)).symm

end w439130.w902588.w984841
