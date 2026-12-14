import P.M26430
import P.M50120

noncomputable section

namespace w439130.w902588

open IntermediateField Module

namespace w813469

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w738311 {N : v752461 L t} {b b' : w267866 L t} (h : w267866.w694117 N b b') : w267866.w694117 N b' b :=
  fun a ha => (h a ha).symm

theorem w064925 {N : v752461 L t} {b b' b'' : w267866 L t} (h : w267866.w694117 N b b')
    (h' : w267866.w694117 N b' b'') : w267866.w694117 N b b'' :=
  fun a ha => (h a ha).trans (h' a ha)

theorem w091995 {N N' : v752461 L t} (hle : N.1 ≤ N'.1) {b b' : w267866 L t}
    (h : w267866.w694117 N' b b') : w267866.w694117 N b b' :=
  fun a ha => h a (hle ha)

theorem w564447 {N : v752461 L t} {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    b.v791575 N = b'.v791575 N := by
  unfold w267866.v791575
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def v409455 (N : v752461 L t) (φ : w267866 L t → ℝ) : Prop :=
  ∀ b b', w267866.w694117 N b b' → φ b = φ b'

def w570089 (N : v752461 L t) (φ : w267866 L t → ℝ) : Prop :=
  ∃ s : Finset (w267866 L t), ∀ b, φ b = 0 ∨ ∃ b' ∈ s, w267866.w694117 N b b'

def w600798 (N : v752461 L t) (σ : w877358 L N.1 → w267866 L t) (φ : w267866 L t → ℝ) : ℝ :=
  ∑ᶠ P, φ (σ P) / ((σ P).v791575 N * finrank L⟮t⟯ N.1)

theorem v409455.mono {N N' : v752461 L t} (hle : N.1 ≤ N'.1) {φ : w267866 L t → ℝ}
    (h : v409455 N φ) : v409455 N' φ :=
  fun b b' hs => h b b' (w091995 hle hs)

theorem w570089.add {N : v752461 L t} {φ ψ : w267866 L t → ℝ} (hφ : w570089 N φ)
    (hψ : w570089 N ψ) : w570089 N (φ + ψ) := by
  classical
  obtain ⟨s₁, h₁⟩ := hφ
  obtain ⟨s₂, h₂⟩ := hψ
  refine ⟨s₁ ∪ s₂, fun b => ?_⟩
  rcases h₁ b with h₁ | ⟨b', hb', hs⟩
  · rcases h₂ b with h₂ | ⟨b', hb', hs⟩
    · left; simp [h₁, h₂]
    · exact Or.inr ⟨b', Finset.mem_union_right _ hb', hs⟩
  · exact Or.inr ⟨b', Finset.mem_union_left _ hb', hs⟩

theorem w570089.smul {N : v752461 L t} {φ : w267866 L t → ℝ} (c : ℝ) (hφ : w570089 N φ) :
    w570089 N (c • φ) := by
  obtain ⟨s, h⟩ := hφ
  refine ⟨s, fun b => ?_⟩
  rcases h b with h | h
  · left; simp [h]
  · exact Or.inr h

section w708501

variable {N : v752461 L t} {π : w267866 L t → w877358 L N.1} {σ : w877358 L N.1 → w267866 L t}

theorem v483019 (hπ : w298568 N π) (hσ : ∀ P, π (σ P) = P) {φ : w267866 L t → ℝ}
    (hφ : w570089 N φ) : ∃ T : Finset (w877358 L N.1), ∀ P ∉ T, φ (σ P) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hφ
  refine ⟨s.image π, fun P hP => ?_⟩
  rcases hs (σ P) with h | ⟨b', hb', w789555⟩
  · exact h
  · exfalso
    apply hP
    rw [Finset.mem_image]
    exact ⟨b', hb', by rw [(hπ.2.1 b' (σ P)).mpr (w738311 w789555), hσ]⟩

theorem w293029 {φ : w267866 L t → ℝ} (T : Finset (w877358 L N.1))
    (hT : ∀ P ∉ T, φ (σ P) = 0) :
    w600798 N σ φ = ∑ P ∈ T, φ (σ P) / ((σ P).v791575 N * finrank L⟮t⟯ N.1) := by
  unfold w600798
  apply finsum_eq_sum_of_support_subset
  intro P hP
  by_contra h
  exact hP (by simp only [hT P h, zero_div])

theorem w168911 (hπ : w298568 N π) (hσ : ∀ P, π (σ P) = P) {φ ψ : w267866 L t → ℝ}
    (hφ : w570089 N φ) (hψ : w570089 N ψ) :
    w600798 N σ (φ + ψ) = w600798 N σ φ + w600798 N σ ψ := by
  classical
  obtain ⟨T₁, h₁⟩ := v483019 hπ hσ hφ
  obtain ⟨T₂, h₂⟩ := v483019 hπ hσ hψ
  have h₁' : ∀ P ∉ T₁ ∪ T₂, φ (σ P) = 0 := fun P hP =>
    h₁ P fun h => hP (Finset.mem_union_left _ h)
  have h₂' : ∀ P ∉ T₁ ∪ T₂, ψ (σ P) = 0 := fun P hP =>
    h₂ P fun h => hP (Finset.mem_union_right _ h)
  rw [w293029 _ h₁', w293029 _ h₂',
    w293029 (φ := φ + ψ) _ fun P hP => by simp [h₁' P hP, h₂' P hP],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.add_apply, add_div]

theorem w974049 (hπ : w298568 N π) (hσ : ∀ P, π (σ P) = P) {φ : w267866 L t → ℝ} (c : ℝ)
    (hφ : w570089 N φ) : w600798 N σ (c • φ) = c * w600798 N σ φ := by
  obtain ⟨T, hT⟩ := v483019 hπ hσ hφ
  rw [w293029 _ hT, w293029 (φ := c • φ) T fun P hP => by simp [hT P hP],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem w788411 (hM : w420554) (hc : w030724 L N.1) (hπ : w298568 N π) (b : w267866 L t)
    (hu : 0 < b.v791575 N) (a : N.1) : a ∈ (π b).R ↔ b.1 a ≤ 1 := by
  have := hc
  rw [hM L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [w877358.v494659]
  rw [w877358.w428718 _ ha]
  have h := hπ.2.2 b a
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have w055743 : (0 : ℝ) < b.1 a := by
    have : b.1 (a : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha'
    exact_mod_cast pos_iff_ne_zero.mpr this
  constructor
  · intro h0
    by_contra h1
    rw [not_le] at h1
    have hl : w553964 (b.1 a) < 0 := by
      unfold w553964
      exact neg_neg_of_pos (Real.log_pos (by exact_mod_cast h1))
    rw [h] at hl
    have : (0 : ℝ) ≤ ((π b).v121985 a : ℝ) := by exact_mod_cast h0
    nlinarith
  · intro h1
    have hl : 0 ≤ w553964 (b.1 a) := by
      unfold w553964
      exact neg_nonneg.mpr (Real.log_nonpos w055743.le (by exact_mod_cast h1))
    rw [h] at hl
    exact_mod_cast nonneg_of_mul_nonneg_left hl hu

end w708501

theorem w086525 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : w877358 k F}
    (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section w938593

variable {N N' : v752461 L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1]
  [FiniteDimensional N.1 N'.1] {π : w267866 L t → w877358 L N.1} {π' : w267866 L t → w877358 L N'.1}

theorem w444082 (hM : w420554) (hc : w030724 L N.1) (hc' : w030724 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : w298568 N π)
    (hπ' : w298568 N' π') (b : w267866 L t) (hu : 0 < b.v791575 N) (hu' : 0 < b.v791575 N') :
    (π' b).v746011 N.1 = π b := by
  apply w086525
  ext a
  simp only [w877358.v746011, ValuationSubring.mem_comap]
  rw [w788411 hM hc' hπ' b hu', w788411 hM hc hπ b hu, hcoe]

theorem w676582 (hC : w325526) (hc : w030724 L N.1) (hc' : w030724 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : w298568 N π)
    (hπ' : w298568 N' π') (b : w267866 L t) (hu : 0 < b.v791575 N) (hu' : 0 < b.v791575 N') :
    (((π' b).w444202 N.1 : ℕ) : ℝ) = b.v791575 N / b.v791575 N' := by
  have := hc
  have w893953 := w444082 hC.w130204 hc hc' hcoe hπ hπ' b hu hu'
  have h1 := hπ'.2.2 b (algebraMap N.1 N'.1 (π b).v901826)
  have h2 := hπ.2.2 b (π b).v901826
  rw [hcoe] at h1
  rw [h1, w877358.w768506 _ hC.w477299] at h2
  unfold w877358.w444202
  rw [w893953]
  set z := (π' b).v121985 (algebraMap N.1 N'.1 (π b).v901826)
  have hz : (z : ℝ) = b.v791575 N / b.v791575 N' := by
    rw [eq_div_iff hu'.ne', h2]
    simp
  have w333658 : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [hz]; positivity
    exact_mod_cast this
  rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg w333658]

end w938593

theorem w545712 (hC : w325526) (hu : ∀ (M : v752461 L t) (b : w267866 L t), 0 < b.v791575 M)
    {N N' : v752461 L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1] [FiniteDimensional N.1 N'.1]
    (hc : w030724 L N.1) (hc' : w030724 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a)
    (w795580 : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1)
    {π : w267866 L t → w877358 L N.1} {π' : w267866 L t → w877358 L N'.1} (hπ : w298568 N π)
    (hπ' : w298568 N' π') {σ : w877358 L N.1 → w267866 L t} {σ' : w877358 L N'.1 → w267866 L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : w267866 L t → ℝ} (hfac : v409455 N φ)
    (hfin : w570089 N φ) : w600798 N' σ' φ = w600798 N σ φ := by
  classical
  have := hc
  have := hc'
  have := N.2
  obtain ⟨T, hT⟩ := v483019 hπ hσ hfin
  choose S hS hsum using fun P : w877358 L N.1 => hC.w923216 L N.1 N'.1 P
  have w893953 : ∀ b, (π' b).v746011 N.1 = π b := fun b =>
    w444082 hC.w130204 hc hc' hcoe hπ hπ' b (hu N b) (hu N' b)
  have w789555 : ∀ Q, w267866.w694117 N (σ' Q) (σ (Q.v746011 N.1)) := fun Q => by
    apply (hπ.2.1 _ _).mp
    rw [← w893953, hσ', hσ]
  have w220495 : ∀ Q, φ (σ' Q) / ((σ' Q).v791575 N' * finrank L⟮t⟯ N'.1) =
      φ (σ (Q.v746011 N.1)) / ((σ (Q.v746011 N.1)).v791575 N * finrank L⟮t⟯ N'.1) * Q.w444202 N.1 := by
    intro Q
    have hr := w676582 hC hc hc' hcoe hπ hπ' (σ' Q) (hu N _) (hu N' _)
    rw [hσ'] at hr
    rw [hr, hfac _ _ (w789555 Q), w564447 (w789555 Q)]
    have h1 := (hu N (σ (Q.v746011 N.1))).ne'
    have h2 := (hu N' (σ' Q)).ne'
    have h3 : (finrank L⟮t⟯ N'.1 : ℝ) ≠ 0 := by
      rw [w795580]
      have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
      have : 0 < finrank N.1 N'.1 := finrank_pos
      positivity
    field_simp
  have hdisj : (T : Set (w877358 L N.1)).PairwiseDisjoint S := by
    intro P _ P' _ w713276
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    exact w713276 (((hS P Q).mpr hQ).symm.trans ((hS P' Q).mpr hQ'))
  have hsupp : ∀ Q ∉ T.biUnion S, φ (σ' Q) = 0 := by
    intro Q hQ
    rw [hfac _ _ (w789555 Q)]
    apply hT
    intro hP
    exact hQ (Finset.mem_biUnion.mpr ⟨_, hP, (hS _ Q).mp rfl⟩)
  rw [w293029 _ hsupp, w293029 _ hT, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hQ : ∀ Q ∈ S P, Q.v746011 N.1 = P := fun Q hQ => (hS P Q).mpr hQ
  rw [Finset.sum_congr rfl fun Q hQ' => by rw [w220495 Q, hQ Q hQ'], ← Finset.mul_sum]
  have hs : (∑ Q ∈ S P, (Q.w444202 N.1 : ℝ)) = finrank N.1 N'.1 := by exact_mod_cast hsum P
  rw [hs, w795580]
  have h1 := (hu N (σ P)).ne'
  have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
  have : 0 < finrank N.1 N'.1 := finrank_pos
  field_simp

theorem w991333 (hC : w325526) (hu : ∀ (M : v752461 L t) (b : w267866 L t), 0 < b.v791575 M)
    {N N' : v752461 L t} (hle : N.1 ≤ N'.1) (hc : w030724 L N.1) (hc' : w030724 L N'.1)
    {π : w267866 L t → w877358 L N.1} {π' : w267866 L t → w877358 L N'.1} (hπ : w298568 N π)
    (hπ' : w298568 N' π') {σ : w877358 L N.1 → w267866 L t} {σ' : w877358 L N'.1 → w267866 L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : w267866 L t → ℝ} (hfac : v409455 N φ)
    (hfin : w570089 N φ) : w600798 N' σ' φ = w600798 N σ φ := by
  have := N.2
  have := N'.2
  let _ : Algebra N.1 N'.1 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L⟮t⟯ N.1 N'.1 :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hle).commutes x).symm
  have : IsScalarTower L N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FiniteDimensional N.1 N'.1 := FiniteDimensional.right L⟮t⟯ N.1 N'.1
  have hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a := fun a => rfl
  have : Module.Free L⟮t⟯ N.1 := Module.Free.of_divisionRing _ _
  have : Module.Free N.1 N'.1 := Module.Free.of_divisionRing _ _
  have w795580 : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1 := by
    rw [← finrank_mul_finrank L⟮t⟯ N.1 N'.1, Nat.cast_mul]
  exact w545712 hC hu hc hc' hcoe w795580 hπ hπ' hσ hσ' hfac hfin

end w813469

open w813469 in
theorem w282305 : w098480 := by
  intro hC _ hR hU hF hO L Ω _ _ _ t hb
  classical
  have hu : ∀ (N : v752461 L t) (b : w267866 L t), 0 < b.v791575 N := fun N b => (hU L Ω t hb N b).1
  choose w539097 π hπ using hR L Ω t hb
  let σ : ∀ N : v752461 L t, w877358 L N.1 → w267866 L t := fun N => Function.surjInv (hπ N).1
  have hσ : ∀ N P, π N (σ N P) = P := fun N => Function.surjInv_eq (hπ N).1
  have w585416 : ∀ φ, v114827 φ → ∀ N, w570089 N φ := fun φ hφ N =>
    hF L Ω t hb N (fun b => φ b = 0) hφ.2
  have hcmp : ∀ (N₁ N₂ : v752461 L t) (φ : w267866 L t → ℝ), v409455 N₁ φ → v409455 N₂ φ →
      w570089 N₁ φ → w570089 N₂ φ → w600798 N₁ (σ N₁) φ = w600798 N₂ (σ N₂) φ := by
    intro N₁ N₂ φ h₁ h₂ f₁ f₂
    have := N₁.2
    have := N₂.2
    let N₃ : v752461 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
    rw [← w991333 hC hu (N := N₁) (N' := N₃) le_sup_left (w539097 N₁) (w539097 N₃) (hπ N₁) (hπ N₃)
        (hσ N₁) (hσ N₃) h₁ f₁,
      w991333 hC hu (N := N₂) (N' := N₃) le_sup_right (w539097 N₂) (w539097 N₃) (hπ N₂) (hπ N₃)
        (hσ N₂) (hσ N₃) h₂ f₂]
  let I : (w267866 L t → ℝ) → ℝ := fun φ =>
    if h : ∃ N, v409455 N φ then w600798 h.choose (σ h.choose) φ else 0
  have hI : ∀ N φ, v409455 N φ → (∀ N', w570089 N' φ) → I φ = w600798 N (σ N) φ := by
    intro N φ hN hfin
    have h : ∃ N, v409455 N φ := ⟨N, hN⟩
    simp only [I, dite_eq_left h]
    exact hcmp _ _ _ h.choose_spec hN (hfin _) (hfin _)
  have w850081 : w831784 I := by
    refine ⟨fun φ ψ hφ hψ => ?_, fun c φ hφ => ?_, fun φ hφ h0 => ?_, fun N b => ?_⟩
    · obtain ⟨N₁, h₁⟩ := hφ.1
      obtain ⟨N₂, h₂⟩ := hψ.1
      have := N₁.2
      have := N₂.2
      let N₃ : v752461 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      have h₁' : v409455 N₃ φ := v409455.mono (N := N₁) le_sup_left h₁
      have h₂' : v409455 N₃ ψ := v409455.mono (N := N₂) le_sup_right h₂
      rw [hI N₃ (φ + ψ) (fun b b' hs => by simp only [Pi.add_apply, h₁' b b' hs, h₂' b b' hs])
          fun M => (w585416 φ hφ M).add (w585416 ψ hψ M),
        hI N₃ φ h₁' (w585416 φ hφ), hI N₃ ψ h₂' (w585416 ψ hψ),
        w168911 (hπ N₃) (hσ N₃) (w585416 φ hφ N₃) (w585416 ψ hψ N₃)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N (c • φ) (fun b b' hs => by simp only [Pi.smul_apply, hN b b' hs])
          fun M => (w585416 φ hφ M).smul c,
        hI N φ hN (w585416 φ hφ), w974049 (hπ N) (hσ N) c (w585416 φ hφ N)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N φ hN (w585416 φ hφ)]
      exact finsum_nonneg fun P => div_nonneg (h0 _) (mul_nonneg (hu N _).le (Nat.cast_nonneg _))
    · let χ : w267866 L t → ℝ := fun b' => if w267866.w694117 N b b' then b.v791575 N else 0
      show I χ = _
      have hfac : v409455 N χ := by
        intro b' b'' hs
        by_cases h : w267866.w694117 N b b'
        · simp only [χ, ite_eq_left h, ite_eq_left (w064925 h hs)]
        · have h' : ¬w267866.w694117 N b b'' := fun h' => h (w064925 h' (w738311 hs))
          simp only [χ, ite_eq_right h, ite_eq_right h']
      have w983679 : v114827 χ := by
        refine ⟨⟨N, hfac⟩, ?_⟩
        obtain ⟨a, ha, h⟩ := hO L Ω t hb N b
        exact ⟨a, ha, fun b' hb' => ite_eq_right (h b' hb')⟩
      have hT : ∀ P ∉ ({π N b} : Finset (w877358 L N.1)), χ (σ N P) = 0 := by
        intro P hP
        have hs : ¬w267866.w694117 N b (σ N P) := fun hs =>
          hP (Finset.mem_singleton.mpr ((hσ N P).symm.trans (((hπ N).2.1 _ _).mpr hs).symm))
        simp only [χ, ite_eq_right hs]
      have hs : w267866.w694117 N b (σ N (π N b)) := ((hπ N).2.1 _ _).mp (hσ N _).symm
      rw [hI N χ hfac (w585416 χ w983679), w293029 _ hT, Finset.sum_singleton]
      simp only [χ, ite_eq_left hs]
      rw [← w564447 hs]
      have := N.2
      have h1 := (hu N b).ne'
      have h2 : (finrank L⟮t⟯ N.1 : ℝ) ≠ 0 := by
        have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
        positivity
      field_simp
  unfold v463997
  exact Classical.epsilon_spec ⟨I, w850081⟩

end w439130.w902588
