import Mathlib
import P.M07519
set_option autoImplicit false

noncomputable section

namespace w810138.F

open MvPolynomial Finset

section w738162

variable {κ : Type}

private theorem w310208 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k)
    (s : ℂ) (x : κ → ℂ) : eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    w795580]
  ring

private def v089293 (c₀ : κ) (F : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ i ∈ range (F.totalDegree + 1), MvPolynomial.X c₀ ^ (F.totalDegree - i) * homogeneousComponent i F

private theorem w732702 (c₀ : κ) (F : MvPolynomial κ ℂ) :
    (v089293 c₀ F).IsHomogeneous F.totalDegree := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) c₀ (F.totalDegree - i)).mul
    (homogeneousComponent_isHomogeneous i F)
  rwa [Nat.sub_add_cancel hi'] at this

private theorem v851750 (c₀ : κ) (F : MvPolynomial κ ℂ) (s : ℂ) {y : κ → ℂ} (hy : y c₀ = 1) :
    eval (s • y) (v089293 c₀ F) = s ^ F.totalDegree * eval y F := by
  have hF : eval y F = ∑ i ∈ range (F.totalDegree + 1), eval y (homogeneousComponent i F) := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    rw [map_sum]
  rw [hF]
  simp only [v089293, map_sum, map_mul, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [w310208 (homogeneousComponent_isHomogeneous i F), Pi.smul_apply, hy,
    smul_eq_mul, mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']

private theorem w799571 {c₀ : κ} {P : Ideal (MvPolynomial κ ℂ)}
    (h1 : MvPolynomial.X c₀ - 1 ∈ P) {F : MvPolynomial κ ℂ} (hF : F ∈ P) : v089293 c₀ F ∈ P := by
  have hdiff : v089293 c₀ F - F = ∑ i ∈ range (F.totalDegree + 1),
      (MvPolynomial.X c₀ ^ (F.totalDegree - i) - 1) * homogeneousComponent i F := by
    simp only [v089293, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
  have : v089293 c₀ F - F ∈ P := by
    rw [hdiff]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X c₀ : MvPolynomial κ ℂ) 1 (F.totalDegree - i)
    rw [one_pow] at hq
    rw [hq]
    exact Ideal.mul_mem_right _ _ h1
  simpa using P.add_mem this hF

end w738162

section w289150

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem w824780 {f : A → ℂ} : f ∈ w357546 θ ↔ ∃ (k : ℕ) (P : MvPolynomial κ ℂ),
    P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ (Set.univ : Set ℂ)) ∧ f = fun τ => eval (θ τ) P :=
  Iff.rfl

private theorem w865513 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) :
    (fun τ => eval (θ τ) Q) ∈ w357546 θ :=
  w824780.mpr ⟨k, Q, hQ, fun _ => Set.mem_univ _, rfl⟩

private theorem w662865 {X : Set A} {P : Ideal (MvPolynomial κ ℂ)} {τ : A} :
    τ ∈ v246913 X θ P ↔ τ ∈ X ∧ ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0 :=
  Iff.rfl

private theorem w632317 (X : Set A) {f : A → ℂ} (hf : f ∈ w357546 θ) :
    v556251 X (w357546 θ) {τ ∈ X | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.mpr hf, by ext τ; simp⟩

private theorem w708074 {X W : Set A} {𝓕 : Set (A → ℂ)} (hW : v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem w374495 {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) :
    θ τ = θ τ c₀ • v343061 θ c₀ τ := by
  funext c
  simp only [v343061, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem w248460 {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) : v343061 θ c₀ τ c₀ = 1 :=
  div_self h

private theorem w646130 {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ} :
    F ∈ w255389 θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (v343061 θ c₀ τ) F = 0 := by
  simp only [w255389, mem_vanishingIdeal_iff, Set.mem_image, Set.mem_ofPred_eq, aeval_eq_eval]
  constructor
  · intro h τ hτ h0
    exact h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
  · rintro h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
    exact h τ hτ h0

private theorem w894960 {c₀ : κ} {W : Set A} {Q : MvPolynomial κ ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) : Q ∈ w255389 θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) Q = 0 := by
  rw [w646130]
  refine forall₂_congr fun τ _ => imp_congr_right fun h0 => ?_
  rw [w374495 h0, w310208 hQ, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h0)]

private theorem w658182 {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ}
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) (v089293 c₀ F) = 0) : F ∈ w255389 θ c₀ W := by
  rw [w646130]
  intro τ hτ h0
  have := h τ hτ h0
  rw [w374495 h0, v851750 _ _ _ (w248460 h0)] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)

private theorem w700754 (c₀ : κ) (W : Set A) :
    (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ w255389 θ c₀ W := by
  rw [w646130]
  intro τ _ h0
  simp [w248460 h0]

private theorem w279315 {X W : Set A} {c₀ : κ} (hW : w989219 X (w357546 θ) W)
    (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) {f : A → ℂ} (hf : f ∈ w357546 θ)
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → f τ = 0) : ∀ τ ∈ W, f τ = 0 := by
  have hX := w708074 hW.1
  have hc0 : (fun τ => θ τ c₀) ∈ w357546 θ := by
    simpa using w865513 (θ := θ) (isHomogeneous_X ℂ c₀)
  have hcov : W ⊆ {τ ∈ X | θ τ c₀ = 0} ∪ {τ ∈ X | f τ = 0} := by
    intro τ hτ
    by_cases h0 : θ τ c₀ = 0
    · exact Or.inl ⟨hX hτ, h0⟩
    · exact Or.inr ⟨hX hτ, h τ hτ h0⟩
  rcases hW.2.2 _ _ (w632317 X hc0) (w632317 X hf) hcov with h1 | h1
  · obtain ⟨τ, hτ, h0⟩ := hc
    exact absurd (h1 hτ).2 h0
  · exact fun τ hτ => (h1 hτ).2

end w289150

section Closure

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem w648790 (X Y : Set A) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hirr : ∀ f ∈ w357546 θ, ∀ f' ∈ w357546 θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) :
    w989219 X (w357546 θ) {τ ∈ X | ∀ f ∈ w357546 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} := by
  refine ⟨⟨{f | f ∈ w357546 θ ∧ ∀ y ∈ Y, f y = 0}, fun f hf => hf.1, ?_⟩, ?_, ?_⟩
  · ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf => h f hf.1 hf.2⟩
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf w834811 => h f ⟨hf, w834811⟩⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYX hy, fun f _ h => h y hy⟩
  · rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩ hsub
    by_contra w713276
    simp only [not_or, Set.not_subset] at w713276
    obtain ⟨⟨τ₁, hτ₁, hn₁⟩, ⟨τ₂, hτ₂, hn₂⟩⟩ := w713276
    simp only [Set.mem_ofPred_eq, not_and, not_forall] at hn₁ hn₂
    obtain ⟨f, w860469, hf⟩ := hn₁ hτ₁.1
    obtain ⟨f', w820976, hf'⟩ := hn₂ hτ₂.1
    have w834811 : ¬ ∀ y ∈ Y, f y = 0 := fun h => hf (hτ₁.2 f (hT₁ w860469) h)
    have w629308 : ¬ ∀ y ∈ Y, f' y = 0 := fun h => hf' (hτ₂.2 f' (hT₂ w820976) h)
    refine (hirr f (hT₁ w860469) f' (hT₂ w820976) fun y hy => ?_).elim w834811 w629308
    have hy' : y ∈ {τ ∈ X | ∀ f ∈ w357546 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} :=
      ⟨hYX hy, fun g _ hg => hg y hy⟩
    rcases hsub hy' with h | h
    · rw [h.2 f w860469, zero_mul]
    · rw [h.2 f' w820976, mul_zero]

private theorem w982007 {X W : Set A} (hW : v556251 X (w357546 θ) W) :
    {τ ∈ X | ∀ f ∈ w357546 θ, (∀ y ∈ W, f y = 0) → f τ = 0} = W := by
  obtain ⟨T, hT, rfl⟩ := hW
  ext τ
  constructor
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f hf => h f (hT hf) fun y hy => hy.2 f hf⟩
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f _ hf => hf τ ⟨hτ, h⟩⟩

end Closure

section Model

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem w961696 {X : Set A} {𝒯 : Finset (Finset κ)} (hM : v827334 X θ 𝒯) (c₀ : κ)
    {W : Set A} (hW : w989219 X (w357546 θ) W) (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    (w255389 θ c₀ W).IsPrime ∧ v246913 X θ (w255389 θ c₀ W) = W ∧
      ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ w255389 θ c₀ W := by
  have hX := w708074 hW.1
  have w307406 : ∀ (Q : MvPolynomial κ ℂ) (k : ℕ), Q.IsHomogeneous k → Q ∈ w255389 θ c₀ W →
      ∀ τ ∈ W, eval (θ τ) Q = 0 := fun Q k hQ hQa =>
    w279315 hW hc (w865513 hQ) ((w894960 hQ).mp hQa)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, w646130]
    obtain ⟨τ, hτ, h0⟩ := hc
    intro h
    simpa using h τ hτ h0
  · intro F G hFG
    have w369937 : (fun τ => θ τ c₀ * eval (θ τ) (v089293 c₀ F)) ∈ w357546 θ := by
      simpa using w865513 (θ := θ) ((isHomogeneous_X ℂ c₀).mul (w732702 c₀ F))
    have hcov : W ⊆ {τ ∈ X | θ τ c₀ * eval (θ τ) (v089293 c₀ F) = 0} ∪
        {τ ∈ X | eval (θ τ) (v089293 c₀ G) = 0} := by
      intro τ hτ
      by_cases h0 : θ τ c₀ = 0
      · exact Or.inl ⟨hX hτ, by rw [h0, zero_mul]⟩
      · have h := (w646130.mp hFG) τ hτ h0
        rw [map_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · refine Or.inl ⟨hX hτ, ?_⟩
          rw [w374495 h0, v851750 _ _ _ (w248460 h0), h, mul_zero, mul_zero]
        · refine Or.inr ⟨hX hτ, ?_⟩
          rw [w374495 h0, v851750 _ _ _ (w248460 h0), h, mul_zero]
    rcases hW.2.2 _ _ (w632317 X w369937) (w632317 X (w865513 (w732702 c₀ G)))
      hcov with h1 | h1
    · exact Or.inl (w658182 fun τ hτ h0 => (mul_eq_zero.mp (h1 hτ).2).resolve_left h0)
    · exact Or.inr (w658182 fun τ hτ _ => (h1 hτ).2)
  · obtain ⟨T, hT, w970608⟩ := hW.1
    ext τ
    rw [w662865]
    constructor
    · rintro ⟨w886642, hτ⟩
      rw [w970608]
      refine ⟨w886642, fun f hf => ?_⟩
      obtain ⟨k, Q, hQ, -, rfl⟩ := w824780.mp (hT hf)
      refine hτ Q ((w894960 hQ).mpr fun τ' hτ' _ => ?_) k hQ
      rw [w970608] at hτ'
      exact hτ'.2 _ hf
    · intro hτ
      exact ⟨hX hτ, fun Q hQa k hQ => w307406 Q k hQ hQa τ hτ⟩
  · obtain ⟨τ, hτ, h0⟩ := hc
    obtain ⟨T, hT, hχ⟩ := hM.w344779 τ (hX hτ)
    refine ⟨T, hT, fun h => hχ ?_⟩
    have := (w646130.mp h) τ hτ h0
    simp only [map_prod, eval_X, v343061, Finset.prod_div_distrib, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (by simp [h0])

private theorem w711721 [Fintype κ] {X : Set A} {𝒯 : Finset (Finset κ)} (hM : v827334 X θ 𝒯) (c₀ : κ)
    (P : Ideal (MvPolynomial κ ℂ)) (hP : w255389 θ c₀ X ≤ P) :
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ v246913 X θ P, θ τ c₀ ≠ 0 ∧ v343061 θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      w989219 X (w357546 θ) (v246913 X θ P) ∧ w255389 θ c₀ (v246913 X θ P) = P) := by
  have h1 : MvPolynomial.X c₀ - 1 ∈ P := hP (w700754 c₀ X)
  have w102701 : ∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ v246913 X θ P, θ τ c₀ ≠ 0 ∧ v343061 θ c₀ τ = x := by
    intro x hx hT
    have w579418 : ∀ F ∈ P, eval x F = 0 := fun F hF => by
      simpa [aeval_eq_eval] using hx F hF
    have hxc : x c₀ = 1 := by
      have := w579418 _ h1
      simp only [map_sub, eval_X, map_one] at this
      exact sub_eq_zero.mp this
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxc
    obtain ⟨τ, hτ, s, hs, hxs⟩ := hM.image x hx0 hT fun k Q hQ w216735 =>
      w579418 Q (hP ((w894960 hQ).mpr fun τ hτ _ => w216735 τ hτ))
    have w890153 : s * θ τ c₀ = 1 := by
      rw [hxs] at hxc
      simpa using hxc
    have h0 : θ τ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one w890153
    refine ⟨τ, w662865.mpr ⟨hτ, fun Q hQ k hk => ?_⟩, h0, ?_⟩
    · have := w579418 Q hQ
      rw [hxs, w310208 hk] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs)
    · funext c
      simp only [v343061, hxs, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff h0]
      linear_combination (-θ τ c) * w890153
  refine ⟨w102701, fun w895930 ⟨T, hT, hχ⟩ => ?_⟩
  have w147078 : ∀ τ ∈ v246913 X θ P, θ τ c₀ ≠ 0 → ∀ F ∈ P, eval (v343061 θ c₀ τ) F = 0 := by
    intro τ hτ h0 F hF
    have := (w662865.mp hτ).2 _ (w799571 h1 hF) _ (w732702 c₀ F)
    rw [w374495 h0, v851750 _ _ _ (w248460 h0)] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)
  have w062432 : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
    have := w895930
    exact IsPrime.vanishingIdeal_zeroLocus P
  have w718637 : w255389 θ c₀ (v246913 X θ P) = P := by
    refine le_antisymm (fun F hF => ?_) fun F hF => w646130.mpr fun τ hτ h0 => w147078 τ hτ h0 F hF
    have hmem : F * ∏ i ∈ T, MvPolynomial.X i ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [aeval_eq_eval, map_mul]
      by_cases hx0 : ∏ i ∈ T, x i = 0
      · simp [map_prod, hx0]
      · obtain ⟨τ, hτ, h0, rfl⟩ := w102701 x hx ⟨T, hT, hx0⟩
        rw [w646130.mp hF τ hτ h0, zero_mul]
    rw [w062432] at hmem
    exact (w895930.mem_or_mem hmem).resolve_right hχ
  refine ⟨?_, w718637⟩
  have hclosed : v556251 X (w357546 θ) (v246913 X θ P) := by
    refine ⟨{f | ∃ Q ∈ P, ∃ k, Q.IsHomogeneous k ∧ f = fun τ => eval (θ τ) Q}, ?_, ?_⟩
    · rintro f ⟨Q, -, k, hk, rfl⟩
      exact w865513 hk
    · ext τ
      rw [w662865]
      constructor
      · rintro ⟨hτ, h⟩
        refine ⟨hτ, ?_⟩
        rintro f ⟨Q, hQ, k, hk, rfl⟩
        exact h Q hQ k hk
      · rintro ⟨hτ, h⟩
        exact ⟨hτ, fun Q hQ k hk => h _ ⟨Q, hQ, k, hk, rfl⟩⟩
  have w713276 : (v246913 X θ P).Nonempty := by
    have : ∏ i ∈ T, MvPolynomial.X i ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by rwa [w062432]
    simp only [mem_vanishingIdeal_iff, not_forall] at this
    obtain ⟨x, hx, w969964⟩ := this
    rw [aeval_eq_eval] at w969964
    simp only [map_prod, eval_X] at w969964
    obtain ⟨τ, hτ, -⟩ := w102701 x hx ⟨T, hT, w969964⟩
    exact ⟨τ, hτ⟩
  rw [← w982007 hclosed]
  refine w648790 X _ (w708074 hclosed) w713276 ?_
  intro f hf f' hf' hff'
  obtain ⟨k, F, hF, -, rfl⟩ := w824780.mp hf
  obtain ⟨k', G, hG, -, rfl⟩ := w824780.mp hf'
  have hFG : F * G ∈ P := by
    rw [← w718637, w894960 (hF.mul hG)]
    intro τ hτ _
    simpa using hff' τ hτ
  rcases w895930.mem_or_mem hFG with h | h
  · exact Or.inl fun τ hτ => (w662865.mp hτ).2 F h k hF
  · exact Or.inr fun τ hτ => (w662865.mp hτ).2 G h k' hG

end Model

end w810138.F

theorem w810138.F.w282834 : w810138.F.v952115 := by
  intro A κ _ X θ 𝒯 hM
  exact ⟨fun Y hYX hY hirr => w810138.F.w648790 X Y hYX hY hirr, fun c₀ =>
    ⟨fun W hW hc => w810138.F.w961696 hM c₀ hW hc, fun P hP => w810138.F.w711721 hM c₀ P hP⟩⟩
