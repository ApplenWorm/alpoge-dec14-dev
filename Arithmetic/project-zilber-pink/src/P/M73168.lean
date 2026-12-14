import Mathlib
import P.M07519
import P.M12003

set_option autoImplicit false

namespace w810138.F

open MvPolynomial w810138.w884170

private theorem w694584 {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') :
    w704162 θ K ⊆ w704162 θ K' := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

private theorem w467120 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : 𝓕 ⊆ 𝓕') {W : Set A}
    (hW : v556251 X 𝓕 W) : v556251 X 𝓕' W := by
  obtain ⟨T, hT, rfl⟩ := hW
  exact ⟨T, hT.trans h, rfl⟩

private theorem w708074 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (h : v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem w267624 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (E : Subfield ℂ) {V : Set A}
    (hV : v556251 X (w704162 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) (t : Fin w → ℂ)
    (ht : ∀ i, t i ∈ E) : v556251 X (w704162 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨T ∪ Set.range (fun i τ => eval (θ τ) (MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀)), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hT hf
    · refine ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
        fun m => ?_, rfl⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    constructor
    · rintro ⟨⟨hX, hf⟩, hj⟩
      refine ⟨hX, ?_⟩
      rintro f (w860469 | ⟨i, rfl⟩)
      · exact hf f w860469
      · simp [hj i]
    · rintro ⟨hX, hf⟩
      refine ⟨⟨hX, fun f w860469 => hf f (Or.inl w860469)⟩, fun i => ?_⟩
      have h := hf _ (Or.inr ⟨i, rfl⟩)
      simpa [sub_eq_zero] using h

end w810138.F

open w810138.F w810138.w884170 in
theorem w810138.F.w371195 : w810138.F.w781405 → w810138.F.w410957 → w810138.F.w966260 → w810138.F.v575289 → w810138.F.v952115 → w810138.F.w738794 → w810138.F.w513889 → w810138.F.w260135 → w810138.F.w645496 → w810138.F.w239012 → w810138.F.w210908 → w810138.F.w881752 → w810138.F.w099475 := by
  intro w154667 w004307 hN1 _ _ w205450 w053404 hP2 w169846 w368823 w460004 w276036 A κ _ X θ 𝒯 w060384 sp w632472 ζ hM hSp w660189 w480175 V hV
  classical
  have hN := hN1 A X (w357546 θ) (w205450 A κ X θ 𝒯 hM).1
  have w199928 : w174506 θ w340002 X := (hSp.sub X hSp.top).2
  obtain ⟨s, w127074⟩ := ((w053404 A κ X θ).1 V hV.1).1
  set E₀ : Subfield ℂ := Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ) with w636585
  have : Countable E₀ := w628283 _
  set K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield with w423438
  have hKc : Countable K := w963267 E₀
  have w957668 : IsAlgClosed K := w642057 E₀
  have w787147 : ∀ k ∈ K, IsAlgebraic E₀ k := fun k hk => mem_algebraicClosure_iff.1 hk
  have w099873 : (E₀ : Set ℂ) ⊆ K := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E₀))
  have w102786 : (Subfield.closure (s : Set ℂ) : Set ℂ) ⊆ E₀ :=
    Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have w375782 : ζ ∈ K := w099873 (Subfield.subset_closure (by simp))
  have w445839 : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ ζ = ζ := fun σ h => h ζ w375782
  have hVK : v556251 X (w704162 θ K) V := w467120 (w694584 θ (w102786.trans w099873)) w127074
  have w901626 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  have w422064 := fun p hp => (w169846 A κ X θ 𝒯 w060384 sp w632472 ζ hM hSp).2.1 K w957668 p hp
  have w652853 := (hP2 A κ X θ 𝒯 hM).2 w199928 K w957668
  have w553940 : ∀ p ∈ X, p ∈ v807956 X θ K p := fun p hp => ⟨hp, fun _ _ h => h⟩
  have w532732 : ∀ p ∈ V, v807956 X θ K p ⊆ V := by
    intro p hp τ hτ
    obtain ⟨T, hT, w778637⟩ := hVK
    rw [w778637] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have hloc : ∀ W, w061664 X (w357546 θ) w060384 V W → ∃ p ∈ W, v807956 X θ K p = W := by
    intro W hW
    obtain ⟨p, hpW, w791558⟩ := (hP2 A κ X θ 𝒯 hM).1 W K hW.1 w901626
    have hpX : p ∈ X := w708074 hW.1.1 hpW
    refine ⟨p, hpW, ?_⟩
    by_contra w713276
    have hlt : W ⊂ v807956 X θ K p := lt_of_le_of_ne w791558 (Ne.symm w713276)
    have h1 := hW.2.2 _ (w652853 p hpX).1 hlt (w532732 p (hW.2.1 hpW))
    have h2 := (w422064 p hpX).2 W hpW w791558
    have h3 := (w422064 p hpX).2 _ (w553940 p hpX) subset_rfl
    have h4 := (hN.2.2.2.2 W hW.1).2 _ (w652853 p hpX).1 hlt
    rw [h2, h3] at h1
    omega
  choose tt w654578 using (w154667 K hKc).2
  let w056248 : ℕ → Subfield ℂ := fun w =>
    Subfield.closure ((insert ζ s ∪ Finset.univ.image (tt w) : Finset ℂ) : Set ℂ)
  have w845007 : ∀ w, E₀ ≤ w056248 w := fun w =>
    Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have w493102 : ∀ w i, tt w i ∈ w056248 w := fun w i => Subfield.subset_closure (by simp)
  let w657451 : (w : ℕ) → κ → (Fin w → κ) → Set A := fun w c₀ j =>
    {τ ∈ V | ∀ i, θ τ (j i) = tt w i * θ τ c₀}
  let Fs : (w : ℕ) → κ → (Fin w → κ) → Set (Set A) := fun w c₀ j =>
    {S | ∃ p ∈ w657451 w c₀ j, (∀ c₀ c, IsAlgebraic (w056248 w) (v343061 θ c₀ p c)) ∧
      ¬ v383889 X θ sp (w657451 w c₀ j) p ∧ S = sp p}
  let 𝒬 : Set (Set A) := ⋃ w ∈ Set.Iic (dim X (w357546 θ) X), ⋃ c₀ : κ, ⋃ j : Fin w → κ,
    ⋃ S ∈ Fs w c₀ j, {Y | Maximal (fun Y => w989219 X (w357546 θ) Y ∧ Y ⊆ V ∩ S) Y}
  have hfin : 𝒬.Finite := by
    refine (Set.finite_Iic _).biUnion fun w _ => ?_
    refine Set.finite_iUnion fun c₀ => Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion ?_ fun S hS => ?_
    · exact w460004 A κ X θ 𝒯 w060384 sp w632472 ζ hM hSp w480175 (w056248 w) (w628283 _)
        (Subfield.subset_closure (by simp)) (w368823 A κ X θ 𝒯 w060384 sp w632472 ζ hM hSp w660189 _) (w657451 w c₀ j)
        (w267624 X θ (w056248 w) (w467120 (w694584 θ (w102786.trans (w845007 w))) w127074) c₀ j
          (tt w) (w493102 w))
    · obtain ⟨p, hp, -, -, rfl⟩ := hS
      have hpX : p ∈ X := w708074 hV.1 hp.1
      exact (hN.2.1 _ (hN.1 _ _ hV.1 (hSp.sub _ (hSp.least p hpX).1.1).1.1)).1
  refine hfin.subset fun W hW => ?_
  obtain ⟨p, hpW, w897165⟩ := hloc W hW
  have hpX : p ∈ X := w708074 hW.1.1 hpW
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hpX (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  obtain ⟨j, hj⟩ := ((w652853 p hpX).2 c₀ hc₀).2 (dim X (w357546 θ) W) |>.1 (by rw [w897165])
  obtain ⟨σ, w807033, w795788⟩ := (w004307 K hKc).1 _ (v343061 θ c₀ p ∘ j) (tt _) hj (w654578 _)
  obtain ⟨p', hconj, -⟩ := hSp.w670872 σ (w445839 σ w807033) p hpX
  have w469561 : p' ∈ X := hconj.2.1
  obtain ⟨a, ha, w484628⟩ := hconj.2.2
  have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun w484628 c
  have w673175 : θ p' c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc₀)
  have w775088 : ∀ c, v343061 θ c₀ p' c = σ (v343061 θ c₀ p c) := fun c => by
    simp only [v343061, hθ, map_div₀]
    exact mul_div_mul_left _ _ ha
  have hti : ∀ i, v343061 θ c₀ p' (j i) = tt (dim X (w357546 θ) W) i := fun i => by
    rw [w775088]; exact w795788 i
  have w025089 : v807956 X θ K p' = W := by
    rw [((w169846 A κ X θ 𝒯 w060384 sp w632472 ζ hM hSp).2.2 σ (w445839 σ w807033)).2 p p' hconj |>.2 K w807033 |>.1, w897165]
  have w002257 : p' ∈ W := w025089 ▸ w553940 p' w469561
  have w723954 : ∀ W' : Set A, v807956 X θ K p' = W' → w061664 X (w357546 θ) w060384 V W' →
      ∀ j' : Fin (dim X (w357546 θ) W') → κ, AlgebraicIndependent K (v343061 θ c₀ p' ∘ j') →
      ¬ v383889 X θ sp {τ ∈ V | ∀ i, θ τ (j' i) = v343061 θ c₀ p' (j' i) * θ τ c₀} p' := by
    rintro W' rfl w808703 j' hj'
    exact w276036 A κ X θ 𝒯 w060384 sp w632472 ζ hM hSp K hKc w957668 V hVK p' w469561 w808703 c₀ j' w673175 hj'
  have hind : AlgebraicIndependent K (v343061 θ c₀ p' ∘ j) := by
    have : v343061 θ c₀ p' ∘ j = tt _ := funext hti
    rw [this]; exact w654578 _
  have hnj := w723954 W w025089 hW j hind
  simp only [hti] at hnj
  have w359664 : ∀ c, v343061 θ c₀ p' c ∈ algebraicClosure (w056248 (dim X (w357546 θ) W)) ℂ := by
    intro c
    refine w324134 (tt _)
      (fun k hk => w531857 (w845007 _) (w787147 k hk)) (w493102 _) (w654578 _) _ fun hi => ?_
    have hle := ((w652853 p' w469561).2 c₀ w673175).2 (dim X (w357546 θ) W + 1) |>.2
      ⟨Fin.cons c j, by rw [Fin.comp_cons, show v343061 θ c₀ p' ∘ j = tt _ from funext hti]; exact hi⟩
    rw [w025089] at hle
    omega
  have halg : ∀ c₁ c, IsAlgebraic (w056248 (dim X (w357546 θ) W)) (v343061 θ c₁ p' c) := by
    intro c₁ c
    have : v343061 θ c₁ p' c = v343061 θ c₀ p' c / v343061 θ c₀ p' c₁ :=
      (div_div_div_cancel_right₀ w673175 _ _).symm
    rw [this]
    exact mem_algebraicClosure_iff.1 (div_mem (w359664 c) (w359664 c₁))
  have w320701 : p' ∈ w657451 (dim X (w357546 θ) W) c₀ j := by
    refine ⟨hW.2.1 w002257, fun i => ?_⟩
    rw [← hti i]
    exact (div_mul_cancel₀ _ w673175).symm
  have w609939 : sp p' ∈ Fs (dim X (w357546 θ) W) c₀ j := ⟨p', w320701, halg, hnj, rfl⟩
  have w328628 : W ⊆ sp p' := by rw [← w025089]; exact (w422064 p' w469561).1
  have w307748 := (w422064 p' w469561).2 W w002257 (by rw [w025089])
  have hmax : Maximal (fun Y => w989219 X (w357546 θ) Y ∧ Y ⊆ V ∩ sp p') W := by
    refine ⟨⟨hW.1, Set.subset_inter hW.2.1 w328628⟩, fun Y hY hWY => ?_⟩
    by_contra hYW
    have hlt : W ⊂ Y := lt_of_le_of_ne hWY (fun h => hYW (h ▸ le_rfl))
    have h1 := hW.2.2 Y hY.1 hlt (hY.2.trans Set.inter_subset_left)
    have h2 : sInf {n | ∃ S, w060384 S ∧ Y ⊆ S ∧ dim X (w357546 θ) S = n} ≤ dim X (w357546 θ) (sp p') :=
      Nat.sInf_le ⟨sp p', (hSp.least p' w469561).1.1, hY.2.trans Set.inter_subset_right, rfl⟩
    have h4 := (hN.2.2.2.2 W hW.1).2 Y hY.1 hlt
    rw [w307748] at h1
    unfold w316019 at h1
    omega
  have w672085 : dim X (w357546 θ) W ≤ dim X (w357546 θ) X := hN.2.2.2.1 W X (w708074 hW.1.1)
  exact Set.mem_biUnion (x := dim X (w357546 θ) W) w672085
    (Set.mem_iUnion.2 ⟨c₀, Set.mem_iUnion.2 ⟨j, Set.mem_biUnion w609939 hmax⟩⟩)
