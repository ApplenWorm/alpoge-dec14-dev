module
public import P.M77135

@[expose] public section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial
open w439130.w966260.Core (v827334)

theorem w739345 {K : Type} [Field K] [DecidableEq K] (E : Finset K) (hE : ∀ y ∈ E, y ≠ 0) :
    ∃ F : Finset K, E ⊆ F ∧ (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
  refine ⟨E ∪ E.image (·⁻¹), Finset.subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hE y h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact inv_ne_zero (hE z hz)
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ hz

theorem w015394 {K : Type} [Field K] {L L' a b n m : K} (hL : L ≠ 0) (hL' : L' ≠ 0) (hn : n ≠ 0)
    (hm : m ≠ 0) (h : L' * a * n = -(L * b * m)) : L⁻¹ * a * m⁻¹ = -(L'⁻¹ * b * n⁻¹) := by
  have w831488 : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have w507358 : L' * L'⁻¹ = 1 := mul_inv_cancel₀ hL'
  have hn1 : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  linear_combination (L⁻¹ * L'⁻¹ * n⁻¹ * m⁻¹) * h - (L⁻¹ * a * m⁻¹) * w507358 - (L⁻¹ * a * m⁻¹ * L' * L'⁻¹) * hn1 -
    (L'⁻¹ * b * n⁻¹) * w831488 - (L'⁻¹ * b * n⁻¹ * L * L⁻¹) * hm1

theorem w276559 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem w210538 : w029952 := by
  intro finite generator free cover identities exchange tree X hs γ c hκ B _ ξ hξ
  classical
  obtain ⟨B', _, η, root, par, rk, pos, w432456, hT, hη, hrk, w424931, w546134⟩ := tree X hs B ξ hξ
  obtain ⟨ϑ, W, w939007, hW, hW', w159613, hgen⟩ := generator X.K γ (Fin X.s) c X.T (finite X γ c hκ)
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), n ≠ 0 ∧ m ≠ 0 ∧ (β ≠ root →
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      w693344 X.D (η (par β)) * η (par β) (pos β) * n = -(w693344 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨P, h0, h1, h2, h3⟩ :=
        exchange X γ c hκ (η β) (η (par β)) (pos β) (hη β).1 (hη (par β)).1 (w424931 β h).2
      exact ⟨P, _, _, h1, h2, fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du w069959 w496664 w561340 hP using hex
  obtain ⟨a₀, w519931, ha₀, ha₀', hsub⟩ : ∃ a₀ w519931 : X.K, a₀ ≠ 0 ∧ w519931 ≠ 0 ∧ a₀ - w519931 = ϑ := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self]⟩
    · exact ⟨2 * ϑ, ϑ, mul_ne_zero two_ne_zero h, h, by ring⟩
  obtain ⟨F₀, hEF, w986815, w114290⟩ := w739345
    ((Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪ Finset.univ.image (fun β => w693344 X.D (η β)) ∪
      Finset.univ.image du ∪ Finset.univ.image w069959 ∪ {w930919 c X.T ϑ (Polynomial.derivative W), a₀, w519931}) (by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · rcases Finset.mem_union.1 hy with hy | hy
          · rcases Finset.mem_union.1 hy with hy | hy
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη p.1).2.1 p.2
            · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη β).1
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
            exact w496664 β
        · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
          exact w561340 β
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hW'
        · exact ha₀
        · exact ha₀')
  have w533116 : ∀ β i, η β i ∈ F₀ := fun β i => hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have w807409 : ∀ β, (w693344 X.D (η β))⁻¹ ∈ F₀ := fun β => w114290 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have w222514 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => w114290 _ (hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
  have w381798 : ∀ β, (w069959 β)⁻¹ ∈ F₀ := fun β => w114290 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))
  have w044787 : (w930919 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    w114290 _ (hEF (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have w714634 : a₀ ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have w251055 : w519931 ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  choose q num hq hnum using hgen
  have w730356 : ∀ p r, w930919 c X.T ϑ (p * Polynomial.C r) = w930919 c X.T ϑ p * w021680 c X.T r := fun p r => by
    simp only [w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  obtain ⟨dl, w487927, w065205⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, w021680 c X.T dl ≠ 0 ∧
      ∀ f : {y // y ∈ F₀}, ∃ p, w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    refine ⟨∏ g : {y // y ∈ F₀}, q g.1, ?_, fun f => ⟨num f.1 * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g.1), ?_⟩⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun g _ => hq g.1
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), w730356, ← hnum, map_prod]
      ring
  have hcases : ∀ y ∈ F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹},
      y ∈ F₀ ∨ y = w021680 c X.T dl ∨ y = (w021680 c X.T dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, w584841, w250628, w103686, hF0, w515877⟩ : ∃ F : Finset X.K, (∀ y ∈ F₀, y ∈ F) ∧
      (w021680 c X.T dl)⁻¹ ∈ F ∧ (∀ y ∈ F, y ∈ F₀ ∨ y = w021680 c X.T dl ∨ y = (w021680 c X.T dl)⁻¹) ∧
      (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
    refine ⟨F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹}, fun y hy => Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_⟩
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact w986815 y h
      · exact w487927
      · exact inv_ne_zero w487927
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact Finset.mem_union_left _ (w114290 y h)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have w298783 : ∀ f : {y // y ∈ F}, ∃ p, w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    intro f
    rcases w103686 f.1 f.2 with h | h | h
    · obtain ⟨p, hp⟩ := w065205 ⟨f.1, h⟩
      exact ⟨p, hp⟩
    · refine ⟨Polynomial.C (dl * dl), ?_⟩
      rw [h]
      show _ = Polynomial.eval₂ (w021680 c X.T) ϑ (Polynomial.C (dl * dl))
      rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ?_⟩
      rw [h, mul_inv_cancel₀ w487927]
      simp only [w930919, Polynomial.eval₂_one]
  choose el w298783 using w298783
  let 𝓜 : v827334 γ X.s {y // y ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, w515877 f.1 f.2⟩
      fr := fun β i => ⟨η β i, w584841 _ (w533116 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, w584841 _ (w222514 β)⟩
      u' := fun β => ⟨(w069959 β)⁻¹, w584841 _ (w381798 β)⟩
      w353116 := fun β => ⟨(w693344 X.D (η β))⁻¹, w584841 _ (w807409 β)⟩
      monic := ⟨w939007, fun _ => Polynomial.monic_X⟩
      w768924 := fun β => (hη β).2.2
      w947049 := hrk
      step := fun β h => ⟨(w424931 β h).1, fun i hi => Subtype.ext ((w424931 β h).2 i hi)⟩ }
  let e : {y // y ∈ F} := ⟨_, w584841 _ w044787⟩
  have w759487 : v359278 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun w432456 i, ?_, ?_⟩
    · show (w693344 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [w432456]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, w015394 (hη β).1 (hη (par β)).1 (w496664 β) (w561340 β) h3⟩
      · show (du β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (w496664 β)
      · show (w069959 β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (w561340 β)
  have w275217 : ∀ g, c g ∈ X.κ := fun g => by
    rw [hκ]
    exact IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {y // y ∈ F} → S),
      w094771 (v064536 c) c' → IsUnit (w021680 c' T' 𝓜.dl) → w930919 c' T' Θ 𝓜.W = 0 →
      (∀ f, w021680 c' T' 𝓜.dl * v' f = w930919 c' T' Θ (𝓜.el f)) →
      w094771 (v064536 (w159130 c X.T ϑ Subtype.val)) (w159130 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {y // y ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' w939007 w159613 hW w298783 (free X.K X.κ γ (Fin X.s) c X.T w275217 X.basis.1 S c' T' hc') hunit hΘ hv'
  let w537118 : {y // y ∈ F} := ⟨a₀, w584841 _ w714634⟩
  let sa' : {y // y ∈ F} := ⟨w519931, w584841 _ w251055⟩
  let w582664 : {y // y ∈ F} := ⟨(w021680 c X.T dl)⁻¹, w250628⟩
  refine ⟨{y // y ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, ?_, ?_, w487927, hW, w298783, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') w759487
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨w537118, sa', w582664, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have w577065 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := w577065 (MvPolynomial.X (Sum.inr (some w537118)) - MvPolynomial.X (Sum.inr (some sa')) - MvPolynomial.X (Sum.inr none)) (by
      simp only [v064536, RingHom.mem_ker, map_sub, aeval_X, w159130, Sum.elim_inr, Option.elim_some,
        Option.elim_none]
      exact sub_eq_zero.2 hsub)
    have h2 := w577065 (MvPolynomial.X (Sum.inr (some w582664)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {y // y ∈ F}) 𝓜.dl - 1) (by
      simp only [v064536, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← w276559]
      exact sub_eq_zero.2 (inv_mul_cancel₀ w487927))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← w276559] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' w577065 w759487).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := w546134 β
    exact ⟨β', π, h⟩

end w439130.V.w972680

