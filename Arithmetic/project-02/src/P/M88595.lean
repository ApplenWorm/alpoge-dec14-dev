import P.M97773

noncomputable section

open scoped Classical

namespace w439130.w902588.v581810

open Finset w142827

theorem w689527 : w196453 := by
  intro w204204 w482950 hSp k A B ι _ _ _ Y n w982008 Γ π D e r q T α N τ hG hT hα hτ
  obtain ⟨s, hs1, w344415, w874173, w122819⟩ := hSp k A B ι Y n w982008 Γ π D e r q hG
  obtain ⟨m, hm1, w304552⟩ := hτ
  beta_reduce at hm1 w304552
  obtain ⟨w109557, w314287, w055743⟩ := hT.w173384
  have hoff : ∀ β ∈ w982008, β ∉ D.image π := fun β hβ h => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact hG.off x hx hβ
  have w062960 : ∀ x ∈ D, ∀ i < 1 - (N : ℤ), α (π x) i = 0 := fun x hx i hi =>
    hα _ _ (by simp only [mem_image_of_mem π hx, ↓reduceIte]; exact hi)
  have hnd : ∀ β ∈ w982008, ∀ i < 1, α β i = 0 := fun β hβ i hi =>
    hα _ _ (by simp only [hoff β hβ, hβ, ↓reduceIte]; exact hi)
  have w782733 : ∀ β, β ∉ D.image π → β ∉ w982008 → ∀ i < 0, α β i = 0 := fun β hb hβ i hi =>
    hα _ _ (by simp only [hb, hβ, ↓reduceIte]; exact hi)
  have w015246 : ∀ x ∈ D, ∀ f, Y.G (π x) 0 f → Y.G (π x) (-N) (T f) := fun x hx f hf =>
    w424345 w482950 hT hf (w062960 x hx) (by omega)
  have w925635 : ∀ β ∈ w982008, ∀ f, Y.G β (-n) f → Y.G β (1 - n) (T f) := fun β hβ f hf =>
    v323729 w482950 hT hf (hnd β hβ) (by ring) (by omega)
  have w736210 : ∀ β ∉ D.image π, ∀ f, Y.G β 0 f → Y.G β 0 (T f) := fun β hb f hf => by
    by_cases hβ : β ∈ w982008
    · exact w424345 w482950 hT hf (hnd β hβ) (by omega)
    · exact v323729 w482950 hT hf (w782733 β hb hβ) (by ring) (by omega)
  set S : Finset (B × ℕ) := D.image π ×ˢ range N ∪ w982008 ×ˢ range (n - 1).toNat
  have hdisj : Disjoint (D.image π ×ˢ range N) (w982008 ×ˢ range (n - 1).toNat) :=
    disjoint_left.2 fun y h1 h2 => hoff y.1 (mem_product.1 h2).1 (mem_product.1 h1).1
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : B × ℕ → M), ∑ y ∈ S, g y =
      ∑ x ∈ D, ∑ j ∈ range N, g (π x, j) + ∑ β ∈ w982008, ∑ j ∈ range (n - 1).toNat, g (β, j) :=
    fun g => by
    rw [sum_union hdisj, sum_product, sum_image hG.inj, sum_product]
  have w588467 : ∀ g, (∀ y ∈ (Y.w455305 g).support, y ∈ S) →
      s (Y.w455305 g) = ∑ x ∈ D, ∑ j ∈ range N, Y.c (π x) (w571971 j) g • e x j := fun g hg => by
    have h1 : Y.w455305 g = ∑ y ∈ S, Finsupp.single y (Y.w455305 g y) := by
      conv_lhs => rw [← Finsupp.sum_single (Y.w455305 g)]
      exact Finsupp.sum_of_support_subset _ hg _ fun _ _ => Finsupp.single_zero _
    rw [h1, map_sum, hsum]
    have h2 : ∑ β ∈ w982008, ∑ j ∈ range (n - 1).toNat, s (Finsupp.single (β, j) (Y.w455305 g (β, j))) = 0 :=
      sum_eq_zero fun β hβ => sum_eq_zero fun j hj => by
        rw [← Finsupp.smul_single_one, map_smul, w122819 β hβ j (by have := mem_range.1 hj; omega), smul_zero]
    rw [h2, add_zero]
    refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, w874173 x hx j, Y.w612512]
  have w645357 : ∀ f, (∀ β ∉ w982008, Y.G β 0 f) → (∀ β ∈ w982008, Y.G β (-n) f) →
      ∀ y ∈ (Y.w455305 (T f)).support, y ∈ S := by
    rintro f h0 hn ⟨β, i⟩ hy
    rw [Finsupp.mem_support_iff, Y.w612512] at hy
    by_cases hb : β ∈ D.image π
    · refine mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 ?_⟩)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      by_contra hi
      exact hy (w015246 x hx f (h0 _ (hG.off x hx)) (w571971 i) (by unfold w571971; omega))
    · by_cases hβ : β ∈ w982008
      · refine mem_union_right _ (mem_product.2 ⟨hβ, mem_range.2 ?_⟩)
        by_contra hi
        exact hy (w925635 β hβ f (hn β hβ) (w571971 i) (by unfold w571971; omega))
      · exact absurd (w736210 β hb f (h0 β hβ) (w571971 i) (by unfold w571971; omega)) hy
  have hq : ∀ i, q i ∈ Γ ∧ ∀ β ∉ w982008, Y.G β 0 (q i) := fun i =>
    (hG.span (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have w400209 := (w204204 k A A).2.2.2.2.1 r q m ((LinearMap.id - s ∘ₗ Y.w455305) ∘ₗ T) hG.free (fun f => hs1 (T f))
    fun i => by
      change T (q i) - s (Y.w455305 (T (q i))) = _
      rw [w588467 _ (w645357 _ (hq i).2 (hG.up _ (hq i).1))]
      exact sub_eq_of_eq_add (hm1 i)
  have hdiag : ∀ β j, Y.w683382 T (Finsupp.single (β, j) 1) (β, j) = α β 1 * ((w571971 j + n : ℤ) : k) := by
    intro β j
    simp only [w911996.w683382, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply, w911996.w612512,
      ↓reduceIte]
    change Y.m T β (w571971 j) (w571971 j) = _
    rw [hT.entry, sub_self, zero_add, mul_one]
  have hF := (w204204 k A A).2.2.2.2.2 (B × ℕ) S (Y.w455305 ∘ₗ T ∘ₗ s - Y.w683382 T) fun v => by
    rintro ⟨β, i⟩ hy
    by_contra hyS
    apply Finsupp.mem_support_iff.1 hy
    have hloc : ∀ f', Y.G β 0 f' → Y.c β (w571971 i) (T f') = 0 := by
      intro f' hf'
      by_cases hb : β ∈ D.image π
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        have w999028 : N ≤ i := by
          by_contra h
          exact hyS (mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 (by omega)⟩))
        exact w015246 x hx f' hf' (w571971 i) (by unfold w571971; omega)
      · exact w736210 β hb f' hf' (w571971 i) (by unfold w571971; omega)
    have h1 := ((w482950 k A B Y).2.2 T w109557 w314287 w055743).2.2.2 (s v) β i hloc
    change Y.w455305 (T (s v)) (β, i) - Y.w683382 T v (β, i) = 0
    rw [h1, show Y.w683382 T (Y.w455305 (s v)) (β, i) - Y.w683382 T v (β, i) = -Y.w683382 T (v - Y.w455305 (s v)) (β, i) by
      rw [map_sub, Finsupp.sub_apply]; ring, neg_eq_zero, w911996.w683382, Finsupp.linearCombination_apply,
      Finsupp.sum_apply]
    refine sum_eq_zero fun ⟨β', j⟩ hx => ?_
    obtain ⟨hx1, hx2⟩ := w344415 v _ hx
    dsimp only
    rw [Finsupp.smul_apply, Finsupp.filter_apply]
    split_ifs with hbx
    · simp only at hbx hx1 hx2
      subst hbx
      have hi : n ≤ (i : ℤ) + 1 := by
        by_contra h
        exact hyS (mem_union_right _ (mem_product.2 ⟨hx1, mem_range.2 (by omega)⟩))
      rw [Y.w612512, smul_eq_mul]
      refine mul_eq_zero_of_right _ (w120930 w482950 hT (w433480 β (w571971 j)) fun l hl => ?_)
      rcases lt_or_ge (w571971 i - l + 1) 1 with h | h
      · rw [hnd β hx1 _ h, zero_mul]
      · have e1 : w571971 i - l + 1 = 1 := by unfold w571971 at *; omega
        have e2 : l + n * 1 = 0 := by unfold   w571971 at *; omega
        rw [e1, e2, Int.cast_zero, mul_zero]
    · rw [smul_zero]
  have w599514 : w555425 (Y.w455305 ∘ₗ T ∘ₗ s - Y.w683382 T) =
      ∑ x ∈ D, ∑ j ∈ range N, (Y.c (π x) (w571971 j) (T (e x j)) - α (π x) 1 * ((w571971 j + n : ℤ) : k)) +
        ∑ β ∈ w982008, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((w571971 j + n : ℤ) : k)) := by
    rw [hF.2, hsum]
    congr 1
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
      change Y.w455305 (T (s _)) _ - Y.w683382 T _ _ = _
      rw [w874173 x hx j, Y.w612512, hdiag]
    · refine sum_congr rfl fun β hβ => sum_congr rfl fun j hj => ?_
      change Y.w455305 (T (s _)) _ - Y.w683382 T _ _ = _
      rw [w122819 β hβ j (by have := mem_range.1 hj; omega), map_zero, map_zero, Finsupp.zero_apply, zero_sub,
        hdiag]
  have hle : LinearMap.range (LinearMap.id - s ∘ₗ Y.w455305) ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩
    exact hs1 f
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  refine ⟨s, ⟨Submodule.finiteDimensional_of_le hle, ((w204204 k A A).2.2.2.2.2 (B × ℕ) (w982008 ×ˢ range n.toNat)
    (LinearMap.id - Y.w455305 ∘ₗ s) fun v y hy => ?_).1⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := w344415 v y hy
    exact mem_product.2 ⟨h1, mem_range.2 (by omega)⟩
  · change 2 * (w555425 ((LinearMap.id - s ∘ₗ Y.w455305) ∘ₗ T) + w555425 (Y.w455305 ∘ₗ T ∘ₗ s - Y.w683382 T)) = _
    rw [w400209.2, w599514, w304552]
    have h3 : ∑ β ∈ w982008, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((w571971 j + n : ℤ) : k)) =
        -((∑ β ∈ w982008, α β 1) * ∑ j ∈ range (n - 1).toNat, ((w571971 j + n : ℤ) : k)) := by
      simp only [sum_neg_distrib, ← mul_sum, ← sum_mul]
    rw [h3]
    linear_combination (-∑ β ∈ w982008, α β 1) * w881442 (k := k) hG.pos

end w439130.w902588.v581810
