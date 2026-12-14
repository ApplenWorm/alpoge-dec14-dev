import P.M60700

namespace w439130.w902588.v262029

open Module v581810
open scoped Classical

variable {k A B ι : Type} [Field k] [AddCommGroup A] [Module k A] {Y : w911996 k A B} {r : ℕ}

structure v229830 (Y : w911996 k A B) (π : ι → B) (D : Finset ι) (e : ι → ℕ → A) (q : Fin r → A) : Prop where
  inj : Set.InjOn π D
  free : LinearIndependent k q
  low : ∀ f, Y.w455305 f = 0 → f ∈ Submodule.span k (Set.range q)
  up : ∀ i β (j : ℕ), Y.w455305 (q i) (β, j + 1) = 0
  all : ∀ β (j : ℕ), ∃ f, Y.w455305 f = Finsupp.single (β, j + 1) 1
  pole : ∀ x ∈ D, ∀ j : ℕ, Y.w455305 (e x (j + 1)) = Finsupp.single (π x, j + 1) 1
  approx : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, y.1 ∉ D.image π → Y.w455305 f y = v y

theorem v229830.v220501 {π : ι → B} {D : Finset ι} {e : ι → ℕ → A} {q : Fin r → A} (g : v229830 Y π D e q) :
    ∃ ε : B × ℕ → A, (∀ β j, Y.w455305 (ε (β, j + 1)) = Finsupp.single (β, j + 1) 1) ∧
      (∀ x ∈ D, ∀ j, ε (π x, j + 1) = e x (j + 1)) ∧
      ∀ y, Y.w455305 (ε y) - Finsupp.single y 1 ∈ Finsupp.supported k k (↑(D.image π ×ˢ {0}) : Set (B × ℕ)) := by
  have : ∀ β (j : ℕ), ∃ f, Y.w455305 f = Finsupp.single (β, j + 1) 1 ∧ ∀ x ∈ D, β = π x → f = e x (j + 1) := fun β j => by
    by_cases c : β ∈ D.image π
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 c
      exact ⟨_, g.pole x hx j, fun x' hx' h => by rw [g.inj hx hx' h]⟩
    · exact (g.all β j).imp fun f hf => ⟨hf, fun x hx h => absurd (h ▸ Finset.mem_image_of_mem π hx) c⟩
  choose ε w873955 w636152 using this
  have sec : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, Y.w455305 f y = if y.2 = 0 then 0 else v y := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add v w h h' =>
      obtain ⟨f, hf⟩ := h
      obtain ⟨f', hf'⟩ := h'
      exact ⟨f + f', fun y => by by_cases c : y.2 = 0 <;> simp [hf, hf', c]⟩
    | single x a =>
      obtain ⟨β, _ | j⟩ := x
      · exact ⟨0, fun y => by by_cases c : y.2 = 0 <;> simp [c, Prod.ext_iff]⟩
      · exact ⟨a • ε β j, fun y => by by_cases c : y.2 = 0 <;> simp [w873955, c, Finsupp.single_apply, Prod.ext_iff]⟩
  have : ∀ β, ∃ f, Y.w455305 f - Finsupp.single (β, 0) 1 ∈
      Finsupp.supported k k (↑(D.image π ×ˢ {0}) : Set (B × ℕ)) := fun β => by
    obtain ⟨f, hf⟩ := g.approx (Finsupp.single (β, 0) 1)
    obtain ⟨f', hf'⟩ := sec (Y.w455305 f)
    refine ⟨f - f', (Finsupp.mem_supported' _ _).2 fun y hy => ?_⟩
    by_cases c : y.2 = 0
    · simp [hf', c, hf y fun h => hy (Finset.mem_coe.2 (Finset.mem_product.2 ⟨h, by simp [c]⟩))]
    · simp [hf', c, Prod.ext_iff]
  choose η hη using this
  refine ⟨fun y => y.2.casesOn (η y.1) (ε y.1), w873955, fun x hx j => w636152 _ j x hx rfl, ?_⟩
  rintro ⟨β, _ | j⟩
  exacts [hη β, by simp [w873955]]

theorem v115849 (fl : w980313) (w283160 : w143733) {π : ι → B} {D : Finset ι} {e : ι → ℕ → A} {q : Fin r → A}
    (g : v229830 Y π D e q) {T : End k A} {α : B → ℤ → k} {N : ℕ} {τ : k} (h : Y.v719381 1 T α)
    (hα : ∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else 0) → α β i = 0)
    (hτ : w725249 (fun x i => Y.c (π x) i) T 1 (fun x => α (π x) 1) D N e q τ) : ∃ s, w491305 Y.w455305 s ∧ Y.v918804 s T = τ := by
  obtain ⟨ε, w873955, w636152, w564829⟩ := g.v220501
  obtain ⟨D', N', hb⟩ := h.w173384
  obtain ⟨m, hm, rfl⟩ := hτ
  obtain ⟨low, -, w173384⟩ := w283160 k A B Y
  have res : ∀ β f, Y.w455305 (T f) (β, 0) = 0 := fun β f => by
    obtain ⟨i, hi⟩ := low β f
    rw [w911996.w612512, hb.v891008 hi (lt_add_one _)]
    exact Finset.sum_eq_zero fun l _ => by
      rw [h.entry, show l + 1 * (w571971 0 - l + 1) = 0 by rw [w571971]; omega, Int.cast_zero, mul_zero, zero_mul]
  have out : ∀ y ∉ D.image π ×ˢ Finset.range N, ∀ f, Y.w455305 (T f) y = Y.w683382 T (Y.w455305 f) y := fun y hy f => by
    refine (w173384 T _ _ hb).2.2.2 f _ _ fun f hf => ?_
    rcases y with ⟨β, _ | j⟩
    · exact res β f
    rw [hb.v891008 hf (lt_add_one _)]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [h.entry, hα, zero_mul, zero_mul]
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico, w571971] at hy hl ⊢
    split_ifs with c
    · have := not_lt.1 fun c' => hy ⟨c, c'⟩
      omega
    · omega
  let s : (B × ℕ →₀ k) →ₗ[k] A := Finsupp.linearCombination k ε
  have w603763 : ∀ (W : Submodule k (B × ℕ →₀ k)) v, (∀ y ∈ v.support, Y.w455305 (ε y) - Finsupp.single y 1 ∈ W) →
      Y.w455305 (s v) - v ∈ W := fun W v w573381 => by
    rw [show Y.w455305 (s v) - v = (Y.w455305 ∘ₗ s - .id : End k _) (v.sum Finsupp.single) by simp, map_finsuppSum]
    refine W.sum_mem fun y hy => ?_
    simp only []
    rw [← Finsupp.smul_single_one, map_smul]
    exact W.smul_mem _ (by simpa [s] using w573381 y hy)
  have fU : Module.Finite k (Finsupp.supported k k (↑(D.image π ×ˢ {0}) : Set (B × ℕ))) :=
    .equiv (Finsupp.supportedEquivFinsupp _).symm
  have p1 : w989995 (.id - Y.w455305 ∘ₗ s) := Submodule.finiteDimensional_of_le
    (S₂ := Finsupp.supported k k (↑(D.image π ×ˢ {0}) : Set (B × ℕ))) (by
    rintro _ ⟨v, rfl⟩
    simpa using neg_mem (w603763 _ v fun y _ => w564829 y))
  have p2 : w989995 (.id - s ∘ₗ Y.w455305) := by
    refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker Y.w455305 ?_ ?_)
    · rw [← LinearMap.range_comp, show Y.w455305 ∘ₗ (.id - s ∘ₗ Y.w455305) = (.id - Y.w455305 ∘ₗ s) ∘ₗ Y.w455305 by ext; simp]
      exact Module.Finite.iff_fg.1 ((fl k _ _).2.1 _ _ _ (Or.inr p1))
    · have := Module.Finite.span_of_finite k (Set.finite_range q)
      exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le fun f hf => g.low f hf.2)
  have e1 := ((fl k A A).2.2.2.2.1 r q m ((.id - s ∘ₗ Y.w455305) ∘ₗ T) g.free (fun f => g.low _ (by
    have := w603763 ⊥ (Y.w455305 (T f)) fun y hy => by
      rcases y with ⟨β, _ | j⟩
      exacts [absurd (res β f) (Finsupp.mem_support_iff.1 hy), by simp [w873955]]
    simpa using neg_mem this)) fun i => by
      have a1 : ∀ x ∈ D, ∀ j, Y.c (π x) (w571971 j) (T (q i)) • e x j = s (Y.w455305 (Y.c (π x) (w571971 j) (T (q i)) • e x j)) ∧
          ∀ β, Y.w455305 (Y.c (π x) (w571971 j) (T (q i)) • e x j) (β, 0) = 0 := fun x hx j => by
        rcases j with _ | j
        · simp [show Y.c _ (w571971 0) _ = 0 from res (π x) (q i)]
        · simp [g.pole x hx, s, w636152 x hx]
      have a2 : Y.w455305 (∑ j, m i j • q j) = 0 := Finsupp.ext fun y => by
        rcases y with ⟨β, _ | j⟩
        · have := res β (q i)
          rwa [hm i, map_add, Finsupp.add_apply, map_sum _ _ D, Finsupp.finsetSum_apply, Finset.sum_eq_zero (s := D)
            fun x hx => by
              rw [map_sum, Finsupp.finsetSum_apply]
              exact Finset.sum_eq_zero fun j _ => (a1 x hx j).2 β, add_zero] at this
        · simp [Finsupp.finsetSum_apply, g.up]
      refine sub_eq_iff_eq_add.2 ((hm i).trans (congrArg _ ?_))
      conv_rhs => rw [LinearMap.comp_apply, hm i, map_add, a2, zero_add, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => (a1 x hx j).1).2
  have e2 := ((fl k A A).2.2.2.2.2 _ (D.image π ×ˢ Finset.range N ∪ (D.image π ×ˢ {0}).biUnion fun y =>
      (Y.w683382 T (.single y 1)).support) (Y.w455305 ∘ₗ T ∘ₗ s - Y.w683382 T) fun v y hy => by
    by_contra c
    rw [Finset.mem_union, not_or] at c
    refine Finsupp.mem_support_iff.1 hy ?_
    have : Finsupp.supported k k (↑(D.image π ×ˢ {0}) : Set (B × ℕ)) ≤ LinearMap.ker (Finsupp.lapply y ∘ₗ Y.w683382 T) := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Finsupp.notMem_support_iff.1 fun h => c.2 (Finset.mem_biUnion.2 ⟨x, hx, h⟩)
    simpa [out y c.1] using this (w603763 _ v fun y _ => w564829 y)).2
  have one : ∀ y, Y.w683382 T (.single y 1) y = α y.1 1 * ((w571971 y.2 + 1 : ℤ) : k) := fun y => by
    rw [w911996.w683382, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply, if_pos rfl]
    simpa [w911996.m, w911996.w612512] using h.entry y.1 (w571971 y.2) (w571971 y.2)
  refine ⟨s, ⟨p2, p1⟩, ?_⟩
  rw [w911996.v918804, w678457, e1, e2, ← Finset.sum_subset Finset.subset_union_left fun y _ hy => by
    rcases y with ⟨β, _ | j⟩
    exacts [by simp [res, one, w571971], by simp [s, out _ hy, w873955]], Finset.sum_product, Finset.sum_image g.inj]
  refine congrArg _ (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => ?_)
  rcases j with _ | j
  · simp [res, one, show Y.c _ (w571971 0) _ = 0 from res (π x) (e x 0)]
  · simp [s, one, w636152 x hx, w911996.w612512]

theorem w108386 (fl : w980313) (hb : w143733) (hc : v947285) (hw : v608917) {π : ι → B} {D : Finset ι}
    {e : ι → ℕ → A} {q : Fin r → A} (g : v229830 Y π D e q) {T T₀ T₁ T₂ : End k A} {α α₀ α₁ α₂ : B → ℤ → k} {N : ℕ}
    {τ : k} (h : Y.v719381 1 T α) (h₀ : Y.v719381 1 T₀ α₀) (h₁ : Y.v719381 1 T₁ α₁) (h₂ : Y.v719381 1 T₂ α₂)
    (hT : T + T = (T₀ * T₂ - T₂ * T₀) + (T * T₁ - T₁ * T))
    (hα : ∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else 0) → α β i = 0)
    (hτ : w725249 (fun x i => Y.c (π x) i) T 1 (fun x => α (π x) 1) D N e q τ) : 12 * τ = w692588 α₀ α₂ + w692588 α α₁ := by
  obtain ⟨s, hs, rfl⟩ := v115849 fl hb g h hα hτ
  obtain ⟨D', N', b⟩ := h.w173384
  obtain ⟨D₀, N₀, b₀⟩ := h₀.w173384
  obtain ⟨D₁, N₁, b₁⟩ := h₁.w173384
  obtain ⟨D₂, N₂, b₂⟩ := h₂.w173384
  have up : ∀ {U E n'}, Y.w533285 U E n' → E ⊆ D' ∪ D₀ ∪ D₁ ∪ D₂ → n' ≤ N' + N₀ + N₁ + N₂ →
      Y.w533285 U (D' ∪ D₀ ∪ D₁ ∪ D₂) (N' + N₀ + N₁ + N₂) := fun u h1 h2 => ((hb k A B Y).2.2 _ _ _ u).1 _ _ h1 h2
  have c := up b (fun x hx => by simp [hx]) (by omega)
  have e1 := (hc k A B Y s T T _ _ hs c c).1
  have e2 := (hc k A B Y s _ _ _ _ hs (((hb k A B Y).2.2 _ _ _ (up b₀ (fun x hx => by simp [hx]) (by omega))).2.1 _
    (up b₂ (fun x hx => by simp [hx]) (by omega)))
    (((hb k A B Y).2.2 _ _ _ c).2.1 _ (up b₁ (fun x hx => by simp [hx]) (by omega)))).1
  have w694113 := hw k A B Y s 1 _ _ _ _ hs h₀ h₂
  have w033666 := hw k A B Y s 1 _ _ _ _ hs h h₁
  rw [← hT, e1] at e2
  rw [show w108676 1 = 1 from rfl, Int.cast_one] at w694113 w033666
  linear_combination 6 * e2 + w694113 + w033666

end w439130.w902588.v262029
