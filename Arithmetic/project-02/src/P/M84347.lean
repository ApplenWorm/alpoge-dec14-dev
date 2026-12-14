import P.M30414

noncomputable section

namespace w439130.w893729.Val.w353459

open scoped NNReal Classical

variable {k : Type} [Field k] (β : Valuation k ℝ≥0)

theorem w128000 {a c : k} (ha : β a < 1) (hc : β c < 1) : β (a - c) < 1 := by
  rw [sub_eq_add_neg]
  exact β.map_add_lt ha (by rwa [Valuation.map_neg])

theorem w949058 {ι : Type} {t : Finset ι} {f : ι → k} (h : ∀ i ∈ t, β (f i) < 1) :
    β (∑ i ∈ t, f i) < 1 :=
  β.map_sum_lt one_ne_zero h

theorem w819454 (A : Finset ℝ) (ρ : ℝ) : ∃ ρ', ρ < ρ' ∧ ∀ x ∈ A, x < ρ' → x ≤ ρ := by
  let T := insert (ρ + 1) (A.filter fun x => ρ < x)
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' hT, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · rw [h]; linarith
    · exact (Finset.mem_filter.mp h).2
  · intro x hx hlt
    by_contra hn
    have h : ρ < x := lt_of_not_ge hn
    have := Finset.min'_le T x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, h⟩))
    linarith

variable {s : ℕ} (b r : Fin s → k)

theorem w553480 (m : Fin s) (ρ : ℝ≥0) :
    ∃ ρ' : ℝ, ∀ l, ((β (b l - b m) : ℝ) < ρ' ↔ β (b l - b m) ≤ ρ) := by
  obtain ⟨ρ', hlt, w328243⟩ := w819454 (Finset.univ.image fun l => (β (b l - b m) : ℝ)) ρ
  refine ⟨ρ', fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact_mod_cast w328243 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) h
  · exact lt_of_le_of_lt (by exact_mod_cast h) hlt

theorem w413934 (m : Fin s) (ρ : ℝ≥0) (g : Fin s → k) :
    ∑ l with β (b l - b m) = ρ, g l =
      ∑ l with β (b l - b m) ≤ ρ, g l - ∑ l with β (b l - b m) < ρ, g l := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy (β (b l - b m)) ρ with h | h | h
  · simp [h, h.ne, h.le]
  · simp [h]
  · simp [h.ne', not_le.mpr h, not_lt.mpr h.le]

theorem w092517 (h2 : ∀ i (ρ : ℝ), β (∑ l with (β (b l - b i) : ℝ) < ρ, r l * (b l - b i)) < 1)
    (i : Fin s) (ρ : ℝ≥0) : β (∑ l with β (b l - b i) < ρ, r l * (b l - b i)) < 1 := by
  simpa only [NNReal.coe_lt_coe] using h2 i ρ

theorem w561248 (h2 : ∀ i (ρ : ℝ), β (∑ l with (β (b l - b i) : ℝ) < ρ, r l * (b l - b i)) < 1)
    (i : Fin s) (ρ : ℝ≥0) : β (∑ l with β (b l - b i) ≤ ρ, r l * (b l - b i)) < 1 := by
  obtain ⟨ρ', w694965⟩ := w553480 β b i ρ
  rw [← Finset.filter_congr fun l _ => w694965 l]
  exact h2 i ρ'

theorem w105000 (u : Fin s → k) (hb : Function.Injective b) (i j : Fin s) :
    u i - u j = v836415 b u (i, j) * (b i - b j) := by
  by_cases h : b i - b j = 0
  · have : i = j := hb (sub_eq_zero.mp h)
    subst this
    simp
  · simp [v836415, div_mul_cancel₀ _ h]

theorem w649539 (u : Fin s → k) (i j : Fin s) : v836415 b u (i, j) = v836415 b u (j, i) := by
  simp only [v836415]
  rw [← neg_sub (u i) (u j), ← neg_sub (b i) (b j), neg_div_neg_eq]

variable (p : Fin s → Fin s)

def w040066 : Prop :=
  ∀ i, p i ≠ i → ∀ l, β (b l - b (p i)) = β (b i - b (p i)) →
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j

theorem w298111 (w039105 : w040066 β b p) (i₀ : Fin s) (w713276 : p i₀ ≠ i₀) (m : Fin s)
    (hm : p i₀ = m) (ρ : ℝ≥0) (hρ : β (b i₀ - b m) = ρ) (g : Fin s → k) :
    ∑ i with p i = m ∧ β (b i - b (p i)) = ρ, ∑ l with β (b l - b i) < ρ, g l =
      ∑ l with β (b l - b m) = ρ, g l := by
  rw [Finset.sum_comm' (t' := Finset.univ.filter fun l => β (b l - b m) = ρ)
    (s' := fun l => Finset.univ.filter fun i => (p i = m ∧ β (b i - b (p i)) = ρ) ∧ β (b l - b i) < ρ)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : β (b l - b (p i₀)) = β (b i₀ - b (p i₀)) := by
      rw [hm, hρ]; exact (Finset.mem_filter.mp hl).2
    obtain ⟨j, hj1, hj2, w300777, w826426⟩ := w039105 i₀ w713276 l hl'
    rw [hm] at hj1 hj2 w300777 w826426
    rw [hρ] at hj2 w300777 w826426
    have w702251 : j ∈ Finset.univ.filter fun i => (p i = m ∧ β (b i - b (p i)) = ρ) ∧ β (b l - b i) < ρ := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hj1, by rw [hj1]; exact hj2⟩, w300777⟩
    rw [Finset.sum_eq_single_of_mem j w702251]
    intro i hi hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact absurd (w826426 i hi.1.1 hi.2) hij
  · intro i l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hpi, hd⟩, hl⟩
      refine ⟨⟨⟨hpi, hd⟩, hl⟩, ?_⟩
      rw [hpi] at hd
      have : b l - b m = (b l - b i) + (b i - b m) := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hd]; exact hl), hd]
    · rintro ⟨h, -⟩
      exact h

theorem w027932
    (h2 : ∀ i (ρ : ℝ), β (∑ l with (β (b l - b i) : ℝ) < ρ, r l * (b l - b i)) < 1)
    (w039105 : w040066 β b p) (i₀ : Fin s) :
    β (∑ i with p i = p i₀ ∧ β (b i - b (p i)) = β (b i₀ - b (p i₀)),
      (b i - b (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l) < 1 := by
  by_cases w713276 : p i₀ = i₀
  · rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [w713276, sub_self, Valuation.map_zero, Valuation.zero_iff] at hi
      rw [hi.2, zero_mul]
  have e1 : ∀ i ∈ (Finset.univ.filter fun i => p i = p i₀ ∧ β (b i - b (p i)) = β (b i₀ - b (p i₀))),
      (b i - b (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l =
      ∑ l with β (b l - b i) < β (b i₀ - b (p i₀)), r l * (b l - b (p i₀)) -
        ∑ l with β (b l - b i) < β (b i₀ - b (p i₀)), r l * (b l - b i) := by
    intro i hi
    obtain ⟨hpi, hd⟩ := (Finset.mem_filter.mp hi).2
    rw [hd, hpi, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib,
    w298111 β b p w039105 i₀ w713276 (p i₀) rfl _ rfl, w413934]
  refine w128000 β (w128000 β (w561248 β b r h2 _ _) (w092517 β b r h2 _ _)) ?_
  refine w949058 β fun i hi => ?_
  exact w092517 β b r h2 i _

theorem w849550 {ι : Type} (t : Finset ι) (c : k) (a X : ι → k) (hc : β c ≤ 1)
    (hS : β (∑ i ∈ t, X i) < 1) (hX : ∀ i ∈ t, β (X i) ≤ 1) (ha : ∀ i ∈ t, β (a i - c) < 1) :
    β (∑ i ∈ t, a i * X i) < 1 := by
  have e : ∑ i ∈ t, a i * X i = c * ∑ i ∈ t, X i + ∑ i ∈ t, (a i - c) * X i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  refine β.map_add_lt ?_ (w949058 β fun i hi => ?_)
  · rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hc) hS
  · rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hX i hi)) (ha i hi)

end w439130.w893729.Val.w353459

namespace w439130.w893729.Val

open scoped NNReal Classical

open w353459 in
theorem w924681 : w359298 := by
  intro hP k _ β s b r u hb hr h1 h2 h3 h4
  obtain ⟨p, hsum, w039105⟩ := hP k β s b hb
  rw [hsum u r hr]
  rw [Finset.sum_congr rfl fun i _ => by rw [w105000 b u hb i (p i), mul_assoc]]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => (p i, β (b i - b (p i))))
    (t := Finset.univ.image fun i => (p i, β (b i - b (p i))))
    (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  refine w949058 β fun e he => ?_
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp he
  simp only [Prod.mk.injEq]
  refine w849550 β _ (v836415 b u (i₀, p i₀)) _ _ (h3 _) (w027932 β b r p h2 w039105 i₀) ?_ ?_
  · intro i _
    rw [Valuation.map_mul, mul_comm]
    exact h1 i (p i)
  · intro i hi
    obtain ⟨hpi, hd⟩ := (Finset.mem_filter.mp hi).2
    rw [hpi] at hd ⊢
    rw [w649539 b u i, w649539 b u i₀]
    refine h4 (p i₀) i i₀ ?_
    rw [Valuation.map_sub_swap, hd, Valuation.map_sub_swap]

end w439130.w893729.Val
