import P.M55909

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w151598
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888 w903466

theorem w521520 : w770553 := by
  intro w810774 w290250 w760459 w027095 w520843 p _ _ W n ζ ξ κ l ι _ _ dep E s hp w578199 hC hE
  have hj : ∀ β : w846893.v973332 dep, w957165 dep β < n := fun β => lt_of_lt_of_le β.2 (w578199 β.1.1)
  obtain ⟨b, hb⟩ := hC.action (w957165 dep) hj E hE
  let d : w704127 ζ κ (w957165 dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : w846893.v973332 dep => w810774 p (b.X β) (b.w553964 β) hp
  let w731930 : (ι → v608917 p) → ι → v608917 p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : w846893.v973332 dep × s => hb q.1 (w731930 q.2.1 q.1.1.1)
  obtain ⟨C, w155199⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (w155199 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (w155199 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (w846893.v973332 dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D w731726 w027689
  choose u hu using w731726
  let u' : ∀ β, w891323 (d.v663616 β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := w290250 p W n ζ κ (w957165 dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := w027095 p W n ζ ξ κ dep E (w731930 y) hj hC.w515110 hE (w760459 p dep (w731930 y))
  have w105227 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, w633124 ((u' β).U (x β)).1 (d.v663616 β 0).up
      (ξ E (w442346 β (w731930 y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (w117696.1 (w027689 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) w105227.le)
  have w495259 := w520843 p W n ζ κ (w957165 dep) E d D _ u' x _ (w268456 ξ E (w731930 y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (w846893.v973332 dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := w495259.mono hcard a
  rw [hw x]
  simp only [w130487, mul_one]
  exact key

end w439130.w906888.w731238.w151598
