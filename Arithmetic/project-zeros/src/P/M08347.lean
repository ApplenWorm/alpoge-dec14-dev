module

public import P.M26907
public import P.M16973
public import P.M61255
public import P.M01431
public import P.M68022

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w497097.w160862 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∃ v : R.supp → Fin w231743.I → w541013.w556548 L, (∀ p b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v p b)) ∧
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      ∀ p ∈ R.w361913,
        ∑ b, (((R.L' p).A : ℝ) * w850857 w231743.w246276 ((R.L' p).w740982 (v p b)) + (R.L' p).v167553 (R.w147888 p.1 p.2 b)) -
            (w231743.I + 1) * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) ≤
          (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨k', w593578, hP⟩ := w541013.w062706 hH 3 2
  obtain ⟨c₁, h₁⟩ := w560429.w069544 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w560429.v384309 hH k' β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := w560429.v761929 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ w593578), fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ w402844 (le_trans (by omega) hc) w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := h₂ w402844 (le_trans (by omega) hc) w908345 w066321 c B
  obtain ⟨x₃, hx₃⟩ := h₃ w402844 (le_trans (by omega) hc) w908345 w066321 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun w231743 R hx => ?_⟩
  have hx1 : x₁ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have w501123 : (1 : ℝ) ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hT := hx₂ w231743 R hx2
  have hT' : ∀ (p : R.supp) (b : Fin w231743.I), _ := fun p b => (hT p).2 b
  choose v w573381 using hT'
  refine ⟨v, fun p b => (w573381 p b).1, fun X w698149 w073787 p hp => ?_⟩
  haveI := w231743.w107780
  obtain ⟨w617340, hS, hS', hr, hsA, hβ, w740289, w497236⟩ := hx₃ w231743 R hx3 p
  have hB := hx₁ w231743 R hx1 p hp (v p) (fun b => (w573381 p b).1) X w698149 w073787
  have w034648 : (R.L' p).v364617 w593578 := w541013.v364617.mono (le_trans (by omega) hc) (R.w487660 p.1 p.2)
  have hPc : ∀ k : R.w558414,
      (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
          ((R.w120706 p.1).v885041 ((R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 (v p (R.w600635 k))) w231743.q (X k))) -
          (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
          ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) := fun k =>
    hP (R.L' p) w034648 R.w600635 w231743.w246276 w231743.q R.q' X w698149 (w617340 X w698149 w073787) (w231743.w246276 / 2)
      (fun b => (R.L' p).w740982 (v p b)) (w231743.w226739 p.1) (fun b => (w573381 p b).1.2.2.2.1) (fun b => (w573381 p b).2.1)
      hS hS' hr (fun b => (w573381 p b).2.2.1) hsA hβ _ k ((hT p).1 k)
  have w222776 : ∀ b, _ := fun b => (w573381 p b).2.2.2 X w698149 w073787
  have e1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => w222776 b)
  have e2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hPc k)
  have w694113 : ∀ T : Fin w231743.I → R.w558414 → ℝ,
      (∑ b, ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b), T b k) = ∑ k, T (R.w600635 k) k := by
    intro T
    rw [← Finset.sum_fiberwise Finset.univ R.w600635 (fun k => T (R.w600635 k) k)]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k hk => ?_))
    rw [(Finset.mem_filter.1 hk).2]
  replace e1 := le_trans e1 (le_of_eq (w694113 _))
  beta_reduce at e1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  have w418287 : 0 ≤ w231743.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (0 : ℝ) ≤ w231743.I := Nat.cast_nonneg _
  have hP0 : 0 ≤ w231743.I * (w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ)) := mul_nonneg hI (mul_nonneg w497236 w418287)
  nlinarith [hB, e1, e2, w740289, hP0, mul_nonneg w497236 w418287]

end w920300
