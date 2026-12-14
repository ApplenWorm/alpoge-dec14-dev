module
public import P.M21756
public import P.M80273
public import P.M68474

@[expose] public section

noncomputable section

namespace w439130.w611278.v281166

open Matrix Complex

variable {g M : ℕ}

private theorem w980331 {m : w574215 g → ℤ} (hm : w249429 m) (p : w574215 g) :
    |m p| ≤ w474517 m := by
  have hdiag : ∀ j, 0 ≤ m (w897838 j) := fun j => by
    have h := hm (w897838 j)
    change 2 * |m (w897838 j)| ≤ m (w897838 j) + m (w897838 j) at h
    linarith [abs_nonneg (m (w897838 j)), le_abs_self (m (w897838 j))]
  have hle : ∀ j, m (w897838 j) ≤ w474517 m := fun j =>
    Finset.single_le_sum (f := fun k => m (w897838 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem w354371 (m m' : w574215 g → ℤ) :
    w474517 (m + m') = w474517 m + w474517 m' := by
  simp [w474517, Finset.sum_add_distrib]

private theorem w744768 (d d' : ℕ) (m m' : w574215 g → ℤ) (x : w594081 g → ℂ) :
    w410844 M (d + d') (m + m') x = w410844 M d m x * w410844 M d' m' x := by
  simp only [w410844, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem w225727 (hM : 0 < M) {F G : w034115 g} {d d' : ℕ} (hF : w395818 ⊤ M F)
    (hG : w395818 ⊤ M G) (w418463 : w912376 d F) (w382075 : w912376 d' G) (m : w574215 g → ℤ)
    (s : Finset (w574215 g → ℤ))
    (hs : ∀ m₁, w249429 m₁ → w249429 (m - m₁) → m₁ ∈ s) :
    w852991 M (d + d') m (F * G) = ∑ m₁ ∈ s, w852991 M d m₁ F * w852991 M d' (m - m₁) G := by
  let T : Set ((ℕ × (w574215 g → ℤ)) × (ℕ × (w574215 g → ℤ))) :=
    {p | w249429 p.1.2 ∧ w249429 p.2.2}
  have hfin : ∀ D B : ℕ,
      {i : T | i.1.1.1 + i.1.2.1 ≤ D ∧ w474517 (i.1.1.2 + i.1.2.2) ≤ B}.Finite := by
    intro D B
    have w046396 := (Set.finite_Iic D).prod (Set.Finite.pi fun _ : w574215 g => Set.finite_Icc (-(B : ℤ)) B)
    refine ((w046396.prod w046396).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨⟨d₁, m₁⟩, d₂, m₂⟩, h₁, h₂⟩ ⟨hd, hB⟩
    have t₁ := w177965 h₁
    have t₂ := w177965 h₂
    rw [w354371] at hB
    dsimp only at hd hB t₁ t₂
    exact ⟨⟨show d₁ ≤ D by omega, fun p _ => abs_le.mp ((w980331 h₁ p).trans (by linarith))⟩,
      ⟨show d₂ ≤ D by omega, fun p _ => abs_le.mp ((w980331 h₂ p).trans (by linarith))⟩⟩
  have hsum : ∀ x : w144373 g,
      HasSum (fun i : T => w852991 M i.1.1.1 i.1.1.2 F * w852991 M i.1.2.1 i.1.2.2 G *
        w410844 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1) ((F * G).1 x) ∧
      Summable fun i : T => ‖w852991 M i.1.1.1 i.1.1.2 F * w852991 M i.1.2.1 i.1.2.2 G *
        w410844 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1‖ := by
    intro x
    obtain ⟨w644548, hFn⟩ := hF.w495841 hM x
    obtain ⟨w860779, w875819⟩ := hG.w495841 hM x
    let w461042 : ℕ × (w574215 g → ℤ) → ℂ := fun q => w852991 M q.1 q.2 F * w410844 M q.1 q.2 x.1
    let w139606 : ℕ × (w574215 g → ℤ) → ℂ := fun q => w852991 M q.1 q.2 G * w410844 M q.1 q.2 x.1
    have hmul : HasSum (fun p : (ℕ × (w574215 g → ℤ)) × (ℕ × (w574215 g → ℤ)) => w461042 p.1 * w139606 p.2)
        (F.1 x * G.1 x) :=
      HasSum.mul (f := w461042) (g := w139606) w644548 w860779 (summable_mul_of_summable_norm (f := w461042) (g := w139606) hFn w875819)
    have hnorm : Summable fun p : (ℕ × (w574215 g → ℤ)) × (ℕ × (w574215 g → ℤ)) => ‖w461042 p.1 * w139606 p.2‖ :=
      Summable.mul_norm (f := w461042) (g := w139606) hFn w875819
    have hsupp : Function.support
        (fun p : (ℕ × (w574215 g → ℤ)) × (ℕ × (w574215 g → ℤ)) => w461042 p.1 * w139606 p.2) ⊆ T := by
      intro p hp
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hp ?_
        change w852991 M p.1.1 p.1.2 F * w410844 M p.1.1 p.1.2 x.1 * w139606 p.2 = 0
        rw [hF.w601093 hM _ h, zero_mul, zero_mul]
      · by_contra h
        refine hp ?_
        change w461042 p.1 * (w852991 M p.2.1 p.2.2 G * w410844 M p.2.1 p.2.2 x.1) = 0
        rw [hG.w601093 hM _ h, zero_mul, mul_zero]
    have w220495 : ∀ i : T, w852991 M i.1.1.1 i.1.1.2 F * w852991 M i.1.2.1 i.1.2.2 G *
        w410844 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1 = w461042 i.1.1 * w139606 i.1.2 := by
      intro i
      simp only [w461042, w139606]
      rw [w744768]
      ring
    have w573381 : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [w220495, w573381]
    exact ⟨(hasSum_subtype_iff_of_support_subset hsupp).mpr hmul, hnorm.subtype T⟩
  rw [w445112 (I := T) hM (fun i => i.2.1.add i.2.2) hfin hsum (d + d') m]
  let f : (ℕ × (w574215 g → ℤ)) × (ℕ × (w574215 g → ℤ)) → ℂ := fun p =>
    if p.1.1 + p.2.1 = d + d' ∧ p.1.2 + p.2.2 = m then
      w852991 M p.1.1 p.1.2 F * w852991 M p.2.1 p.2.2 G else 0
  have w975581 : Function.support f ⊆ T := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      simp only [f, hF.w601093 hM _ h, zero_mul, ite_self]
    · by_contra h
      refine hp ?_
      simp only [f, hG.w601093 hM _ h, mul_zero, ite_self]
  have hoff : ∀ p ∉ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p = 0 := by
    rintro ⟨⟨d₁, m₁⟩, d₂, m₂⟩ hp
    simp only [f]
    split_ifs with h
    · obtain ⟨hd, hm⟩ := h
      by_cases h₁ : d₁ = d
      · by_cases h₂ : d₂ = d'
        · by_cases a₁ : w249429 m₁
          · by_cases a₂ : w249429 m₂
            · exfalso
              subst h₁ h₂ hm
              have hsub : m₁ + m₂ - m₁ = m₂ := add_sub_cancel_left m₁ m₂
              refine hp (Finset.mem_image.mpr ⟨m₁, hs m₁ a₁ (by rwa [hsub]), ?_⟩)
              rw [hsub]
            · rw [hG.w601093 hM _ a₂, mul_zero]
          · rw [hF.w601093 hM _ a₁, zero_mul]
        · rw [w199160 hM hG w382075 h₂, mul_zero]
      · rw [w199160 hM hF w418463 h₁, zero_mul]
    · rfl
  calc (∑' i : T, if i.1.1.1 + i.1.2.1 = d + d' ∧ i.1.1.2 + i.1.2.2 = m then
          w852991 M i.1.1.1 i.1.1.2 F * w852991 M i.1.2.1 i.1.2.2 G else 0)
      = ∑' i : T, f i := rfl
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset w975581
    _ = ∑ p ∈ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p := tsum_eq_sum hoff
    _ = ∑ m₁ ∈ s, f ((d, m₁), (d', m - m₁)) :=
        Finset.sum_image fun a _ b _ h => congrArg (fun p => p.1.2) h
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp [f]

end w439130.w611278.v281166
