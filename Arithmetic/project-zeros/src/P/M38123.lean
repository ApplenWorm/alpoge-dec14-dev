module
public import P.M59365
public import P.M99878

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.w224411

open w883580 w357961 w357961.w080701 w903466

section w560912

variable {L : Type*} [w694147 L]

theorem w265301 (x y : w560912 L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) :
    (⨆ a, x.step a ⊓ y.step (c - a)) = ⨆ a, x.step a ⊓ y.step ((⌈c⌉ : ℤ) - a) := by
  apply le_antisymm
  · refine iSup_le fun a => le_iSup_of_le ((⌈a⌉ : ℤ) : ℝ) ?_
    rw [hx a]
    refine inf_le_inf_left _ ?_
    have h1 : y.step (c - a) ≤ y.step (c - (⌈a⌉ : ℤ)) := y.anti (by linarith [Int.le_ceil a])
    have h2 : y.step (c - (⌈a⌉ : ℤ)) = y.step ((⌈c⌉ : ℤ) - (⌈a⌉ : ℤ)) := by
      rw [hy (c - (⌈a⌉ : ℤ)), Int.ceil_sub_intCast]
      push_cast
      rfl
    exact h1.trans h2.le
  · exact iSup_le fun a => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [Int.le_ceil c])))

theorem w074669 (x y : w560912 L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) : (x ⊞₂ y).step c = (x ⊞₂ y).step (⌈c⌉ : ℤ) := by
  apply le_antisymm
  · rw [w560912.w823686 x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c'' w120835 => ?_
    rcases lt_or_ge c'' c with h | h
    · rw [w560912.w823686]
      exact iInf₂_le c'' h
    · have hc1 : ((⌈c⌉ : ℤ) : ℝ) < c + 1 := Int.ceil_lt_add_one c
      have w120835 : (c'' : ℝ) < (⌈c⌉ : ℤ) := w120835
      set c' : ℝ := (c + (((⌈c⌉ : ℤ) : ℝ) - 1)) / 2 with w136706
      have w601026 : c' < c := by rw [w136706]; linarith
      have e1 : ⌈c'⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        constructor
        · rw [w136706]; linarith
        · rw [w136706]; linarith [Int.le_ceil c]
      have e2 : ⌈c''⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        exact ⟨by linarith, w120835.le⟩
      have f1 := w265301 x y hx hy c''
      have f2 := w265301 x y hx hy c'
      rw [e2] at f1
      rw [e1] at f2
      rw [f1, ← f2, w560912.w823686]
      exact iInf₂_le c' w601026
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end w560912

variable {K : Type} [Field K] {M : w322504 K}

theorem w585592 {x y : M.F} {R R' : ℕ} (hx : w904492.w327685 x R) (hy : w904492.w327685 y R') :
    w904492.w327685 (x ⊞₂ y) (R + R') := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, w722886⟩ := hy
  refine ⟨w074669 x y hx1 hy1, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [w560912.w823686]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(R : ℝ)) ?_
    have w120835 : c' < -((R + R' : ℕ) : ℝ) := hc'
    push_cast at w120835
    rw [hx2]
    refine le_inf le_rfl ?_
    rw [← hy2]
    exact y.anti (by linarith)
  · apply le_antisymm _ bot_le
    rw [w560912.w823686]
    have hlt : ((R + R' : ℕ) : ℝ) + 1 / 2 < ((R + R' : ℕ) : ℝ) + 1 := by linarith
    have hmem : ((R + R' : ℕ) : ℝ) + 1 / 2 ∈ Set.Iio (((R + R' : ℕ) : ℝ) + 1) := hlt
    refine (iInf₂_le _ hmem).trans ?_
    refine iSup_le fun a => ?_
    push_cast
    rcases le_or_gt a R with ha | ha
    · refine inf_le_right.trans ?_
      rw [hy1]
      have w501449 : (R' : ℤ) < ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := by
        rw [Int.lt_ceil]
        push_cast
        linarith
      rw [← w722886]
      refine y.anti ?_
      have : ((R' : ℤ) + 1 : ℤ) ≤ ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := w501449
      exact_mod_cast this
    · refine inf_le_left.trans ?_
      rw [hx1]
      have w501449 : (R : ℤ) < ⌈a⌉ := by
        rw [Int.lt_ceil]
        exact_mod_cast ha
      rw [← hx3]
      refine x.anti ?_
      have : ((R : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := w501449
      exact_mod_cast this

end w920300.w224411
