module
public import P.M26877
public import P.M36390

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain w351061 Module

private lemma w779398.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : w779398 F K n B) (hB : B ≤ B') : w779398 F K n B' := by
  obtain ⟨z, G, hz, hG, w382856, w795580, w774704⟩ := h
  exact ⟨z, G, hz, hG, w382856, w795580, w774704.trans hB⟩

theorem w000149 (h : v105787) : w693092 := by
  intro g d hg
  obtain ⟨c, C, -, hadm⟩ := h.w025880 (d := d) hg
  obtain ⟨C', hC', w527694⟩ := w106398 hg d
  refine ⟨C' * max 1 C * (1 + Real.log c.factorial), ?_⟩
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', w497543, w671896, hsize⟩ := w239371 c S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    w303689 hg F hd K L hgen S' fun l hl => hS l fun h => hl (w497543 h)
  obtain ⟨e', w681963⟩ := hadm (w194980.mk F K L hd hgen x hx S' r) w671896 ⟨J, e, he⟩
  refine (w527694 _ _ e' w681963.tov047965).mono ?_
  have h1 := w964611 S'
  have hmax : max 1 (C * w969218 F S') ≤ max 1 C * w969218 F S' :=
    max_le (by nlinarith [le_max_left 1 C]) (by nlinarith [le_max_right 1 C])
  calc C' * max 1 (C * w969218 F S') ≤ C' * (max 1 C * w969218 F S') :=
        mul_le_mul_of_nonneg_left hmax hC'
    _ ≤ C' * (max 1 C * ((1 + Real.log c.factorial) * w969218 F S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by positivity)) hC'
    _ = C' * max 1 C * (1 + Real.log c.factorial) * w969218 F S := by ring

end w439130.w250134
