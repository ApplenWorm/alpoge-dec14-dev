module
public import P.M49231
public import P.M58766
public import P.M96125

@[expose] public section

namespace w387988.w007212

open w351061 w387988.w304991

theorem w552760 {C₁ C₂ : ℕ → ℕ} (h₁ : w711870 C₁)
    (h₂ : w828967 C₂) (w329265 : w563031) (w324840 : w757139) (w674138 : w169936)
    (w582620 : w816764) (w694869 : w904304) (w023140 : w278365)
    (w388331 : w708545) (w254330 : w926035) (w279519 : w352979) (w275944 : w086204)
    (w395855 : w272838) : w582119 C₁ C₂ :=
  w395855 w694869 w023140 w674138 (w275944 w388331 w324840) C₁ C₂
    (w279519 w388331 C₁ C₂ (w254330 w582620 w329265 C₁ C₂ h₁ h₂))

theorem w929333 (h₁ : w141590) (h₂ : w396480)
    (w717415 : ∀ C₁ C₂, w711870 C₁ → w828967 C₂ → w582119 C₁ C₂)
    (w329265 : w563031) (w512655 : w836406) (hCoeff : w277419) (w094007 : w722246)
    (w395855 : w907894) : w042421 :=
  fun K C hK hC => w395855 hCoeff w512655 _ _ (h₂ K C hK hC) (w094007 w329265 _ (h₁ K C hK hC))
    (w717415 _ _ (h₁ K C hK hC) (h₂ K C hK hC))

theorem w908885 (h : w042421)
    (w663608 : w551861 w943603) (w073370 : w711561) :
    w307264 := by
  intro K C hK hC n X hX
  obtain ⟨hfin, hb⟩ := h K C hK hC w943603 w663608 n X hX
  have himage := (w073370 X).image_eq
  refine ⟨himage ▸ hfin.image _, ?_⟩
  rw [← himage, (w073370 X).injOn.ncard_image]
  exact hb

theorem w077579 (h : w307264) : w445234 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := w673597 hA
  obtain ⟨C, hC⟩ := w177568 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨w260675 (w816018 K C) (w768112 (w816018 K C)) n, fun X hX => ?_⟩
  obtain ⟨hfin, hb⟩ := h K C hK hC n X hX
  refine ⟨hfin, hb.trans ?_⟩
  gcongr

theorem w021401 (h : w445234) (hPos : w653225)
    (w663608 : w551861 w943603) (w836128 : w528526) :
    w239258 :=
  fun hA hC => w836128 (hPos w943603 w663608).2 (h hA hC)

end w387988.w007212
