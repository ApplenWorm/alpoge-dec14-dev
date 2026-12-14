module
public import P.M97123
public import P.M42331
public import P.M50582
public import P.M07783
public import P.M24541
public import P.M39631
public import P.M36582
public import P.M23026
public import P.M46885
public import P.M85549
public import P.M08922
public import P.M29844

@[expose] public section

namespace w387988.w875162

open w351061 Real Module Matrix Complex w287950 w287950.w984954
  w287950.w855434 w287950.w750601 w287950.w639727
  w287950.w323937 w287950.w165543
  w287950.w912761 w287950.w815377

private theorem w575244 (w511009 : w984954) (w027095 : w622249)
    (w353228 : w106238) (w109318 : w855434) (w686411 : w750601)
    (w830589 : w639727) (w557922 : w323937) (hAlg : w165543)
    (w361885 : w912761) (w788521 : w977479) (w028192 : w815377)
    (w821411 : w811269) (w161819 : w414399) (w534117 : w252001) :
    w269136 := by
  intro p _ L _ j Λ ν w418967 hν w779677 hp
  by_contra hM
  push Not at hM
  have hpp : p.Prime := Fact.out
  set l := v563462 (finrank ℚ L) (ht j) p with hl
  have hh := w788521 L j
  obtain ⟨hp3, w667311⟩ := w028192 p (finrank ℚ L) (ht j) hpp hh hp
  obtain ⟨w366876, ν₁, α, β, w557112, hmax, w713276, w507945⟩ := w830589 p ν hν
  rw [← w507945] at w779677
  obtain ⟨Λ', h1, h2, hmem, hdist, hIm⟩ := w109318 Λ p w366876 ν₁ α β hpp w557112
  obtain ⟨hτ, hω, -⟩ := w534117 p L j Λ _ l hp3 w418967 w779677 rfl
  have w941235 : w366876 ≠ 0 ∨ ν₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at w557112
    simp at w557112
  obtain ⟨hN1, hN2⟩ := w686411 Λ l (max w366876.natAbs ν₁.natAbs) w366876 ν₁ w418967 w667311 hτ (le_max_left _ _)
    (le_max_right _ _) w941235
  have hnot : Λ'.ω₂ / 2 ∉ Λ'.lattice := Λ'.ω₂_div_two_notMem_lattice
  have hcos := w353228 w511009 w027095 Λ Λ' p Λ'.ω₁ (Λ'.ω₂ / 2) hmem hdist hnot
  have hper : ∀ z, ∀ ω ∈ Λ.lattice, (6 * Λ.weierstrassP (z + ω) ^ 2 - Λ.g₂ / 2) =
      6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    intro z ω hω
    rw [Λ.weierstrassP_add_coe z ⟨ω, hω⟩]
  have w795422 := w557922 Λ p w366876 ν₁ α β (fun z => 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) hper
  obtain ⟨γ, hγ⟩ := hAlg p L j Λ ![(w366876 : ZMod p), ν₁] ![(α : ZMod 2), β] w713276 w779677
  have hsum : 6 * Λ'.weierstrassP (Λ'.ω₂ / 2) ^ 2 - Λ'.g₂ / 2 = ((γ : v864631) : ℂ) := by
    rw [hcos, hγ, ← w795422, h1, h2]
  obtain ⟨w183632, w740289⟩ := w161819 Λ'
  have w528902 : γ ≠ 0 := by
    rintro rfl
    apply w183632
    rw [hsum]
    simp
  have w800715 := w361885 w534117 p L j Λ _ _ γ hp3 w418967 w779677 hγ w528902
  have w038838 : Λ.ω₁ ≠ 0 := by
    intro h0
    have := Λ.indep.ne_zero 0
    simp [h0] at this
  have hMp : max w366876.natAbs ν₁.natAbs ^ 4 ≤ p :=
    le_trans (Nat.pow_le_pow_left hmax 4) hM
  refine w821411 p (finrank ℚ L) (max w366876.natAbs ν₁.natAbs) (ht j) ‖((γ : v864631) : ℂ)‖ ‖Λ.ω₁‖
    ‖Λ'.ω₁‖ |(Λ.ω₂ / Λ.ω₁).im| (‖(w366876 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2) |(Λ'.ω₂ / Λ'.ω₁).im| hh hp hMp
    ?_ (norm_pos_iff.mpr w038838) (abs_nonneg _) ?_ hIm hN2 (by simpa using w800715) hω ?_ ?_
  · rw [norm_pos_iff]
    intro h0
    apply w528902
    exact_mod_cast h0
  · nlinarith
  · have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [h1, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hpos.ne']
    have : (w366876 : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = Λ.ω₁ * ((w366876 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)) := by
      field_simp
    rw [this, norm_mul]
    nlinarith [norm_nonneg Λ.ω₁]
  · intro hY
    rw [← hsum]
    exact w740289 hY

theorem w072384 : w985231 := fun w161819 w534117 =>
  w575244 w345602 w850844 w187639
    w822445 w957273 w183462 w424448 w249769
    w467239 w507763 w186027 w029686 w161819 w534117

end w387988.w875162
