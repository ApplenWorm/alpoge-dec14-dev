module
public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private lemma w851384 {p m n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m])
    (hn : n ≤ m) : (p : ℤ) ^ n ∣ a ↔ (p : ℤ) ^ n ∣ b := by
  have hd : (p : ℤ) ^ n ∣ b - a := (pow_dvd_pow _ hn).trans h.dvd
  exact ⟨fun ha => by simpa using dvd_add ha hd, fun hb => by simpa using dvd_sub hb hd⟩

private lemma w632639 {p m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m]) (hm : 1 ≤ m) :
    (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  simpa using w851384 h hm

private lemma w789761 {m A B A' B' : ℤ} (hA : A ≡ A' [ZMOD m]) (hB : B ≡ B' [ZMOD m]) :
    w160820 A B ≡ w160820 A' B' [ZMOD m] := by
  unfold w160820
  exact ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private lemma w630320 {p m : ℕ} [Fact p.Prime] {D D' : ℤ}
    (h : D ≡ D' [ZMOD (p : ℤ) ^ m]) (hD : D ≠ 0) (hm : padicValInt p D < m) :
    D' ≠ 0 ∧ padicValInt p D' = padicValInt p D := by
  have hk := (w851384 h hm.le).1 ((padicValInt_dvd_iff _ _).2 (Or.inr le_rfl))
  have w578897 : ¬ (p : ℤ) ^ (padicValInt p D + 1) ∣ D' := by
    rw [← w851384 h hm, padicValInt_dvd_iff]
    omega
  have hD' : D' ≠ 0 := by
    rintro rfl
    exact w578897 (dvd_zero _)
  rw [padicValInt_dvd_iff] at hk w578897
  exact ⟨hD', le_antisymm (by omega) (hk.resolve_left hD')⟩

variable {p m : ℕ} {A B A' B' : ℤ}

private lemma w912051 (hm : 2 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : w638880 p A B ↔ w638880 p A' B' := by
  unfold w638880
  rw [w851384 (w789761 hA hB) hm, w632639 hA (by omega),
    w851384 hB hm]

private lemma w169435 (hm : 6 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : w448887 p A B ↔ w448887 p A' B' := by
  unfold w448887
  rw [w851384 hA (by omega), w851384 hB hm]

private lemma w408197 (hm : 1 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : w059455 p A B = w059455 p A' B' := by
  unfold w059455
  simp only [w632639 (w789761 hA hB) hm, w632639 hA hm]

private lemma w545050 : w059455 p A B ≤ 2 := by
  unfold w059455
  split_ifs <;> omega

private lemma w846385 {e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)]) (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)])
    (h : w160820 A B ≠ 0 ∧ w638880 p A B ∧ w448887 p A B ∧ w670146 p A B + 2 = e) :
    w160820 A' B' ≠ 0 ∧ w638880 p A' B' ∧ w448887 p A' B' ∧
      w670146 p A' B' + 2 = e := by
  obtain ⟨hD, hs, hr, hi⟩ := h
  have hT := w408197 (by omega) hA hB
  have hle : w059455 p A B ≤ 2 := w545050
  unfold w670146 at hi ⊢
  have w573381 : w907883 p A B < 6 * e := by omega
  obtain ⟨hD', hv'⟩ := w630320 (w789761 hA hB) hD w573381
  have hv'' : w907883 p A' B' = w907883 p A B := hv'
  refine ⟨hD', (w912051 (by omega) hA hB).1 hs,
    (w169435 (by omega) hA hB).1 hr, ?_⟩
  rw [hv'', ← hT]
  exact hi

theorem w212959 : w342890 := by
  intro f hf p hp e A B A' B' hA hB
  have := Fact.mk hp
  obtain he | he := Nat.lt_or_ge e 2
  · refine ⟨?_, fun _ => by simp [w121017, he]⟩
    interval_cases e
    · simp [w996587]
    · have hs := w912051 (by norm_num) hA hB
      by_cases h : w638880 p A B
      · simp [w996587, h, hs.1 h]
      · simp [w996587, h, mt hs.2 h]
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ 1 := by omega
  have hiff : (w160820 A B ≠ 0 ∧ w638880 p A B ∧ w448887 p A B ∧
      w670146 p A B + 2 = e) ↔ (w160820 A' B' ≠ 0 ∧ w638880 p A' B' ∧
      w448887 p A' B' ∧ w670146 p A' B' + 2 = e) :=
    ⟨w846385 he hA hB, w846385 he hA.symm hB.symm⟩
  have w997474 : w996587 p e A B = w996587 p e A' B' := by
    simp only [w996587, h0, h1, ↓reduceIte]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  refine ⟨w997474, fun w713276 => ?_⟩
  have hc : w160820 A B ≠ 0 ∧ w638880 p A B ∧ w448887 p A B ∧
      w670146 p A B + 2 = e := by
    by_contra hc
    exact w713276 (by simp only [w996587, h0, h1, ↓reduceIte, hc])
  by_cases w729210 : p < 5
  · have w237631 : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all (config := {decide := true})
    have hT : w059455 p A B = 0 := by simp [w059455, w729210]
    have w245098 : 6 * (w907883 p A B + 2) = 6 * e := by
      have := hc.2.2.2
      unfold w670146 at this
      omega
    have hfeq := hf p w237631 A B A' B' hc.1 (w245098 ▸ hA) (w245098 ▸ hB)
    simp only [w121017, hfeq]
  · simp [w121017, w729210]

end w387988.w007212
