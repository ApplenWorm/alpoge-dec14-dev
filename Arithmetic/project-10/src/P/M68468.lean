module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open w387988.w304991 WeierstrassCurve

private theorem w789761 {n A B A' B' : ℤ} (hA : A ≡ A' [ZMOD n])
    (hB : B ≡ B' [ZMOD n]) : w160820 A B ≡ w160820 A' B' [ZMOD n] :=
  ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private theorem w630320 {p : ℕ} [Fact p.Prime] {a b : ℤ} {M : ℕ} (ha : a ≠ 0)
    (h : a ≡ b [ZMOD (p : ℤ) ^ M]) (hM : padicValInt p a < M) :
    b ≠ 0 ∧ padicValInt p b = padicValInt p a := by
  set k := padicValInt p a
  have hdiff : (p : ℤ) ^ (k + 1) ∣ b - a := (pow_dvd_pow _ hM).trans h.dvd
  have ha' : ¬ (p : ℤ) ^ (k + 1) ∣ a := fun hka => by
    rcases (padicValInt_dvd_iff _ _).1 hka with h0 | hle
    exacts [ha h0, by omega]
  have hb : (p : ℤ) ^ k ∣ b := by
    rw [show b = a + (b - a) by ring]
    exact (padicValInt_dvd a).add ((pow_dvd_pow _ k.le_succ).trans hdiff)
  have hb' : ¬ (p : ℤ) ^ (k + 1) ∣ b := fun w777486 => ha' <| by
    rw [show a = b - (b - a) by ring]
    exact w777486.sub hdiff
  have w055743 : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  rw [padicValInt_dvd_iff] at hb hb'
  exact ⟨w055743, by omega⟩

private theorem v540452 {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := Padic.valuation_intCast (p := p) a
  rw [← PadicInt.coe_intCast, PadicInt.valuation_coe] at h
  exact_mod_cast h

private theorem w689867 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

private theorem w058111 {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {D : ℤ}
    (hD : D ≠ 0) : padicValInt p (16 * D) ≤ padicValInt p D + 4 := by
  rw [padicValInt.mul (by norm_num) hD]
  have h : ¬ (p : ℤ) ^ 5 ∣ 16 := by
    rcases hp with rfl | rfl <;> norm_num
  rw [padicValInt_dvd_iff] at h
  omega

private theorem w868414 {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    {c : ℤ_[p]} (h : 48 * (p : ℤ_[p]) ^ 4 ∣ c) :
    (p : ℤ_[p]) ^ 7 ∣ c ∨ (p ≠ 2 ∧ (p : ℤ_[p]) ^ 3 ∣ c) := by
  rcases hp with rfl | rfl
  · exact Or.inl ((Dvd.intro 6 (by push_cast; ring)).trans h)
  · exact Or.inr ⟨by norm_num, (Dvd.intro 144 (by push_cast; ring)).trans h⟩

private theorem w652018 (w432594 : w713863) (w246785 : w599256)
    (hSB : w807167) {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {A B A' B' : ℤ}
    (hD : w160820 A B ≠ 0) (hD' : w160820 A' B' ≠ 0)
    (hk : w907883 p A' B' = w907883 p A B)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * (w907883 p A B + 2))])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * (w907883 p A B + 2))]) :
    w125112 ((w923474 A B).baseChange ℚ_[p]) ⊆
      w125112 ((w923474 A' B').baseChange ℚ_[p]) := by
  rintro f ⟨W, κ, hW, hκ, hf⟩
  obtain ⟨hΔ, hc₄, w974948⟩ := w432594 p A B W hD hW
  have w306891 : padicValInt p (16 * w160820 A B) ≤ w907883 p A B + 4 :=
    w058111 hp hD
  obtain ⟨T, w122025, w536135, w630199⟩ : ∃ T, 7 ≤ T ∧ (∀ n, κ = .w401001 n → n + 5 ≤ T) ∧
      (T = 7 ∨ T ≤ w907883 p A B + 3) := by
    cases κ with
    | w401001 n =>
      by_cases hn : n ≤ 2
      · exact ⟨7, le_rfl, fun m hm => (by cases hm; omega), Or.inl rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hdvd, h7, h3⟩ := hSB p W (m + 1) (by omega) hκ.1
      have hle : m + 1 + 6 ≤ W.Δ.valuation := w689867 hΔ hdvd
      have w573381 : W.Δ.valuation ≤ padicValInt p (16 * w160820 A B) := by
        by_contra hlt
        rcases w868414 hp (hc₄ (by omega)) with h | ⟨h2, h⟩
        exacts [h7 h, h3 h2 h]
      exact ⟨m + 1 + 5, by omega, fun j hj => (by cases hj; omega), Or.inr (by omega)⟩
    | _ => exact ⟨7, le_rfl, fun _ h => (by cases h), Or.inl rfl⟩
  obtain ⟨W', hW', h₁, h₂, h₃, h₄, h₆, w660856⟩ :=
    w974948 A' B' _ T hA hB (by omega) (by omega)
  have hd : (w160820 A B : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD
  have hd' : (w160820 A' B' : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD'
  have w870431 : W'.Δ ≠ 0 := fun h0 => mul_ne_zero hΔ hd' (by rw [← w660856, h0, zero_mul])
  have w107972 : W'.Δ.valuation = W.Δ.valuation := by
    have h := congrArg PadicInt.valuation w660856
    rw [PadicInt.valuation_mul w870431 hd, PadicInt.valuation_mul hΔ hd', v540452,
      v540452] at h
    have hk' : padicValInt p (w160820 A' B') = padicValInt p (w160820 A B) := hk
    omega
  exact ⟨W', κ, hW', w246785 p W W' κ T w122025 w536135 h₁ h₂ h₃ h₄ h₆ w870431 w107972 hΔ hκ, w107972 ▸ hf⟩

theorem w695673 : w485415 := by
  intro w432594 w246785 hSB p hp A B A' B' hD hA hB
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hD', hk⟩ := w630320 hD (w789761 hA hB)
    (show w907883 p A B < _ by omega)
  simp only [w943603, hprime, ↓reduceDIte, w171622]
  congr 1
  refine (w652018 w432594 w246785 hSB hp hD hD' hk hA hB).antisymm
    (w652018 w432594 w246785 hSB hp hD' hD hk.symm ?_ ?_)
  · rw [show w907883 p A' B' = w907883 p A B from hk]
    exact hA.symm
  · rw [show w907883 p A' B' = w907883 p A B from hk]
    exact hB.symm

end w387988.w007212
