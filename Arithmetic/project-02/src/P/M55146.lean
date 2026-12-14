module
public import P.M19231
public import P.M54223
public import P.M82448

@[expose] public section

noncomputable section

open NumberField Polynomial
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : w767388 G)
  {b : ℕ}
include hG

omit hG in
private theorem w540722 {η : Frame F K} {u : K} (hu : η.v024771 u) {r : ℕ} (hr0 : 0 < r)
    (hrn : r ≤ η.v838020) :
    (η.v167555 u).coeff (η.v838020 - r) = C (-((r : F))⁻¹) *
      ∑ k ∈ Finset.range r, (η.v167555 u).coeff (η.v838020 - k) * η.w021049 (u ^ (r - k)) := by
  rw [hu.w983022 hrn, ← C_eq_natCast, ← mul_assoc, ← C_neg, ← C_mul]
  have : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  field_simp
  simp

theorem Frame.v024771.w920124 {η : Frame F K} {u : K} (hu : η.v024771 u) (hη : η.v838020 ≤ b)
    (h : ∀ j < η.v838020, (w438057 F J).v185148.size (η.w021049 (u ^ (j + 1))) ≤ b) :
    (w438057 F J).w284285.size (η.v167555 u) ≤ w126701 G b := by
  set ν := w438057 F J
  set n := η.v838020
  have key : ∀ r, r ≤ n → ν.v185148.size ((η.v167555 u).coeff (n - r)) ≤ G^[3 * r] b := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : (η.v167555 u).coeff (n - 0) = 1 := by
        have hm := (η.w802296 u).leadingCoeff
        rw [leadingCoeff, η.w943751] at hm
        exact hm
      rw [h1]
      exact ν.v185148.v207317 hG
    obtain ⟨i, hi⟩ : ∃ i, 3 * r = i + 3 := ⟨3 * r - 3, by omega⟩
    have hk : ∀ k ∈ Finset.range r, ν.v185148.size ((η.v167555 u).coeff (n - k) * η.w021049 (u ^ (r - k))) ≤
        G^[i + 1] b := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have h₁ : ν.v185148.size ((η.v167555 u).coeff (n - k)) ≤ G^[i] b :=
        hG.up (ih k hk (by omega)) (by omega)
      have h₂ : ν.v185148.size (η.w021049 (u ^ (r - k))) ≤ G^[i] b := by
        have := h (r - k - 1) (by omega)
        rw [show r - k - 1 + 1 = r - k by omega] at this
        exact hG.v558824 i this
      exact ν.v185148.v904578 hG h₁ h₂
    have hs := ν.v185148.v812981 hG (hG.v558824 (i + 1) (by simpa using hrn.trans hη)) hk
    have hc : ν.v185148.size (C (-((r : F))⁻¹)) ≤ G^[i + 2] b := by
      refine (ν.w658910 _).trans ?_
      rw [ν.w745277]
      show (w438057 F J).size ((r : F))⁻¹ ≤ _
      rw [w190876]
      exact hG.v558824 _ (((w438057 F J).w174568 r).trans (hrn.trans hη))
    rw [w540722 hu hr0 hrn, hi]
    exact ν.v185148.v904578 hG hc hs
  have hcoeff : ∀ j, ν.v185148.size ((η.v167555 u).coeff j) ≤ G^[3 * b] b := by
    intro j
    by_cases hj : j ≤ n
    · have := key (n - j) (Nat.sub_le n j)
      rw [Nat.sub_sub_self hj] at this
      exact hG.up this (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [η.w943751]; omega)]
      exact ν.v185148.v827238 hG
  have w795580 : (η.v167555 u).natDegree ≤ G^[3 * b] b := by
    rw [η.w943751]
    exact hG.v558824 _ hη
  have hP : ν.w284285.size (η.v167555 u) ≤ G^[3 * b + 1] b := ν.v185148.w810820 hG w795580 hcoeff
  refine hP.trans (hG.w519721 ?_)
  have h3 : 3 ≤ G^[2] b := hG.v764192 (i := 0) (by norm_num)
  have hb : b ≤ G^[2] b := hG.v558824 2 le_rfl
  have h4 : 3 * b + 1 ≤ G^[4] b := hG.v749740 (hG.v904578 h3 hb)
  exact hG.up h4 (by norm_num)

end w439130.w250134
