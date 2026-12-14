module
public import P.M21670

noncomputable section

namespace w439130.w611278

open Finset

variable {g : ℕ}

private def w866710 (T : w574215 g → ℤ) (x : Fin g → ℝ) : ℝ :=
  ∑ p : w574215 g, (T p : ℝ) * x p.1.1 * x p.1.2

private def w897838 (j : Fin g) : w574215 g := ⟨(j, j), le_rfl⟩

private lemma v849809 {T : w574215 g → ℤ} (hT : w232899 T) (j : Fin g) :
    0 ≤ T (w897838 j) := by
  have h : 0 ≤ w866710 T (Pi.single j 1) := hT _
  unfold w866710 at h
  rw [Finset.sum_eq_single (w897838 j)] at h
  · simpa [w897838] using h
  · intro p _ hp
    by_cases h1 : p.1.1 = j
    · by_cases h2 : p.1.2 = j
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
      · simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

private lemma w479014 (T : w574215 g → ℤ) (p : w574215 g) (hp : p.1.1 < p.1.2)
    (s : ℝ) : w866710 T (Pi.single p.1.1 1 + Pi.single p.1.2 s) =
      T (w897838 p.1.1) + T (w897838 p.1.2) * s ^ 2 + T p * s := by
  classical
  have w713276 : p.1.1 ≠ p.1.2 := hp.ne
  have h12 : w897838 p.1.1 ≠ w897838 p.1.2 := by
    intro h; exact w713276 (congrArg (fun q : w574215 g => q.1.1) h)
  have w832169 : w897838 p.1.1 ≠ p := by
    intro h; exact w713276 (congrArg (fun q : w574215 g => q.1.2) h)
  have h2p : w897838 p.1.2 ≠ p := by
    intro h; exact w713276 (congrArg (fun q : w574215 g => q.1.1) h).symm
  unfold w866710
  rw [← Finset.sum_subset (Finset.subset_univ {w897838 p.1.1, w897838 p.1.2, p})]
  · rw [Finset.sum_insert (by simp [h12, w832169]), Finset.sum_insert (by simp [h2p]),
      Finset.sum_singleton]
    simp [w897838, w713276, w713276.symm]
    ring
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨w094685, w423175, hq3⟩ := hq
    have key : (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.1 = 0 ∨
        (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.2 = 0 := by
      by_cases a1 : q.1.1 = p.1.1
      · by_cases w747348 : q.1.2 = p.1.1
        · exact absurd (Subtype.ext (Prod.ext a1 w747348 : q.1 = (w897838 p.1.1).1)) w094685
        · by_cases w583709 : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a1 w583709 : q.1 = p.1)) hq3
          · right; simp [w747348, w583709]
      · by_cases a2 : q.1.1 = p.1.2
        · by_cases w583709 : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a2 w583709 : q.1 = (w897838 p.1.2).1)) w423175
          · by_cases w747348 : q.1.2 = p.1.1
            · exfalso
              have := q.2
              rw [a2, w747348] at this
              exact absurd this (not_le.mpr hp)
            · right; simp [w747348, w583709]
        · left; simp [a1, a2]
    rcases key with h | h <;> simp [h]

private lemma w074140 {T : w574215 g → ℤ}
    (hT : w232899 T) (p : w574215 g) (hp : p.1.1 < p.1.2) :
    |T p| ≤ T (w897838 p.1.1) + T (w897838 p.1.2) := by
  have h1 : 0 ≤ w866710 T (Pi.single p.1.1 1 + Pi.single p.1.2 1) := hT _
  have h2 : 0 ≤ w866710 T (Pi.single p.1.1 1 + Pi.single p.1.2 (-1)) := hT _
  rw [w479014 T p hp] at h1 h2
  have w860464 : (0 : ℝ) ≤ T (w897838 p.1.1) + T (w897838 p.1.2) + T p := by nlinarith
  have h2' : (0 : ℝ) ≤ T (w897838 p.1.1) + T (w897838 p.1.2) - T p := by nlinarith
  have w674330 : 0 ≤ T (w897838 p.1.1) + T (w897838 p.1.2) + T p := by exact_mod_cast w860464
  have w399631 : 0 ≤ T (w897838 p.1.1) + T (w897838 p.1.2) - T p := by exact_mod_cast h2'
  rw [abs_le]
  constructor <;> linarith

private lemma w746962 {T : w574215 g → ℤ} (hT : w232899 T) (p : w574215 g) :
    |T p| ≤ w051544 T := by
  classical
  have hnn := v849809 hT
  have w592256 : w051544 T = ∑ j, T (w897838 j) := rfl
  rw [w592256]
  rcases lt_or_eq_of_le p.2 with hp | hp
  · have w713276 : p.1.1 ≠ p.1.2 := hp.ne
    calc |T p| ≤ T (w897838 p.1.1) + T (w897838 p.1.2) := w074140 hT p hp
      _ = ∑ j ∈ {p.1.1, p.1.2}, T (w897838 j) := by rw [Finset.sum_pair w713276]
      _ ≤ ∑ j, T (w897838 j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)
  · have hpd : p = w897838 p.1.1 := Subtype.ext (Prod.ext rfl hp.symm)
    rw [hpd, abs_of_nonneg (hnn _)]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)

private lemma v936090 {T : w574215 g → ℤ} (hT : w232899 T) {X : ℤ}
    (hX : w051544 T ≤ X) :
    T ∈ Fintype.piFinset fun _ : w574215 g => Finset.Icc (-X) X := by
  rw [Fintype.mem_piFinset]
  intro p
  rw [Finset.mem_Icc]
  exact abs_le.mp ((w746962 hT p).trans hX)

private lemma w825767 (g : ℕ) : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (n - i) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range n, (n + 1 - i) = ∑ i ∈ Finset.range n, ((n - i) + 1) :=
        Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        show n + 1 - n = 1 by omega]
      nlinarith [ih]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  simp only [Finset.filter_le_eq_Ici, Fin.card_Ici]
  rw [Fin.sum_univ_eq_sum_range (fun i => g - i)]
  have := hsum g
  omega

public theorem w043043 : w112939 := by
  intro g
  refine ⟨2, fun X hX => ⟨Fintype.piFinset fun _ : w574215 g => Finset.Icc (-⌊X⌋) ⌊X⌋,
    fun T hT w018205 => v936090 hT (Int.le_floor.mpr w018205), ?_⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, w825767, Int.card_Icc]
  have h0 : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX
  have h1 : ((⌊X⌋ + 1 - -⌊X⌋).toNat : ℝ) ≤ 2 * X + 1 := by
    rw [show ⌊X⌋ + 1 - -⌊X⌋ = 2 * ⌊X⌋ + 1 by ring]
    have : ((2 * ⌊X⌋ + 1).toNat : ℤ) = 2 * ⌊X⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : ((2 * ⌊X⌋ + 1).toNat : ℝ) = ((2 * ⌊X⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [h2]
    push_cast
    linarith [Int.floor_le X]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h1 _

end w439130.w611278
