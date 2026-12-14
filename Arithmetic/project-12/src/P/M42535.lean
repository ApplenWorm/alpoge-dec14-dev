import P.M26926
import P.M74198

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789 w208215

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {S : v895175 2 K F D} {f g : F}
theorem w609534 (a : f ∈ S.w579066.valuationSubring) (b : g ∈ S.w579066.valuationSubring) : w398963 S (f + g) = w398963 S f + w398963 S g := w571952 a b
theorem w016643 (a : f ∈ S.w579066.valuationSubring) (b : g ∈ S.w579066.valuationSubring) : w398963 S (f - g) = w398963 S f - w398963 S g := w332196 a b
theorem w960845 (a : f ∈ S.w579066.valuationSubring) (b : g ∈ S.w579066.valuationSubring) : w398963 S (f * g) = w398963 S f * w398963 S g := w485818 a b
theorem w000152 (a : f ∈ S.w579066.valuationSubring) (n : ℕ) : w398963 S (f ^ n) = w398963 S f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w499298]
  | succ n ih => rw [pow_succ, pow_succ, w960845 (pow_mem a n) a, ih]
theorem w139402 : w398963 S 2 = 0 := w735626 w652699
theorem w832098 : w398963 S 0 = 0 := w735626 (by simp)
theorem w399479 : (2 : w533961 S) = 0 := by
  rw [← one_add_one_eq_two, ← w499298, ← w609534 (one_mem _) (one_mem _), one_add_one_eq_two, w139402]
theorem w681868 {w : Valuation F Γ} (a : w (f ^ 2) ≤ 1) : f ∈ w.valuationSubring :=
  (pow_le_one_iff_of_nonneg (a := w f) zero_le' two_ne_zero).1 ((map_pow _ _ _).symm.trans_le a)
variable [CharZero F] {δ q : F → F} (ap : v090508 2 S.w579066 δ) (fr : w702175 S.w579066 δ q)
omit [CharZero F] in
include fr in
theorem w199858 (a : f ∈ S.w579066.valuationSubring) : q f ∈ S.w579066.valuationSubring := (fr.bound f).trans (pow_le_one' a 2)
include ap fr
theorem w280487 (a : f ∈ S.w579066.valuationSubring) (b : g ∈ S.w579066.valuationSubring) : ∃ r ∈ S.w579066.valuationSubring,
    δ (f + g) = δ f + δ g + 2 * r ∧ w398963 S r ^ 2 = w398963 S (q (f + g)) + w398963 S (q f) + w398963 S (q g) + w398963 S f * w398963 S g := by
  obtain ⟨r, hr, e⟩ := w664444 ap (z := 1) (a.trans_eq S.w579066.map_one.symm) (b.trans_eq S.w579066.map_one.symm)
  have h := w735626 ((fr.add f g).trans_lt (mul_lt_one_of_lt_of_le w652699 (pow_le_one' (max_le a b) 2)))
  have := w199858 fr a; have := w199858 fr b; have := w199858 fr (add_mem a b)
  rw [show (δ (f + g) - δ f - δ g) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [w609534, w016643, w960845, w000152, w139402, w832098, w499298] at h
  exact ⟨r, hr, by linear_combination e, by c2 (w399479 (S := S)), h⟩
theorem w318516 (a : f ∈ S.w579066.valuationSubring) (b : g ∈ S.w579066.valuationSubring) : ∃ r ∈ S.w579066.valuationSubring,
    δ (f * g) = f * δ g + g * δ f + 2 * r ∧
      w398963 S r ^ 2 = w398963 S (q (f * g)) + w398963 S f ^ 2 * w398963 S (q g) + w398963 S g ^ 2 * w398963 S (q f) := by
  obtain ⟨r, hr, e⟩ : ∃ r ∈ S.w579066.valuationSubring, δ (f * g) = f * δ g + g * δ f + 2 * r := by
    obtain ⟨r, hr, e⟩ := w683508 ap f g
    exact ⟨f * g * r, by vr, by linear_combination e⟩
  have h := w735626 ((fr.mul f g).trans_lt (mul_lt_one_of_lt_of_le w652699 (pow_le_one' (mul_le_one' a b) 2)))
  have := w199858 fr a; have := w199858 fr b; have := w199858 fr (mul_mem a b)
  rw [show (δ (f * g) - f * δ g - g * δ f) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [w609534, w016643, w960845, w000152, w139402, w832098, w499298] at h
  exact ⟨r, hr, e, by c2 (w399479 (S := S)), h⟩
theorem w476739 {s t n k : F} (a : g ∈ S.w579066.valuationSubring) (b : t ∈ S.w579066.valuationSubring)
    (c : k ∈ S.w579066.valuationSubring) (hs : s * s = t) (hk : 2 * s * δ s = n + 2 * k) : ∃ r ∈ S.w579066.valuationSubring,
    δ (g * t) = g * n + t * δ g + 2 * r ∧
      w398963 S r ^ 2 = w398963 S (q (g * t)) + w398963 S t ^ 2 * w398963 S (q g) + w398963 S g ^ 2 * w398963 S k ^ 2 := by
  have w232236 : s ∈ S.w579066.valuationSubring := w681868 (by rw [pow_two, hs]; exact b)
  obtain ⟨r, hr, e1, e2⟩ := w318516 ap fr a b
  obtain ⟨r', hr', w694113, w033666⟩ := w318516 ap fr w232236 w232236
  rw [hs] at w694113 w033666
  refine ⟨r + g * (k + r'), by vr, by linear_combination e1 + g * w694113 + g * hk, ?_⟩
  simp (disch := vr) only [w609534, w016643, w960845, w000152, w139402, w832098, w499298]
  c2 (w399479 (S := S)), e2 + w398963 S g ^ 2 * w033666
variable {u θ η s k : Fin 4 → F} (h : w300491 E u θ η S.w579066 1) (hz : S.w579066 (1 ^ 7 * w065886 E u θ) ≤ S.w579066 8)
  (hs : ∀ i, s i * s i = θ i - θ 3 ∧ 2 * s i * δ (s i) = η i - η 3 + 2 * k i ∧ k i ∈ S.w579066.valuationSubring)
  (hH : S.w579066 (v489398 E δ q (v387176 u 0) (v387176 u 1)) < 1 ∧ S.w579066 (v489398 E δ q (v387176 u 1) (v387176 u 2)) < 1)
omit ap fr [CharZero F] in
include h in
theorem v241572 : (∀ i, S.w579066 (v387176 u i) = 1) ∧ ∀ i, i ≠ 3 → S.w579066 (w603763 E u θ i 3) ≤ S.w579066 2 ∧ S.w579066 (w215611 E u i 3) = 1 ∧
    w398963 S (w215611 E u i 3) = w398963 S (θ i - θ 3) := by
  refine ⟨v715385 (by simpa using h.w507285) h.g1 h.g2 (by simp [v387176, h.ne]), fun i hi => ?_⟩
  have a : S.w579066 (w603763 E u θ i 3) ≤ S.w579066 2 := v715385 (P := fun i => S.w579066 (w603763 E u θ i 3) ≤ S.w579066 2) (by simpa using h.v918797)
    h.p1 h.p2 (by simp [w603763, w215611]) i
  have b := w481035 h.two (h.un i 3 hi) a
  exact ⟨a, b, (w625997 b.le (h.un i 3 hi).le).2 (a.trans_lt h.two)⟩
omit ap in
include h in
theorem w765576 {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (H : S.w579066 (v489398 E δ q (v387176 u i) (v387176 u j)) < 1) :
    ∃ r ∈ S.w579066.valuationSubring, w617383 E u θ η δ i * w215611 E u j 3 - w617383 E u θ η δ j * w215611 E u i 3 = 2 * r ∧
      w398963 S r ^ 2 = w398963 S (q (v387176 u i) * (v387176 u i)⁻¹ ^ 2) * w398963 S (θ j - θ 3) ^ 2 +
        w398963 S (q (v387176 u j) * (v387176 u j)⁻¹ ^ 2) * w398963 S (θ i - θ 3) ^ 2 + w398963 S (θ i - θ 3) * w398963 S (θ j - θ 3) := by
  obtain ⟨u1, w780697⟩ := v241572 h
  have a : ∀ i, q (v387176 u i) * (v387176 u i)⁻¹ ^ 2 ∈ S.w579066.valuationSubring := fun i =>
    mul_mem (w199858 fr (u1 i).le) (pow_mem (w786551 (u1 i)) 2)
  have a1 := a i
  have a2 := a j
  have w747348 : w215611 E u i 3 ∈ S.w579066.valuationSubring := (w780697 i hi).2.1.le
  have w583709 : w215611 E u j 3 ∈ S.w579066.valuationSubring := (w780697 j hj).2.1.le
  rw [v489398, h.tow063846.w330596, h.tow063846.w330596, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow] at H
  rw [← (w780697 i hi).2.2, ← (w780697 j hj).2.2]
  generalize q (v387176 u i) * (v387176 u i)⁻¹ ^ 2 = x at *
  generalize q (v387176 u j) * (v387176 u j)⁻¹ ^ 2 = y at *
  have w389807 : w403562 E δ (v387176 u i) (v387176 u j) ∈ S.w579066.valuationSubring := w681868 (by
    exact (congrArg S.w579066 (by ring)).trans_le (S.w579066.map_sub_le H.le
      (show x * w215611 E u j 3 ^ 2 + y * w215611 E u i 3 ^ 2 + w215611 E u i 3 * w215611 E u j 3 ∈ S.w579066.valuationSubring by vr)))
  have H' := w735626 H
  simp (disch := vr) only [w609534, w016643, w960845, w000152, w139402, w832098, w499298] at H'
  refine ⟨_, w389807, ?_, by c2 (w399479 (S := S)), H'⟩
  have := h.tow063846.w586492 i; have := h.tow063846.w586492 j
  simp only [w403562, symbol, w617383, h.tow063846.w349106]
  generalize w866551 E u θ η δ / w902096 E u = ρ
  field_simp; ring
include h hz hs
theorem v867707 : ∃ r ∈ S.w579066.valuationSubring, v387176 u 0 * w829584 E u θ η δ * (w902096 E u)⁻¹ +
    w215611 E u 0 3 * v387176 u 0 * w617383 E u θ η δ 0 + w215611 E u 1 3 * v387176 u 1 * w617383 E u θ η δ 1 + w215611 E u 2 3 * v387176 u 2 * w617383 E u θ η δ 2 = 2 * r ∧
    w398963 S r ^ 2 = w398963 S (v387176 u 0) * w398963 S (θ 0 - θ 3) * (w398963 S (v387176 u 1) * w398963 S (θ 1 - θ 3)) +
      (w398963 S (v387176 u 0) * w398963 S (θ 0 - θ 3) + w398963 S (v387176 u 1) * w398963 S (θ 1 - θ 3)) * (w398963 S (v387176 u 2) * w398963 S (θ 2 - θ 3)) +
      w398963 S (θ 0 - θ 3) ^ 2 * w398963 S (q (v387176 u 0)) + w398963 S (θ 1 - θ 3) ^ 2 * w398963 S (q (v387176 u 1)) +
      w398963 S (θ 2 - θ 3) ^ 2 * w398963 S (q (v387176 u 2)) + w398963 S (v387176 u 0) ^ 2 * w398963 S (k 0) ^ 2 + w398963 S (v387176 u 1) ^ 2 * w398963 S (k 1) ^ 2 +
      w398963 S (v387176 u 2) ^ 2 * w398963 S (k 2) ^ 2 := by
  obtain ⟨u1, w780697⟩ := v241572 h
  have w586492 : v387176 u 0 ∈ S.w579066.valuationSubring := (u1 0).le
  have g1 : v387176 u 1 ∈ S.w579066.valuationSubring := (u1 1).le
  have g2 : v387176 u 2 ∈ S.w579066.valuationSubring := (u1 2).le
  have t0 : θ 0 - θ 3 ∈ S.w579066.valuationSubring := (h.un 0 3 (by decide)).le
  have t1 : θ 1 - θ 3 ∈ S.w579066.valuationSubring := (h.un 1 3 (by decide)).le
  have t2 : θ 2 - θ 3 ∈ S.w579066.valuationSubring := (h.un 2 3 (by decide)).le
  obtain ⟨w575353, _, a0, w277002⟩ := w476739 ap fr w586492 t0 (hs 0).2.2 (hs 0).1 (hs 0).2.1
  obtain ⟨r1, _, a1, w747348⟩ := w476739 ap fr g1 t1 (hs 1).2.2 (hs 1).1 (hs 1).2.1
  obtain ⟨r2, _, a2, w583709⟩ := w476739 ap fr g2 t2 (hs 2).2.2 (hs 2).1 (hs 2).2.1
  obtain ⟨w080042, _, a3, w462446⟩ := w280487 ap fr (mul_mem w586492 t0) (mul_mem g1 t1)
  obtain ⟨w773159, _, w560602, w810668⟩ := w280487 ap fr (add_mem (mul_mem w586492 t0) (mul_mem g1 t1)) (mul_mem g2 t2)
  have p : ∀ i, i ≠ 3 → S.w579066 (v387176 u i * w603763 E u θ i 3) ≤ S.w579066 2 ∧ ∃ r ∈ S.w579066.valuationSubring, δ (v387176 u i * w603763 E u θ i 3) =
      v387176 u i * δ (w603763 E u θ i 3) + w603763 E u θ i 3 * δ (v387176 u i) + 4 * r := fun i hi => by
    have c : S.w579066 (v387176 u i * w603763 E u θ i 3) ≤ S.w579066 2 := by rw [map_mul, u1, one_mul]; exact (w780697 i hi).1
    obtain ⟨r, hr, e⟩ := w683508 ap (v387176 u i) (w603763 E u θ i 3)
    obtain ⟨r', hr', e'⟩ := w377413 c
    exact ⟨c, r' * r, mul_mem hr' hr, by linear_combination e + 2 * r * e'⟩
  obtain ⟨p0, s0, _, c0⟩ := p 0 (by decide)
  obtain ⟨p1, s1, _, c1⟩ := p 1 (by decide)
  obtain ⟨p2, s2, _, w895170⟩ := p 2 (by decide)
  have w042049 := S.w579066.map_add_le p0 p1
  have w182631 := S.w579066.map_add_le w042049 p2
  have w605533 : S.w579066 (v413562 E u) ≤ S.w579066 2 := by simpa using h.w605533
  obtain ⟨w624511, _, w915672⟩ := w664444 ap p0 p1
  obtain ⟨w886459, _, w905775⟩ := w664444 ap w042049 p2
  obtain ⟨w407511, _, w383179⟩ := w648616 ap w182631
  obtain ⟨w215507, _, w550517⟩ := w664444 ap w605533 h.p1
  obtain ⟨w550863, _, w548892⟩ := w208890 ap (S.w579066.map_add_le w605533 h.p1) h.p2
  rw [← h.tow063846.w061671] at w548892
  have w659517 : -(v387176 u 0 * w603763 E u θ 0 3 + v387176 u 1 * w603763 E u θ 1 3 + v387176 u 2 * w603763 E u θ 2 3) =
      v387176 u 0 * (θ 0 - θ 3) + v387176 u 1 * (θ 1 - θ 3) + v387176 u 2 * (θ 2 - θ 3) := by
    simp only [w603763]; linear_combination -h.tow063846.v385814
  rw [← Valuation.map_neg, w659517] at w182631
  rw [w659517] at w383179
  rw [w735626 ((fr.bound _).trans_lt (pow_lt_one₀ zero_le' (w182631.trans_lt h.two) two_ne_zero))] at w810668
  have M0 : w902096 E u ≠ 0 := fun z => by simpa [z] using h.w064955 hz
  refine ⟨2 * (w407511 - w886459 - w624511 - s0 - s1 - s2 - v387176 u 0 * (w215507 + w550863)) - (w575353 + r1 + r2 + w080042 + w773159), by vr, ?_, ?_⟩
  · have e : v387176 u 0 * (δ (v413562 E u) + w398810 E u θ η δ 1 3 - w398810 E u θ η δ 2 3) + v387176 u 1 * w398810 E u θ η δ 1 3 +
        v387176 u 2 * w398810 E u θ η δ 2 3 + w215611 E u 0 3 * δ (v387176 u 0) + w215611 E u 1 3 * δ (v387176 u 1) + w215611 E u 2 3 * δ (v387176 u 2) =
        2 * (2 * (w407511 - w886459 - w624511 - s0 - s1 - s2 - v387176 u 0 * (w215507 + w550863)) - (w575353 + r1 + r2 + w080042 + w773159)) := by
      have o : ∀ i, w215611 E u i 3 = w603763 E u θ i 3 + (θ i - θ 3) := fun i => by rw [w603763]; ring
      simp only [w398810, o]
      linear_combination w383179 - w905775 - w915672 - c0 - c1 - w895170 - v387176 u 0 * (w550517 + w548892 + h.w368920) - (a0 + a1 + a2 + a3 + w560602)
    have w986238 : ∀ i, v387176 u i * w617383 E u θ η δ i = δ (v387176 u i) - w866551 E u θ η δ * (w902096 E u)⁻¹ * w215611 E u i 3 * v387176 u i := fun i => by
      have := h.tow063846.w586492 i
      rw [w617383]; field_simp
    have eL : w902096 E u * (v387176 u 0 * (δ (v413562 E u) + w398810 E u θ η δ 1 3 - w398810 E u θ η δ 2 3) + v387176 u 1 * w398810 E u θ η δ 1 3 +
        v387176 u 2 * w398810 E u θ η δ 2 3) = v387176 u 0 * w829584 E u θ η δ - w866551 E u θ η δ *
        (v387176 u 0 * w215611 E u 0 3 ^ 2 + v387176 u 1 * w215611 E u 1 3 ^ 2 + v387176 u 2 * w215611 E u 2 3 ^ 2) := by
      rw [w829584]
      generalize δ (v413562 E u) = dg
      simp only [w866551, w902096, w059037, v413562, map_add, map_sub]
      linear_combination (w215611 E u 1 3 * w398810 E u θ η δ 2 3 - w215611 E u 2 3 * w398810 E u θ η δ 1 3) * h.tow063846.v073874 +
        (w398810 E u θ η δ 1 3 * E (w215611 E u 2 3) - w398810 E u θ η δ 2 3 * E (w215611 E u 1 3)) * h.tow063846.v385814
    linear_combination e + w215611 E u 0 3 * w986238 0 + w215611 E u 1 3 * w986238 1 + w215611 E u 2 3 * w986238 2 - (w902096 E u)⁻¹ * eL +
      (v387176 u 0 * (δ (v413562 E u) + w398810 E u θ η δ 1 3 - w398810 E u θ η δ 2 3) + v387176 u 1 * w398810 E u θ η δ 1 3 +
        v387176 u 2 * w398810 E u θ η δ 2 3) * mul_inv_cancel₀ M0
  · generalize θ 0 - θ 3 = x0, θ 1 - θ 3 = x1, θ 2 - θ 3 = w838305 at *
    simp (disch := vr) only [w609534, w016643, w960845, w000152, w139402, w832098, w499298] at w462446 w810668 ⊢
    c2 (w399479 (S := S)), w277002 + w747348 + w583709 + w462446 + w810668
omit ap fr hz hs [CharZero F] in
theorem v532100 : ∃ z, w398963 S (θ 0 - θ 3) = w398963 S (θ 1 - θ 3) + w398963 S (θ 2 - θ 3) ∧
    ∀ i, i ≠ 3 → w398963 S (θ i - θ 3) ≠ 0 ∧ w398963 S (v387176 u i) = 1 + w398963 S (θ i - θ 3) * z := by
  obtain ⟨u1, w780697⟩ := v241572 h
  have two := w399479 (S := S)
  have n : ∀ i, i ≠ 3 → w398963 S (θ i - θ 3) ≠ 0 := fun i hi z => ((w360410 (h.un i 3 hi).le).1 z).ne (h.un i 3 hi)
  have w586492 : v387176 u 0 ∈ S.w579066.valuationSubring := (u1 0).le
  have g1 : v387176 u 1 ∈ S.w579066.valuationSubring := (u1 1).le
  have g2 : v387176 u 2 ∈ S.w579066.valuationSubring := (u1 2).le
  have w012489 : w215611 E u 0 3 ∈ S.w579066.valuationSubring := (w780697 0 (by decide)).2.1.le
  have w802905 : w215611 E u 1 3 ∈ S.w579066.valuationSubring := h.v799560.le
  have w538570 : w215611 E u 2 3 ∈ S.w579066.valuationSubring := h.w747348.le
  have a0 := congrArg (w398963 S) h.tow063846.w575353
  have a1 := congrArg (w398963 S) h.tow063846.v385814
  have a2 := w332196 (h.un 1 3 (by decide)).le (h.un 2 3 (by decide)).le
  rw [show θ 1 - θ 3 - (θ 2 - θ 3) = θ 0 - θ 3 by linear_combination -h.w456816] at a2
  simp (disch := vr) only [w609534, w016643, w960845, w000152, w139402, w832098, w499298] at a0 a1
  rw [(w780697 0 (by decide)).2.2, (w780697 1 (by decide)).2.2, (w780697 2 (by decide)).2.2] at a1
  obtain ⟨z, hz⟩ : ∃ z, w398963 S (v387176 u 1) = 1 + w398963 S (θ 1 - θ 3) * z :=
    ⟨(w398963 S (v387176 u 1) - 1) / w398963 S (θ 1 - θ 3), by rw [mul_div_cancel₀ _ (n 1 (by decide))]; ring⟩
  have e2 : w398963 S (v387176 u 2) = 1 + w398963 S (θ 2 - θ 3) * z := mul_left_cancel₀ (n 1 (by decide)) (by
    c2 two, a1 + w398963 S (v387176 u 0) * a2 + (w398963 S (θ 1 - θ 3) + w398963 S (θ 2 - θ 3)) * a0 + w398963 S (θ 2 - θ 3) * hz)
  exact ⟨z, by c2 two, a2, fun i hi => ⟨n i hi, v715385 (P := fun i => i ≠ 3 → w398963 S (v387176 u i) = 1 + w398963 S (θ i - θ 3) * z)
    (fun _ => by c2 two, a0 + hz + e2 + z * a2) (fun _ => hz) (fun _ => e2) (fun c => (c rfl).elim) i hi⟩⟩
include hH
theorem w836529 {y : F} {z : w533961 S} (e0 : w398963 S (θ 0 - θ 3) = w398963 S (θ 1 - θ 3) + w398963 S (θ 2 - θ 3))
    (w337609 : ∀ i, i ≠ 3 → w398963 S (θ i - θ 3) ≠ 0 ∧ w398963 S (v387176 u i) = 1 + w398963 S (θ i - θ 3) * z)
    (h2 : 2 * y ∈ S.w579066.valuationSubring) (hL : w829584 E u θ η δ * y ∈ S.w579066.valuationSubring)
    (hA : w617383 E u θ η δ 1 * y ∈ S.w579066.valuationSubring) :
    (w398963 S (θ 1 - θ 3) * w398963 S (v387176 u 0) * w398963 S (w829584 E u θ η δ * y) * w398963 S (w902096 E u)⁻¹) ^ 2 =
      z ^ 2 * ((w398963 S (θ 0 - θ 3) * w398963 S (θ 1 - θ 3) * w398963 S (θ 2 - θ 3)) ^ 2 *
        (w398963 S (w617383 E u θ η δ 1 * y) ^ 2 + w398963 S (2 * y) ^ 2 * w398963 S (q (v387176 u 1) * (v387176 u 1)⁻¹ ^ 2))) +
      (w398963 S (2 * y) * w398963 S (θ 1 - θ 3)) ^ 2 * (w398963 S (θ 0 - θ 3) * w398963 S (θ 1 - θ 3) * w398963 S (θ 2 - θ 3) *
        (z + w398963 S (θ 1 - θ 3) * z ^ 2) + (w398963 S (k 0) * w398963 S (v387176 u 0) + w398963 S (k 1) * w398963 S (v387176 u 1) +
          w398963 S (k 2) * w398963 S (v387176 u 2)) ^ 2) := by
  obtain ⟨u1, w780697⟩ := v241572 h
  obtain ⟨r, _, a, b⟩ := v867707 ap fr h hz hs
  obtain ⟨r1, _, a1, w747348⟩ := w765576 (η := η) fr h (by decide) (by decide) hH.1
  obtain ⟨r2, _, a2, w583709⟩ := w765576 (η := η) fr h (by decide) (by decide) hH.2
  have eq : ∀ i, w398963 S (q (v387176 u i)) = w398963 S (v387176 u i) ^ 2 * w398963 S (q (v387176 u i) * (v387176 u i)⁻¹ ^ 2) := fun i => by
    have := h.tow063846.w586492 i
    rw [← w000152 (u1 i).le, ← w960845 (pow_mem (u1 i).le 2) (mul_mem (w199858 fr (u1 i).le) (pow_mem (w786551 (u1 i)) 2))]
    congr 1; field_simp
  have w586492 : v387176 u 0 ∈ S.w579066.valuationSubring := (u1 0).le
  have g1 : v387176 u 1 ∈ S.w579066.valuationSubring := (u1 1).le
  have g2 : v387176 u 2 ∈ S.w579066.valuationSubring := (u1 2).le
  have w012489 : w215611 E u 0 3 ∈ S.w579066.valuationSubring := (w780697 0 (by decide)).2.1.le
  have w802905 : w215611 E u 1 3 ∈ S.w579066.valuationSubring := h.v799560.le
  have w538570 : w215611 E u 2 3 ∈ S.w579066.valuationSubring := h.w747348.le
  have w958869 := w786551 (h.w064955 hz)
  have c := congrArg (w398963 S) (show w215611 E u 1 3 * v387176 u 0 * (w829584 E u θ η δ * y) * (w902096 E u)⁻¹ =
    2 * y * (w215611 E u 1 3 * r - w215611 E u 0 3 * v387176 u 0 * r1 + w215611 E u 2 3 * v387176 u 2 * r2) - w617383 E u θ η δ 1 * y *
      (w215611 E u 0 3 ^ 2 * v387176 u 0 + w215611 E u 1 3 ^ 2 * v387176 u 1 + w215611 E u 2 3 ^ 2 * v387176 u 2) by
    linear_combination y * (w215611 E u 1 3 * a - w215611 E u 0 3 * v387176 u 0 * a1 + w215611 E u 2 3 * v387176 u 2 * a2))
  generalize 2 * y = x1, w829584 E u θ η δ * y = w838305, w617383 E u θ η δ 1 * y = w862646 at *
  simp (disch := vr) only [w609534, w016643, w960845, w000152, w139402, w832098, w499298] at c
  rw [(w780697 0 (by decide)).2.2, (w780697 1 (by decide)).2.2, (w780697 2 (by decide)).2.2] at c
  rw [eq, eq, eq] at b
  rw [c]
  rw [(w337609 0 (by decide)).2, (w337609 1 (by decide)).2, (w337609 2 (by decide)).2, e0] at *
  generalize w398963 S (θ 1 - θ 3) = t1, w398963 S (θ 2 - θ 3) = t2 at *
  c2 (w399479 (S := S)), w398963 S x1 ^ 2 * (t1 ^ 2 * b + ((t1 + t2) * (1 + (t1 + t2) * z)) ^ 2 * w747348 + (t2 * (1 + t2 * z)) ^ 2 * w583709)

end w439130.w165290
