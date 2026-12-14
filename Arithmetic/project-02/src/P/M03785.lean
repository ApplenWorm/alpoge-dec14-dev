import P.M15797

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379.w017126
open HahnSeries (single)

variable {R : Type} [CommRing R]

def w882080 (b M : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  ∑ w ∈ Finset.range (M + 1), single ((w : ℤ) - b) (if w = 0 then 1 else c w)

open Classical in
def w718767 (hF : w411010) (a b : ℕ) (y u : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  if h : 0 < a ∧ 0 < b ∧ a.Coprime b ∧ w371391 a y ∧ w371391 b u then
    (hF R a b y u h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

open Classical in
def w748318 (hF : w411010) (hP : w679426) (a b : ℕ) (ta : R) (y u : R⸨X⸩) : R⸨X⸩ :=
  if h : 0 < a ∧ 0 < b ∧ (a : R) * ta = 1 ∧ w371391 a y ∧ w723258 a b (w718767 hF a b y u) then
    (hP R a b ta y (w718767 hF a b y u) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

def w665335 (g : ℕ) (t : R) (a : ℕ) : R := ((small g / a : ℕ) : R) * t

section Construction
variable (hF : w411010) (hP : w679426) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R)

def v113546 : ℕ → R⸨X⸩
  | 0 => single (-(2 * g : ℕ) : ℤ) 1
  | k + 1 => w748318 hF hP (2 * g + k) (2 * g + k + 1) (w665335 g t (2 * g + k)) (v113546 k)
      (w882080 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))

def w197366 (h : ℕ) : R⸨X⸩ :=
  w748318 hF hP (2 * g) (2 * g + 1) (w665335 g t (2 * g)) (v113546 hF hP g t x 0)
    (w882080 (2 * g + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1)))

def v929462 (j : ℕ) : R⸨X⸩ :=
  if j = 0 then 1 else if j ∈ S then 0 else if j < 2 * g then w197366 hF hP g t x j - v113546 hF hP g t x 1
    else v113546 hF hP g t x (j - 2 * g)

end Construction

def w617960 (g : ℕ) (b : ℕ → R⸨X⸩) (j : ℕ) : R⸨X⸩ :=
  if g = 0 ∨ j ≤ 4 * g + 1 then b j else
    b (2 * g) * w617960 g b (j - 2 * g) -
      ∑ l : Fin j, (b (2 * g) * w617960 g b (j - 2 * g)).coeff (-(l : ℤ)) • w617960 g b l
termination_by j
decreasing_by all_goals omega

section Basic

theorem w618027 (b M : ℕ) (c : ℕ → R) : w371391 b (w882080 b M c) := by
  have key : ∀ n : ℤ, (w882080 b M c).coeff n = ∑ w ∈ Finset.range (M + 1),
      if n = (w : ℤ) - b then (if w = 0 then 1 else c w) else 0 := fun n => by
    unfold w882080
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : n = (w : ℤ) - b
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact HahnSeries.coeff_single_of_ne h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [key, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw
      simp only [show ¬(-(b : ℤ) = (w : ℤ) - b) by omega, ↓reduceIte]
    · simp
  · rw [key]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [show ¬(n = (w : ℤ) - b) by omega, ↓reduceIte]

theorem w165456 (b M : ℕ) (c : ℕ → R) {w : ℕ} (hw : 1 ≤ w) (w777156 : w ≤ M) :
    (w882080 b M c).coeff ((w : ℤ) - b) = c w := by
  unfold w882080
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single w]
  · rw [HahnSeries.coeff_single_same]
    simp only [show w ≠ 0 by omega, ↓reduceIte]
  · intro w' _ hw'
    exact HahnSeries.coeff_single_of_ne (by omega)
  · intro hw'
    exact absurd (Finset.mem_range.2 (by omega)) hw'

theorem w336281 (hF : w411010) {a b : ℕ} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hy : w371391 a y) (hu : w371391 b u) : w331596 a b y u (w718767 hF a b y u) := by
  unfold w718767
  split
  · exact (hF R a b y u ha hb hab hy hu).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, hab, hy, hu⟩ hn

theorem w118312 (hF : w411010) (hP : w679426) {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : w371391 a y) (hu : w371391 b u) :
    w371391 b (w748318 hF hP a b ta y u) ∧ w707149 a b y (w748318 hF hP a b ta y u) (w718767 hF a b y u) := by
  have hs := (w336281 hF ha hb hab hy hu).1
  unfold w748318
  split
  · exact (hP R a b ta y (w718767 hF a b y u) ha hb ht hy hs).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, ht, hy, hs⟩ hn

theorem w621145 {g a : ℕ} {t : R} (ht : small g * t = 1) (ha : 0 < a) (ha' : a ≤ 4 * g + 2) :
    (a : R) * w665335 g t a = 1 := by
  have hdvd : a ∣ small g := Nat.dvd_factorial ha
    (ha'.trans (Nat.le_self_pow (by norm_num) _))
  unfold w665335
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact ht

theorem w608243 (hF : w411010) (hP : w679426) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g + 1) : w371391 (2 * g + k) (v113546 hF hP g t x k) := by
  induction k with
  | zero =>
    refine ⟨?_, fun n hn => ?_⟩
    · simp [v113546, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne (by push_cast at hn ⊢; omega)
  | succ k ih =>
    exact (w118312 hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
      (w621145 ht (by omega) (by omega)) (ih (by omega)) (w618027 _ _ _)).1

theorem w855458 (hF : w411010) (hP : w679426) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g) :
    w707149 (2 * g + k) (2 * g + k + 1) (v113546 hF hP g t x k) (v113546 hF hP g t x (k + 1))
      (w718767 hF (2 * g + k) (2 * g + k + 1) (v113546 hF hP g t x k)
        (w882080 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))) := by
  exact (w118312 hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
    (w621145 ht (by omega) (by omega)) (w608243 hF hP x hg ht (by omega))
    (w618027 _ _ _)).2

theorem w400133 {g j : ℕ} (b : ℕ → R⸨X⸩) (hj : j ≤ 4 * g + 1) : w617960 g b j = b j := by
  rw [w617960]
  simp only [show g = 0 ∨ j ≤ 4 * g + 1 from Or.inr hj, ↓reduceIte]

theorem w357057 {g j : ℕ} (b : ℕ → R⸨X⸩) (hg : 0 < g) (hj : 4 * g + 1 < j) :
    w617960 g b j = b (2 * g) * w617960 g b (j - 2 * g) - ∑ l ∈ Finset.range j,
      (b (2 * g) * w617960 g b (j - 2 * g)).coeff (-(l : ℤ)) • w617960 g b l := by
  rw [w617960]
  simp only [show ¬(g = 0 ∨ j ≤ 4 * g + 1) by omega, ↓reduceIte]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l => (b (2 * g) * w617960 g b (j - 2 * g)).coeff (-(l : ℤ)) •
    w617960 g b l) j

end Basic

end w439130.w705092.w541206.v228379.w017126
