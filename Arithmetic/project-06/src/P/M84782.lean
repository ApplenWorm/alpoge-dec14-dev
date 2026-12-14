module
public import P.M48385
public import P.M36473

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem w885082 (hx : w903725 k x) (h : F) :
    h = ∑ i : Fin p, w964422 p x h i ^ p * x ^ (i : ℕ) := by
  have hu := w892709 p hx h
  rw [w964422, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem w829204 {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have w802658 : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [w523590 k F] [CharP F p] in
private theorem w557771 (P : v921748 k F) {u : F} (hu : P.v121985 u = 1) (c : Fin p → F) {g : F}
    (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.v121985 g ≤ p * P.v121985 (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [v921748.v121985] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have w759498 : ∀ i, c i ≠ 0 → P.v121985 (a i) = p * P.v121985 (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.v232594 (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.w674486, P.w674486, hu, mul_one]
  have w914958 : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (map_ne_zero _).2 (w914958 j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have w713276 : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => w713276 ?_
    have e' : P.v121985 (a i) = P.v121985 (a i₀) := by rw [v921748.v121985, v921748.v121985, e]
    rw [w759498 i hci, w759498 i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.v121985 (c i₀) - P.v121985 (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.v121985 (c i₀) - P.v121985 (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.v121985 (c i₀) - P.v121985 (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.v121985 (c i₀) - P.v121985 (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (map_ne_zero _).2 hi₀ hg'.symm
  rw [P.w719894 (w914958 j hj), P.w719894 hi₀, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  have : P.v121985 g = P.v121985 (a i₀) := by rw [v921748.v121985, v921748.v121985, hg']
  rw [this, ← w759498 j hj]
  exact hle

private theorem w088142 (P : v921748 k F) {g : F} (hc : w413698 p P.u g ≠ 0) :
    P.v121985 g ≤ p * P.v121985 (w413698 p P.u g) + (p - 1 : ℕ) :=
  w557771 p P P.w622521.2.1 _ (w885082 p (w847504 P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

theorem w941509 (hx : w903725 k x) (P : v921748 k F) {h : F} (hh : h ≠ 0)
    (hc : w413698 p x h ≠ 0) :
    (P.v121985 h + w084503 k x P) / (p : ℤ) ≤ P.v121985 (w413698 p x h) + w084503 k x P := by
  have hu := w847504 (k := k) P
  have hd : w093574 k P.u x ≠ 0 := (w646193 hu).1 hx
  have w879032 := w132332 p hu hx h
  have hc' : w413698 p P.u (h * w093574 k P.u x) ≠ 0 := by
    rw [w879032]
    exact mul_ne_zero hc hd
  have key := w088142 p P hc'
  rw [w879032, P.v232594 hc hd, P.v232594 hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [w084503, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem w689353 (P : v921748 k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    v711957 k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, v711957 k P.u P (f i) := by
  classical
  have hu := w847504 (k := k) P
  refine Finset.induction_on s (by simpa using w544606 hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, w484795 hu P, ih, Finset.sum_insert ha]

private theorem w475961 (P : v921748 k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ) {r : F}
    (hr : P.1 r ≤ 1) :
    v711957 k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := w847504 (k := k) P
  rw [w484795 hu P, w689353 P,
    w694222 hu P (by rwa [w853243 hu, mul_one]), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w544606 hu P, w092040]

private theorem w030700 (P : v921748 k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, w840286⟩ := w624270 P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, w840286]
    ring

private theorem w313485 (P : v921748 k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.w622521.2.2
  have hf : P.1 (c * P.u ^ (-P.v121985 c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.w866371, P.v232594 hc (pow_ne_zero _ u0), ← zpow_natCast, P.w674486,
      P.w622521.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := w030700 P hf (-P.v121985 c).toNat
  refine ⟨(-P.v121985 c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.v121985 c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.v121985 c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem w987547 (P : v921748 k F) (c : F) {i : ℕ} (hi : i < p) :
    v711957 k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then v711957 k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := w313485 P c
  have u0 := P.w622521.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.w866371 _).1 (by rw [P.w622521.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have w354342 : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [w354342, w475961 P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    w475961 P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := w829204 p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((w829204 p hi).1 h).2, mul_zero]

private theorem w576783 (P : v921748 k F) (g : F) :
    v711957 k P.u P (w413698 p P.u g) ^ p = v711957 k P.u P g := by
  have hu := w847504 (k := k) P
  have e := w885082 p hu g
  conv_rhs => rw [e]
  rw [w689353 P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [w987547 p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [w987547 p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem w782417 (hx : w903725 k x) (P : v921748 k F) (h : F) :
    v711957 k x P (w413698 p x h) ^ p = v711957 k x P h := by
  have hu := w847504 (k := k) P
  have w547274 : ∀ y, v711957 k P.u P y = w460630 P y := fun y => by
    rw [v711957, w853243 hu, mul_one]
  have := w576783 p P (h * w093574 k P.u x)
  rw [w132332 p hu hx h, w547274, w547274] at this
  exact this

end w655421
