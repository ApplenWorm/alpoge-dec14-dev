module
public import P.M43053

@[expose] public section

open scoped BigOperators

namespace w439130.w966260.w249689

def w060813 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ := ∏ l, (t l).den

def w177753 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

def w816834 {ι : Type} (t : ι → ℚ) (l : ι) : ℕ := max (t l).num.natAbs (t l).den

theorem w040703 {ι : Type} (t : ι → ℚ) (l : ι) :
    Real.log (w816834 t l : ℝ) = Height.logHeight₁ (t l) :=
  (Rat.logHeight₁_eq_log_max (t l)).symm

theorem w152301 (a : ℤ) (P : ℕ) (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    v023688 a ≤ Real.log (P : ℝ) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hP' ha)

theorem w431873 {ι : Type} [Fintype ι] (t : ι → ℚ) (B : ℝ)
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log ((∏ l, w816834 t l : ℕ) : ℝ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (w816834 t l : ℝ) ≠ 0 := fun l => by
    have : 1 ≤ w816834 t l := le_trans (t l).den_pos (le_max_right _ _)
    positivity
  push_cast
  rw [Real.log_prod (fun l _ => hpos l)]
  calc ∑ l, Real.log (w816834 t l : ℝ) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ => (w040703 t l).le.trans (hB l)
    _ = Fintype.card ι * B := by simp

theorem w634846 {ι : Type} [Fintype ι] (t : ι → ℚ) : 1 ≤ ∏ l, w816834 t l :=
  Finset.one_le_prod' fun l _ => le_trans (t l).den_pos (le_max_right _ _)

theorem w448019 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (w177753 t l : ℚ) = (w060813 t : ℤ) * t l := by
  rw [w177753, w060813]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  rw [← Rat.mul_den_eq_num (t l)]
  ring

theorem w178801 (q : ℕ) (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  haveI := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := by
    intro hn
    have h1 : q ∣ r.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h
    rw [r.reduced] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have h0 : padicValInt q r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
  have h3 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, h0]
  omega

theorem w317629 : w008488 := by
  intro ι _ t B hB _
  classical
  refine ⟨(w060813 t : ℤ), w177753 t, ?_, fun l => w448019 t l, ?_, fun l => ?_, ?_⟩
  · have : 0 < w060813 t := Finset.prod_pos fun l _ => (t l).den_pos
    exact_mod_cast this
  · refine (w152301 _ _ (w634846 t) ?_).trans (w431873 t B hB)
    rw [Int.natAbs_natCast, w060813]
    exact Finset.prod_le_prod' fun l _ => le_max_right _ _
  · refine (w152301 _ _ (w634846 t) ?_).trans (w431873 t B hB)
    rw [w177753, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod' fun l' _ => le_max_right _ _)
  · intro q hq w573381 w157548
    have w662915 : q ∣ w060813 t := by exact_mod_cast w157548
    rw [w060813] at w662915
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp w662915
    exact absurd (w573381 l) (not_le.mpr (w178801 q hq (t l) hl))

end w439130.w966260.w249689
