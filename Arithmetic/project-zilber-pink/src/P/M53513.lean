import P.M18539

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w826909

variable {A : v166225} {k : ℕ}

open Classical in
def w481695 (E : A.B.w494126 k) (π : A.w682678) : ℝ :=
  if h : ∃ E' : w904492.v999155 (A.A₀.res π.1).M k, E.w540751 π E' then
    ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (h.choose.w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1)))
  else 0

def v422919 (E : A.B.w494126 k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.w546686 P (w982506.v388986 (w982506.co E.w858857 E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).w530411 (w982506.lam E.z E.R))).toReal

def w369712 (E : A.B.w494126 k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.w492462), v422919 E P j

theorem w346928 (E : A.B.w494126 k) (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w091630 (E : A.B.w494126 k) {π : A.w682678} (h : ∃ E' : w904492.v999155 (A.A₀.res π.1).M k, E.w540751 π E') :
    w481695 E π = ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (h.choose.w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1))) := by
  rw [w481695, dif_pos h]

theorem w627281 (length : w514021.w600056) (E : A.B.w494126 k) (π : A.w682678) : 0 ≤ w481695 E π := by
  by_cases h : ∃ E' : w904492.v999155 (A.A₀.res π.1).M k, E.w540751 π E'
  · rw [w091630 E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [w481695, dif_neg h]

theorem w548660 (E : A.B.w494126 k) (P : Nat.Primes) : 0 ≤ w369712 E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem w450446 (length : w514021.w600056) (E : A.B.w494126 k) (P : Nat.Primes)
    (s : Finset (A.v129527 →+* v608917 P)) : ∑ τ ∈ s, w481695 E ⟨P, τ⟩ ≤ A.dim * w369712 E P := by
  classical
  set t := s.filter fun τ => ∃ E' : w904492.v999155 (A.A₀.res P).M k, E.w540751 ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, w481695 E ⟨P, τ⟩ = ∑ τ ∈ t, w481695 E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ w713276 => ?_).symm
    by_contra h
    exact w713276 (by rw [w481695, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, w242663⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.w943592) (w548660 E P)
  have h₀ := (Finset.mem_filter.1 w242663).2
  let E' : (A.v129527 →+* v608917 P) → w904492.v999155 (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : w904492.v999155 (A.A₀.res P).M k, E.w540751 ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.w540751 ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have w038678 : ∀ τ ∈ t, w481695 E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 ((E' τ).w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [w091630 E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl w038678, Finset.sum_comm, w369712, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

theorem w024210 (w868153 : w514021.w359073) (E : A.B.w494126 k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, w369712 E P * Real.log (P : ℕ) ≤
      2 * E.w492462 * (∑ v, A.D (E.z v) + 90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := by
  rcases Nat.eq_zero_or_pos E.w492462 with h0 | hpos
  · simp [w369712, h0]
  have w038678 : ∀ j ∈ Finset.range (2 * E.w492462), ∑ P ∈ t, Real.log (P : ℕ) * v422919 E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.w492462 + 1 := by have := Finset.mem_range.1 hj; omega
    have low := w868153 A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (w346928 E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold v422919
    linarith
  calc ∑ P ∈ t, w369712 E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.w492462), ∑ P ∈ t, Real.log (P : ℕ) * v422919 E P j := by
        simp only [w369712, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.w492462), (∑ v, A.D (E.z v) + 90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) :=
        Finset.sum_le_sum w038678
    _ = 2 * E.w492462 * (∑ v, A.D (E.z v) + 90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem w845736 {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) : C.E.w492462 = k * R := by
  simp [v999155.w492462, C.range]

theorem w124975 {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) (π : A.w682678)
    (E' : w904492.v999155 (A.A₀.res π.1).M k) (hE : C.E.w540751 π E') (s : A.v129527)
    (unit : ∀ v, IsUnit (π.2 s - (N v : v608917 π.1))) : E'.w932892 (Pair.v163401 π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [v999155.v957874, hE.1 v, C.w858857 v, w353126.v272779, Pair.v163401, sub_eq_add_neg] using hu

end w826909

open w826909 in
theorem w063633 (data : w514021.w705835) (length : w514021.w600056) (fiber : w514021.w273078)
    (w822533 : w514021.w647684) (w868153 : w514021.w359073) : w826909 := by
  intro A k R H N z C
  have rr : (C.E.w492462 : ℝ) = k * R := by exact_mod_cast w845736 C
  refine ⟨w481695 C.E, w369712 C.E, ⟨w627281 length C.E, w450446 length C.E⟩,
    ⟨w548660 C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (w024210 w868153 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.w501155
    simp only [hz, C.w634693, rr, w993491]
    have w595371 : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := w124975 C P hex.choose hex.choose_spec s unit
    rw [w822533 A C P hex.choose s hex.choose_spec inj off, w091630 C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end w439130.w906888.v602443
