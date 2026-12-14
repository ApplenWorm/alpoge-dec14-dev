import P.M99433
import P.M24585

namespace w403962.w683092
open w357961 w357961.w075803 w357961.w560388 w903466 w919496

theorem w223009 : w078217 := by
  intro A d U U' hU hU'
  have h := d.v281426 hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (v746865.w842092 hU hU')
  have hi := d.nonpos _ (v746865.w067405 hU hU')
  have h0 : 0 ≤ w945147 A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold w945147 at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem w684095 : w157953 := by
  intro A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨w354588, ha⟩ := hx
    refine ⟨w354588, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨w961203, w738747⟩ := ih hx.1
    obtain ⟨wz, w833574⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := w223009 A d _ _ w961203 wz
    refine ⟨v746865.w842092 w961203 wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((w761861 y + w761861 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨w961203, w738747⟩ := ih hx.1
    obtain ⟨wz, w833574⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := w223009 A d _ _ w961203 wz
    refine ⟨v746865.w067405 w961203 wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((w761861 y + w761861 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem w377493 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)

private theorem w157085 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) : η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (w377493 P) h.le hη.le (Real.log_natCast_nonneg _)

theorem w585814 : w035039 := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => w157085 hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)

theorem w111468 : w633901 := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (w157085 hη P hP)
  obtain ⟨B, -, hB, hP⟩ := w585814 hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P w982678 => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) w982678) h⟩

private theorem w091668 {α : Type} {q : α → Prop} : ∀ {x : w689164 α}, x.v783589 q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => w091668 (x := x) h.1
  | .inf x _, h => w091668 (x := x) h.1

private theorem w059516 (A : v746865) (d : v622112 A) {α : Type} (f : α → A.M.Sub Unit)
    (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (y z : w689164 α)
    (hy : y.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a)))
    (hz : z.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a)))
    (hN : ((w761861 y + w761861 z : ℕ) : ℝ) ≤ N)
    (ihy : (w761861 y : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((w761861 y : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → w180108 A P f y ≤ ((w761861 y : ℝ) - 1) * η)
    (ihz : (w761861 z : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((w761861 z : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → w180108 A P f z ≤ ((w761861 z : ℝ) - 1) * η) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        (((w761861 y + w761861 z : ℕ) : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → w180108 A P f y + w180108 A P f z +
        A.w640768 P (y.eval f) (z.eval f) ≤ (((w761861 y + w761861 z : ℕ) : ℝ) - 1) * η := by
  push_cast at hN ⊢
  have ny : (0 : ℝ) ≤ w761861 y := Nat.cast_nonneg _
  have nz : (0 : ℝ) ≤ w761861 z := Nat.cast_nonneg _
  obtain ⟨w067672, w349350, hy'⟩ := ihy (by linarith)
  obtain ⟨w654880, w670538, hz'⟩ := ihz (by linarith)
  obtain ⟨w961203, w738747⟩ := w684095 A d α f D y hy
  obtain ⟨wz, w833574⟩ := w684095 A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := w223009 A d _ _ w961203 wz
  have w393929 := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨w017481, w020163, ho⟩ := w111468 (fun P => A.w640768 P (y.eval f) (z.eval f))
    (4 + N * (D + 4)) η (fun P => ENNReal.toReal_nonneg) (w927660.w249673 d w961203 wz)
    (by unfold w945147 at hi; linarith) hη
  refine ⟨w067672 ∪ w654880 ∪ w017481, ?_, fun P hP => ?_⟩
  · have hc : ((w067672 ∪ w654880 ∪ w017481).card : ℝ) ≤ w067672.card + w654880.card + w017481.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]

private theorem w499269 (A : v746865) (d : v622112 A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : w689164 α)
    (hx : x.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a))) (hN : (w761861 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((w761861 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → w180108 A P f x ≤ ((w761861 x : ℝ) - 1) * η := by
  induction x with
  | atom a => exact ⟨∅, by simp [w761861], fun P _ => by simp [w761861, w180108]⟩
  | sup y z ih ih' =>
    exact w059516 A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact w059516 A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)

theorem w169732 : w747911 := by
  intro A d α f D η x hx hη
  obtain ⟨a, w354588, ha⟩ := w091668 hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ w354588]
  obtain ⟨B, hB, hP⟩ :=
    w499269 A d f D η _ hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ w761861 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (w761861 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end w403962.w683092
