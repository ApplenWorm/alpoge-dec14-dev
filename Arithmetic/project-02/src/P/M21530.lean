import P.M12227

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w582614

theorem w811178 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ v232916 t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold v232916 at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem v187697 {A : v166225} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) {s : A.v129527}
    (hs : ∀ v, s ≠ N v) : C.E.w932892 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.v957874 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [w904492.v999155.v957874, C.E.cast v, C.w858857 v, w837720, w353126.v272779, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem w844267 (step : w514021.w511547) (zero : w514021.w065523) {A : v166225} {k : ℕ} (E : A.B.w494126 k)
    (s : A.v129527) (hp : E.w932892 ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.v957260 ((E.w915440 (j + 1)).map (w781849 ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (w514021.w903616 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem w877953 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end w582614

open w582614 in
theorem w062323 : w514021.w098432 → w514021.w504114 → w514021.w065523 → w514021.w511547 →
    w514021.w622358 → w514021.w359073 → w582614 := by
  intro fiber sum zero step taylor w868153 A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := v187697 C hs
  have hR : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]
  have hx : (C.E.w492462 : ℝ) = k * R := by exact_mod_cast hR
  rw [v166225.w569116.v892529, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.w285291 (C.w501155 v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.w492462 with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, w993491, hk]
    simpa using hD
  · have w274198 := w844267 step zero C.E s hp (2 * C.E.w492462)
    have hw : A.B.tow058570.v968609 (C.E.w915440 (2 * C.E.w492462)) :=
      (C.E.w686196 (fun v => (C.E.fin v).2) (2 * C.E.w492462) (2 * C.E.w492462)).2
    have w786356 := taylor A s (2 * C.E.w492462) (C.E.w915440 (2 * C.E.w492462)) hw
    have w656176 := w868153 A C.E (2 * C.E.w492462) ∅ h1 (by omega)
    simp only [C.w501155, C.w634693, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at w656176
    unfold w514021.w903616 at w274198
    push_cast at w274198 w786356 w656176
    rw [hx] at w274198 w786356 w656176
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra w713276
      rw [not_nonempty_iff] at w713276
      simp [w904492.v999155.w492462] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (w811178 (C.E.one v)).trans (C.w634693 ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have w667311 := Real.log_two_gt_d9
    have w463900 := w877953 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold w993491
    nlinarith

end w439130.w906888.v602443
