import P.M88464

set_option autoImplicit false
noncomputable section
namespace w258468.w705288.C
open IntermediateField Set Module Submodule Filter w803620
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w066715 (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (U : Submodule k K) (i : ℕ) : span F (U : Set K) ^ i = span F ((U ^ i :) : Set K) := by
  rw [span_pow, pow_eq_span_pow_set U, span_span_of_tower]
theorem v113546 [CharZero k] (w075181 : w230998) {n : ℕ} {U : Submodule k K} {τ : ℕ → ℝ} {c : ℝ} (c0 : 0 ≤ c) (t0 : ∀ d, 0 < τ d) (w464246 : Antitone τ)
    (h : ∀ (F : IntermediateField k K) (d j N : ℕ), v775441 F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j)
    (w279451 : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K], ∀ d ≤ n, v775441 F K → Algebra.trdeg F K = (d : ℕ) → 0 < d →
      ∃ F' : IntermediateField F K, F' ≠ ⊥ ∧ v775441 F' K ∧ ∃ j > 0, ∃ r ≥ (0 : ℝ), (∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j ∣ i →
        (v857391 F ((U ^ i :) : Set K) : ℝ) ≤ (r * i + 1) ^ q * v857391 E ((U ^ i :) : Set K)) ∧ ∃ J > 0, ∃ N > 0, Box F F' ((span F (U : Set K) ^ J :) : Set K) N ∧ r * J ≤ c * N)
    (d : ℕ) (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (w807418 : d ≤ n) (g : v775441 F K) (e : Algebra.trdeg F K = d) (j J N : ℕ) (ρ : ℝ) (w271445 : 0 < j)
    (w314287 : 0 < N) (w873201 : 0 ≤ ρ) (b : Box k F ((U ^ J :) : Set K) N) (l : ρ * J ≤ (n - d) * c * N)
    (a0 : ∀ i > 0, j ∣ i → (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico d n, (n * c * i / τ x + 1)) * v857391 F ((U ^ i :) : Set K))
    (a1 : J ≠ 0 → ∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j ∣ i →
      (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico d n, (n * c * i / τ x + 1)) * ((ρ * i + 1) ^ q * v857391 E ((U ^ i :) : Set K))) :
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ x ∈ Finset.range n, (n * c * i / τ x + 1) := by
  have p0 : ∀ (s : Finset ℕ) (i : ℕ), 0 ≤ ∏ x ∈ s, (n * c * i / τ x + 1) := fun s i => Finset.prod_nonneg fun x _ => by have := t0 x; positivity
  induction d using Nat.strong_induction_on generalizing F j J N ρ with
  | _ d ih =>
  rcases d.eq_zero_or_pos with rfl | d0
  · have al : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    have f1 : finrank F K = 1 := bot_eq_top_iff_finrank_eq_one.1 (top_le_iff.1 fun x _ => g x (al.isAlgebraic x))
    have := Module.finite_of_finrank_eq_succ f1
    refine frequently_atTop.2 fun m => ⟨j * (m + 1), m.le_succ.trans (Nat.le_mul_of_pos_left _ w271445), (a0 _ (by positivity) (dvd_mul_right _ _)).trans ?_⟩
    rw [Finset.range_eq_Ico]
    exact mul_le_of_le_one_right (p0 _ _) (Nat.cast_le_one.2 ((finrank_le _).trans f1.le))
  obtain ⟨F', ne, g', j', w630743, r, w575353, cn, J', w585370, N', w966260, b', l'⟩ := w279451 F d w807418 g e d0
  obtain ⟨d', lt, e'⟩ := w110002.drop g F' ne e
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  have f670928 : Algebra.trdeg F F' = p := by
    have a := trdeg_add_eq F F' (A := K)
    rw [e, e', Nat.cast_add] at a
    exact (Cardinal.add_nat_inj d').1 a
  have w573091 : ((p + d' : ℕ) : ℝ) ≤ n := Nat.cast_le.2 w807418
  obtain ⟨s, s0, s1, s2, w624511⟩ : ∃ s ≥ (0 : ℝ), s ≤ r ∧ s * J ≤ (n - (p + d' : ℕ)) * c * N ∧ ∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j * j' ∣ i →
      (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico (p + d') n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ q * v857391 E ((U ^ i :) : Set K)) := by
    by_cases z : r * J ≤ ρ * J
    · exact ⟨r, w575353, le_rfl, z.trans l, fun E q t i i0 v => (a0 i i0 (dvd_of_mul_right_dvd v)).trans (mul_le_mul_of_nonneg_left (cn E q t i i0 (dvd_of_mul_left_dvd v)) (p0 _ _))⟩
    · exact ⟨ρ, w873201, (lt_of_mul_lt_mul_right (not_le.1 z) J.cast_nonneg).le, l, fun E q t i i0 v => a1 (fun y => z (by simp [y])) E q t i i0 (dvd_of_mul_right_dvd v)⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have w747348 := ((w075181 F F' K _ _).2 b').1 N (N' * N) (mul_comm _ _).le
  rw [← pow_mul, w066715] at w747348
  have w583709 := ((w075181 k F K _ _).2 (((w075181 k F K _ _).2 b).1 N' _ le_rfl)).2.2 F' _ w747348
  rw [← pow_mul, ← pow_add] at w583709
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have n0 : (0 : ℝ) < (N' * N : ℕ) := by positivity
  have w079641 : s * (J * N' + J' * N : ℕ) ≤ (n - d') * c * (N' * N : ℕ) := by
    have u1 := mul_le_mul_of_nonneg_right s2 N'.cast_nonneg
    have w780697 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s1 J'.cast_nonneg).trans l') N.cast_nonneg
    have w991243 := mul_le_mul_of_nonneg_right p1 (mul_nonneg c0 n0.le)
    push_cast at u1 w991243 ⊢
    linarith
  have w166225 : s * τ d' ≤ n * c := by
    have u1 := mul_le_mul_of_nonneg_left (h (F'.restrictScalars k) d' _ _ g' e' (by omega) (by positivity) w583709) s0
    have w780697 : 0 ≤ d' * c * (N' * N : ℕ) := by positivity
    exact le_of_mul_le_mul_right (by linarith) n0
  have key : ∀ (i q : ℕ) (x : ℝ), 0 ≤ x → (∏ x ∈ Finset.Ico (p + d') n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ (p + q) * x) ≤
      (∏ x ∈ Finset.Ico d' n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ q * x) := fun i q x x0 => by
    rw [← Finset.prod_Ico_consecutive _ lt.le w807418, pow_add, mul_assoc _ _ x, mul_left_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => s * i + 1) (fun _ _ => by positivity) fun y m => ?_))
      (p0 _ _)) (by positivity)
    rw [add_le_add_iff_right, le_div_iff₀ (t0 y), mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (w464246 (Finset.mem_Ico.1 m).1) s0).trans w166225) i.cast_nonneg
  have : IsScalarTower k F' K := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k F F', ← IsScalarTower.algebraMap_apply F F' K, ← IsScalarTower.algebraMap_apply]
  refine ih d' lt F' (by omega) g' e' (j * j') _ _ s (by positivity) (by positivity) s0 w583709 w079641
    (fun i i0 v => ((w624511 F' p f670928 i i0 v).trans (key i 0 _ (Nat.cast_nonneg _))).trans_eq (by rw [pow_zero, one_mul])) fun _ E q t i i0 v =>
      (w624511 (E.restrictScalars F) (p + q) ?_ i i0 v).trans (key i q _ (Nat.cast_nonneg _))
  have := (faithfulSMul_iff_algebraMap_injective F' E).2 (algebraMap F' E).injective
  rw [Nat.cast_add, ← f670928, ← t]
  exact (trdeg_add_eq F F' (A := E)).symm
end w258468.w705288.C
