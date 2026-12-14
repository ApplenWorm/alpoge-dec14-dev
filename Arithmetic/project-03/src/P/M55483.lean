import P.M53904

open MvPolynomial
noncomputable section
namespace w439130.w286904
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem w294671 {P : v129527 K (w158898 2 (m + 1))} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ w530030 p K m v e g) (hg : g' ≤ g) : P ∈ w530030 p K m v e g' := by
  refine w201001.2 fun I => ?_
  have h1 := w201001.1 hP I
  rw [w755000, mem_restrictSupport_iff] at h1 ⊢
  intro a ha
  have h2 := h1 ha
  simp only [Set.mem_ofPred_eq] at h2 ⊢
  linarith

private theorem w778332 (P : v129527 K (w158898 2 (m + 1))) {v : Fin 3} {e : ℕ} {g : ℝ} (hg : g ≤ 0) :
    P ∈ w530030 p K m v e g := by
  refine w201001.2 fun I => ?_
  rw [w755000, mem_restrictSupport_iff]
  intro a _
  have h0 : 0 ≤ ((e : ℝ) + m + 1) * v957260 p 1 I :=
    mul_nonneg (by positivity) (w073840 (fun _ => zero_le_one) I)
  have h1 : 0 ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m := by positivity
  simp only [Set.mem_ofPred_eq]
  linarith

private theorem w802198 {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : v129527 K (w158898 2 (m + 1))) ∈ w271546 p _ K ω γ := by
  refine w606670.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [v957260] using hγ

private theorem w693480 {l : ℕ} (hl : l < 3) (k : ℕ) : v896959.w117238 4 l k (w995894 l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, w299747.2 ⟨fun i => w802198 (by positivity), fun v e he _ =>
    w778332 _ ?_⟩, 1, w802198 (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have w681963 : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 w681963) (sub_nonneg.2 hl')]

theorem w701910 : w917105 := by
  intro w654594 aux elim l
  by_cases hl : l < 3
  · exact w693480 hl _
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have hcd : w671148 (h + 3) = 2 ^ h := by simp [w671148]
  intro p _ K _ _ _ r hr hκ
  unfold w995894 at hκ
  rw [hcd] at hκ ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (2 ^ h + 1) ^ 2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have w529436 : 5 ≤ t := by rw [ht]; nlinarith
  have w080981 := w654594 h t w529436
  have hT : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, w081837⟩ := aux p K (2 ^ h) _ _ _ _ hT hm1 (by omega) w080981
  have hN : 8 * t * (h + 3) + 17 * t = w649828 (h + 3) := by
    rw [w649828, hcd, ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, w029106, hf, hδ, hI⟩ := elim p K 2 (2 ^ h) (w649828 (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold w649828; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, w029106, hf, hδ, Submodule.span_mono ?_ (w202732 hPN (w952297 (fun _ => Nat.succ_pos _) hf) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, w299747.2 ⟨fun j => ?_, fun v e he w270717 => ?_⟩, A, hA, rfl⟩
  · have h1 := w780248 I (hPdeg j)
    have h0 : 0 ≤ v957260 p (w502878 {j}) I := w073840 (fun l => by unfold w502878; split_ifs <;> norm_num) I
    refine w606670.2 fun a ha => (w606670.1 h1 a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (w270717.trans_lt hr)
    refine w294671 (w584588 (w081837 v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) = ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have w795835 : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hm1
    have w579870 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
    have hd : v957260 p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      have h2 := hIc
      push_cast at h2 ⊢
      linarith
    have w681963 : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, w795835]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    have w456038 : ((e : ℝ) + x + 1) * v957260 p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) w579870 (by positivity)
    have w475049 : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
    linarith

end w439130.w286904
