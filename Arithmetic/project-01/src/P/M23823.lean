import P.M46407
import P.M45260

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w025542
variable {A : v166225} {k : ℕ}

theorem w008830 (E : A.B.w494126 k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.w546686 ℓ (w645948.ev 0 e) (E.w915440 e) ≠ ⊤ := by
  have sum := A.dg.summable (w645948.ev 0 e) (E.w915440 e) (E.w686196 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem w258514 (w397415 : w237942.w539729) (E : A.B.w494126 k) {s u : A.v129527} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.w932892 (0, 1)) (h1 : E.w932892 ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.w928336 ℓ (u ^ G) ((E.v892529 (0, 1)).step a) ((E.v892529 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      w237942.w574944 A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.w928336 ℓ (u ^ G) ((E.v892529 (0, 1)).step a)
    ((E.v892529 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : w904492.w327685 (E.v892529 (0, 1)) E.w492462 := E.w775319 h0 ▸ E.w093978 h0.1
  have hI1 : w904492.w327685 (E.v892529 ((s : A.F), 1)) E.w492462 := E.w775319 h1 ▸ E.w093978 h1.1
  have w654377 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.w492462)).image (fun j : ℕ => (E.w492462 : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.w492462 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.w492462 : ℝ) := by exact_mod_cast h
      have e0 : (E.v892529 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.v892529 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.v892529 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.v892529 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.w492462 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, w585747.w928336, e0, e1]
      rw [(A.v132842 ℓ).T.w644840 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.w492462 : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.w492462 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.w492462 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.v892529 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.v892529 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, w585747.w928336, e0]
      rw [(A.v132842 ℓ).T.w644840 (((A.B.w199037 ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have w660186 : ∀ j ∈ Finset.range (2 * E.w492462),
      f ((E.w492462 : ℤ) - j) ≤ (A.B.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1))).toReal := by
    intro j _
    have w424931 := w397415 A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, w585747.w928336]
    push_cast
    exact ENNReal.toReal_mono (w008830 E ℓ (j + 1)) w424931
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.w492462), f ((E.w492462 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.w492462), (A.B.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1))).toReal :=
        Finset.sum_le_sum w660186
    _ = w237942.w574944 A E ℓ := rfl

theorem w716618 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ w993491 2000 k R H := by
  have w463900 : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold w993491
  push_cast at w463900 hsq ⊢
  nlinarith [mul_nonneg hsq w463900]

end w025542

open w025542 in
theorem w010937 (w105017 : w237942.w720238) (w397415 : w237942.w539729) : w036099 := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.w932892 (0, 1) := by
    have h := w514021.w098432.v187697 C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.w932892 ((s : A.F), 1) := w514021.w098432.v187697 C hsN
  have w209224 : C.v892529 0 = C.E.v892529 (0, 1) := by simp [v166225.w569116.v892529]
  have w181890 : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]
  set w052118 : ℝ := ∑ v, A.D (z v) - A.D (C.v892529 0) + w993491 2000 k R H with w738232
  set f : ℤ → ℝ := fun a => A.B.w955899 q (u ^ G) ((C.v892529 0).step a) ((C.v892529 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ w052118 := by
    classical
    set S := (w075803.v232698.v928440 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := w105017 A C.E h0 S
    rw [w181890, C.w634693] at hT
    simp only [C.w501155] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.w928336 ℓ (u ^ G) ((C.E.v892529 (0, 1)).step a)
            ((C.E.v892529 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, w585747.w955899, Finset.mul_sum, v166225.w569116.v892529, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * w237942.w574944 A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (w258514 w397415 C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, w237942.w574944 A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ w052118 := by
          rw [w738232, w209224]
          linarith [w716618 k R H]
  have w713276 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le w713276 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => w052118) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end w439130.w906888.v602443
