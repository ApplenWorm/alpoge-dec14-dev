import P.M87777

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

theorem w040265 (h5 : w998768) {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) {s : ℤ}
    {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.w932892 (0, 1)) (h1 : E.w932892 ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, w927660.w903618 ℓ ((G : ℝ) * u.factorization ℓ) ((E.v892529 (0, 1)).step a)
      ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ w645948.w099884 E ℓ := by
  set f : ℤ → ℝ := fun a => w927660.w903618 ℓ ((G : ℝ) * u.factorization ℓ)
      ((E.v892529 (0, 1)).step a)
    ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : w904492.w327685 (E.v892529 (0, 1)) E.w492462 := by
    have h := E.tov999155.w093978 (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.tov999155.w775319 h0] at h
  have hI1 : w904492.w327685 (E.v892529 ((s : ℚ), 1)) E.w492462 := by
    have h := E.tov999155.w093978 (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.tov999155.w775319 h1] at h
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
      have e1 : (E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.v892529 ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.w492462 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, w927660.w903618, e0,         e1, v556251.w247121]
      rw [(A.pl ℓ).T.w644840 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.w492462 : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.w492462 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.w492462 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.v892529 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.v892529 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, w927660.w903618, e0, v746865.w422231]
      rw [(A.pl ℓ).T.w644840 bot_le, ENNReal.toReal_zero]
  have w573381 : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have w660186 : ∀ j ∈ Finset.range (2 * E.w492462),
      f ((E.w492462 : ℤ) - j) ≤ A.w884184 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1)) := by
    intro j _
    have w377287 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [w573381] at w377287
    have w713276 : A.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1)) ≠ ⊤ :=
      v746865.w892656 ℓ (d.summable _ _ (v746865.w797744 E.tov999155 E.fin (j + 1)))
    simp only [hf, w927660.w903618, v746865.w868590]
    push_cast
    exact ENNReal.toReal_mono w713276 w377287
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.w492462), f ((E.w492462 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.w492462), A.w884184 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1)) :=
        Finset.sum_le_sum w660186
    _ = w645948.w099884 E ℓ := rfl

theorem w034684 : w184091 := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => w175802.w862484 A u G ((E.v892529 (0, 1)).step a)
    ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ w052118 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ w075803.v232698.v928440 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            w927660.w903618 ℓ ((G : ℝ) * u.factorization ℓ) ((E.v892529 (0, 1)).step a)
              ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, w175802.w862484, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ w075803.v232698.v928440 u, Real.log ℓ * w645948.w099884 E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (w040265 h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ w075803.v232698.v928440 u, w645948.w099884 E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ w052118 d E := h1 A d k E h0 _
  have w713276 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le w713276 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => w052118 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end w439130.E.v307400
