import P.M04268
import P.M66005

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w403962.w620020
open w357961 w357961.v746865 w903466

private theorem w040265 {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) {s : ℤ}
    {u G : ℕ} (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h₀ : E.w932892 (0, 1))
    (hs' : E.w932892 ((s : ℚ), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, w927660.w903618 ℓ ((G : ℝ) * u.factorization ℓ) ((E.v892529 (0, 1)).step a)
      ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ w645948.w099884 E ℓ := by
  set f : ℤ → ℝ := fun a => w927660.w903618 ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.v892529 (0, 1)).step a) ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : w904492.w327685 (E.v892529 (0, 1)) E.w492462 := by
    have h := E.tov999155.w093978 (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.tov999155.w775319 h₀] at h
  have hI₁ : w904492.w327685 (E.v892529 ((s : ℚ), 1)) E.w492462 := by
    have h := E.tov999155.w093978 (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.tov999155.w775319 hs'] at h
  have w654377 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.w492462)).image fun j : ℕ => (E.w492462 : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.w492462 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.w492462 : ℝ) := by exact_mod_cast h
      have e₀ : (E.v892529 (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.v892529 (0, 1)).anti hc)
      have e₁ : (E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.v892529 ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, w927660.w903618, e₀,         e₁, v556251.w247121]
      rw [(A.pl ℓ).T.w644840 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.w492462 : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.w492462 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.w492462 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.v892529 (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.v892529 (0, 1)).anti hc)
      simp only [hf, w927660.w903618, e₀, v746865.w422231]
      rw [(A.pl ℓ).T.w644840 bot_le, ENNReal.toReal_zero]
  have w660186 : ∀ j ∈ Finset.range (2 * E.w492462),
      f ((E.w492462 : ℤ) - j) ≤ A.w884184 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1)) := by
    intro j _
    have h := w416762 E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, w927660.w903618, v746865.w868590]
    push_cast
    exact ENNReal.toReal_mono
      (v746865.w892656 ℓ (d.summable _ _ (v746865.w797744 E.tov999155 E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.w492462), f ((E.w492462 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ w645948.w099884 E ℓ := Finset.sum_le_sum w660186

theorem w574375 : w188713 := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => w683092.w996999 A u G ((E.v892529 (0, 1)).step a)
    ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ w453009 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ w075803.v232698.v928440 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            w927660.w903618 ℓ ((G : ℝ) * u.factorization ℓ) ((E.v892529 (0, 1)).step a)
              ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, w683092.w996999, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ w075803.v232698.v928440 u, w645948.w099884 E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (w040265 d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ w453009 d E := w262144 d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => w453009 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

end w403962.w620020
