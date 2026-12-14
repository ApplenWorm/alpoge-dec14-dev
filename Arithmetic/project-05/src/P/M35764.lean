module
public import P.M60889

@[expose] public section

namespace w439130.w409989

namespace w694841

def w551534 (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def w022693 (z g m : ℕ) : Prop :=
  w551534 z m ∧ w551534 z (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ w551534 z (m + i)

theorem w194294 (z n : ℕ) :
    w551534 z (n + z.factorial ^ 2) ↔ w551534 z n := by
  unfold w551534
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem w413939 (z g m : ℕ) :
    w022693 z g (m + z.factorial ^ 2) ↔ w022693 z g m := by
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [w022693, e, w194294]

theorem w646906 (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem w887051 {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ w551534 z (m + i) := by
  rw [w646906]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem w742538 (w328243 : w863441) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ w653881 m = g) ↔ w022693 z g m := by
  have e := w887051 H
  have e0 : Squarefree m ↔ w551534 z m := by simpa using e 0 (Nat.zero_le g)
  rw [w328243 m g hg, w022693, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem w158559 {g z M N : ℕ} {η : ℝ} (hη : 0 < η) (hz : 2 * ((g : ℝ) + 1) / η < z)
    (hM : 8 * ((g : ℝ) + 1) ^ 2 / η ^ 2 < M) (hN : M + g ≤ N) :
    ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) ≤ η * N := by
  set c : ℝ := (g : ℝ) + 1 with w215133
  have hc : 0 < c := by positivity
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hzpos : (0 : ℝ) < z := lt_trans (by positivity) hz
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
  have w469849 : (g : ℝ) ≤ N := by exact_mod_cast (show g ≤ N by omega)
  rw [div_lt_iff₀ hη] at hz
  rw [div_lt_iff₀ (by positivity)] at hM
  have h1 : c * ((N : ℝ) / z) ≤ η * N / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hzpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hz.le) w595136]
  have h3 : 8 * c ^ 2 ≤ η ^ 2 * N := by nlinarith [mul_le_mul_of_nonneg_left hMN (sq_nonneg η)]
  have h4 : c ^ 2 * (N + g) ≤ (η * N / 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 w595136, mul_le_mul_of_nonneg_left w469849 (sq_nonneg c)]
  have h2 : c * Real.sqrt (N + g) ≤ η * N / 2 := by
    calc c * Real.sqrt (N + g) = Real.sqrt (c ^ 2 * (N + g)) := by
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      _ ≤ Real.sqrt ((η * N / 2) ^ 2) := Real.sqrt_le_sqrt h4
      _ = η * N / 2 := Real.sqrt_sq (by positivity)
  rw [mul_add]
  linarith

end w694841

open w694841 in
theorem w181326 : w694841 := by
  intro w328243 hper w018976 w657095 g hg
  refine w018976 (fun m => Squarefree m ∧ w653881 m = g) fun η hη => ?_
  obtain ⟨z, hz⟩ := exists_nat_gt (2 * ((g : ℝ) + 1) / η)
  have w922698 : 1 ≤ z := by
    have h0 : (0 : ℝ) < z := lt_trans (by positivity) hz
    have : 0 < z := by exact_mod_cast h0
    omega
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * ((g : ℝ) + 1) ^ 2 / η ^ 2)
  refine ⟨w022693 z g, _, hper _ _ (by positivity) (w413939 z g), M + g,
    fun N hN => ?_⟩
  calc ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ ((Squarefree m ∧ w653881 m = g) ↔ w022693 z g m)}.ncard : ℝ)
      ≤ ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((Set.finite_Iic N).subset fun m hm => hm.2.1))
        rintro m ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        by_contra H
        exact h3 (w742538 w328243 hg H)
    _ ≤ (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) := w657095 z g N w922698
    _ ≤ η * N := w158559 hη hz hM hN

end w439130.w409989
