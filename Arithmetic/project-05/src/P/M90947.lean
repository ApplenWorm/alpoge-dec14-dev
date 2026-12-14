module
public import P.M29757

public section

namespace w387988

open w351061

private theorem w136035 {m n : ℕ} (h : w856042 m = w856042 n) :
    m.primeFactors = n.primeFactors := by
  rw [← Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (n := m) hp,
    ← Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (n := n) hp]
  exact congrArg Nat.primeFactors h

private theorem w364440 {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) :
    w856042 m ≤ w856042 n :=
  Nat.le_of_dvd (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
    (Finset.prod_dvd_prod_of_subset _ _ _ h)

theorem w229025 : w765345 := by
  intro w947525 ε K hε habc a b ha hb w062432
  obtain ⟨hmul, -, hle, -⟩ := w947525
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  set g := Nat.gcd a b
  set a' := a / g
  set b' := b / g
  have ha' : a = a' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hb' : b = b' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  have w916769 : 0 < a' := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have w878976 : 0 < b' := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hsum : a + b = (a' + b') * g := by rw [add_mul, ← ha', ← hb']
  have hpf := w136035 w062432
  have w535100 : w856042 a ≤ g := by
    refine (w364440 fun p hp => ?_).trans (hle g hg)
    have hpc : p ∈ (a + b).primeFactors := hpf ▸ hp
    rw [Nat.mem_primeFactors] at hp hpc ⊢
    exact ⟨hp.1, Nat.dvd_gcd hp.2.1 ((Nat.dvd_add_right hp.2.1).mp hpc.2.1), hg.ne'⟩
  have w306385 : w856042 (a' * b' * (a' + b')) ≤ w856042 a * b' := by
    have hsub : (a' * (a' + b')).primeFactors ⊆ a.primeFactors := by
      rw [Nat.primeFactors_mul w916769.ne' (by omega)]
      refine Finset.union_subset (Nat.primeFactors_mono (Nat.div_dvd_of_dvd ?_) ha.ne') ?_
      · exact Nat.gcd_dvd_left a b
      · rw [hpf]
        exact Nat.primeFactors_mono (Dvd.intro _ hsum.symm) (by omega)
    calc w856042 (a' * b' * (a' + b')) = w856042 (a' * (a' + b') * b') := by rw [mul_right_comm]
      _ ≤ w856042 (a' * (a' + b')) * w856042 b' := hmul _ _
      _ ≤ w856042 a * b' := Nat.mul_le_mul (w364440 hsub) (hle                b' w878976)
  have hRb : w856042 (a' * b' * (a' + b')) ≤ b := by
    calc _ ≤ w856042 a * b' := w306385
      _ ≤ g * b' := Nat.mul_le_mul_right _ w535100
      _ = b := by rw [hb', mul_comm]
  have w157207 := habc a' b' (a' + b') w916769 w878976 (Nat.coprime_div_gcd_div_gcd hg) rfl
  set R := w856042 (a' * b' * (a' + b'))
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK).le
      (Real.rpow_nonneg (Nat.cast_nonneg R) (1 + ε))
    have : (0 : ℝ) < ((a' + b' : ℕ) : ℝ) := by positivity
    linarith
  have hgb : (g : ℝ) ≤ b := by exact_mod_cast Nat.gcd_le_right a hb
  calc ((a + b : ℕ) : ℝ) = g * ((a' + b' : ℕ) : ℝ) := by rw [hsum]; push_cast; ring_nf
    _ ≤ g * (K * (R : ℝ) ^ (1 + ε)) := mul_le_mul_of_nonneg_left w157207 (by positivity)
    _ ≤ b * (K * (b : ℝ) ^ (1 + ε)) := by
      gcongr
    _ = K * (b : ℝ) ^ (2 + ε) := by
      rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (z := 1 + ε) (by positivity),
        Real.rpow_one]
      ring

end w387988
