module

public import P.M78254

@[expose] public section

namespace w387988

private def w731251 (L : PeriodPair) : PeriodPair where
  ω₁ := L.ω₂
  ω₂ := L.ω₁
  indep := LinearIndependent.pair_iff.mpr fun s u h ↦
    (LinearIndependent.pair_iff.mp L.indep u s (by rw [add_comm]; exact h)).symm

private lemma w127439 (L : PeriodPair) : (w731251 L).lattice = L.lattice := by
  simp only [PeriodPair.lattice, w731251, Set.pair_comm]

private lemma w558568 (L : PeriodPair) {p : ℕ} (hp : p.Prime) {t : ℂ}
    {m n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (h : m * L.ω₁ + n * L.ω₂ = p * t) :
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hn
  have hab' : (a : ℂ) * p + b * n = 1 := by exact_mod_cast hab
  have key₁ : (p : ℂ) * (b * t + a * L.ω₂) = b * m * L.ω₁ + L.ω₂ := by
    linear_combination (-(b : ℂ)) * h + L.ω₂ * hab'
  have key₂ : (n : ℂ) * (b * t + a * L.ω₂) + a * m * L.ω₁ = t := by
    linear_combination (a : ℂ) * h + t * hab'
  have hind : LinearIndependent ℝ ![L.ω₁, b * t + a * L.ω₂] := by
    refine LinearIndependent.pair_iff.mpr fun s u w905690 ↦ ?_
    rw [Complex.real_smul, Complex.real_smul] at w905690
    obtain ⟨hs, rfl⟩ := LinearIndependent.pair_iff.mp L.indep (p * s + u * b * m) u (by
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      linear_combination (p : ℂ) * w905690 - (u : ℂ) * key₁)
    simpa [hp.ne_zero] using hs
  refine ⟨⟨L.ω₁, b * t + a * L.ω₂, hind⟩, fun z ↦ ?_⟩
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨c, d, rfl⟩
    exact ⟨d * b, c, d * a, by push_cast; ring⟩
  · rintro ⟨k, c, d, hcd⟩
    refine ⟨c - d * m * b + k * m * a, d * p + k * n, ?_⟩
    push_cast
    linear_combination hcd + (d : ℂ) * key₁ + (k : ℂ) * key₂

theorem w714502 : w682071 := by
  intro L p t hp ht w167635
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp w167635
  by_cases hn : (p : ℤ) ∣ n
  · have hm : ¬ (p : ℤ) ∣ m := by
      rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := hn
      refine ht (PeriodPair.mem_lattice.mpr ⟨a, b, mul_left_cancel₀
        (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0) ?_⟩)
      push_cast at h
      linear_combination h
    obtain ⟨L', hL'⟩ := w558568 (w731251 L) hp (t := t) (m := n) hm
      (by simp only [w731251]; linear_combination h)
    exact ⟨L', by simpa only [w127439] using hL'⟩
  · exact w558568 L hp hn h

end w387988
