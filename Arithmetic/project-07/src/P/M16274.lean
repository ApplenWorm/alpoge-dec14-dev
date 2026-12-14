module
public import P.M37826

@[expose] public section

namespace w387988

theorem w633071 {L L' : PeriodPair} (h : L.lattice ≤ L'.lattice) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ L'.lattice, (n : ℂ) * x ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h L.ω₂_mem_lattice)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = a * e - b * c := ⟨_, rfl⟩
  have h₁ : (d : ℂ) * L'.ω₁ = e * L.ω₁ + (-b) * L.ω₂ := by
    rw [← hab, ← hce, hd]; push_cast; ring
  have h₂ : (d : ℂ) * L'.ω₂ = (-c) * L.ω₁ + a * L.ω₂ := by
    rw [← hab, ← hce, hd]; push_cast; ring
  have w579870 : d ≠ 0 := by
    intro h0
    have k₁ := LinearIndependent.pair_iff.mp L.indep (e : ℝ) (-b : ℝ) (by
      have : (e : ℂ) * L.ω₁ + (-b) * L.ω₂ = 0 := by rw [← h₁, h0]; simp
      simpa [Complex.real_smul] using this)
    have k₂ := LinearIndependent.pair_iff.mp L.indep (-c : ℝ) (a : ℝ) (by
      have : (-c : ℂ) * L.ω₁ + a * L.ω₂ = 0 := by rw [← h₂, h0]; simp
      simpa [Complex.real_smul] using this)
    have ha : a = 0 := by exact_mod_cast k₂.2
    have hb : b = 0 := by exact_mod_cast neg_eq_zero.mp k₁.2
    have hω : L.ω₁ = 0 := by rw [← hab, ha, hb]; simp
    exact L.indep.ne_zero 0 (by simpa using hω)
  refine ⟨d.natAbs, Int.natAbs_pos.mpr w579870, fun x hx => ?_⟩
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  have hdx : (d : ℂ) * (m * L'.ω₁ + n * L'.ω₂) ∈ L.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨m * e + n * (-c), m * (-b) + n * a, ?_⟩
    push_cast
    linear_combination (-(m : ℂ)) * h₁ - (n : ℂ) * h₂
  rw [← Int.cast_natCast]
  rcases Int.natAbs_eq d with hd' | hd'
  · rwa [← hd']
  · have hneg : (d.natAbs : ℤ) = -d := by linarith
    rw [hneg, Int.cast_neg, neg_mul]
    exact neg_mem hdx

end w387988
