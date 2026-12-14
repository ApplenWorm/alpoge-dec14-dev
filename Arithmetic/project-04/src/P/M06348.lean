module
public import P.M82107
public import P.M16274
public import P.M58944

@[expose] public section

namespace w387988

theorem w858658 {L₁ L₂ : PeriodPair}
    (w890221 : ∀ γ : ℂ, (∀ ω ∈ L₁.lattice, γ * ω ∈ L₁.lattice) → ∃ n : ℤ, γ = n) {α : ℂ}
    (hα : α ∈ w036980 L₁ L₂) (hα0 : α ≠ 0) :
    ∃ β₀ ∈ w036980 L₁ L₂, β₀ ≠ 0 ∧ ∀ β ∈ w036980 L₁ L₂, ∃ n : ℤ, β = n * β₀ := by
  obtain ⟨L', hL', -⟩ := w577245 L₂ hα0
  obtain ⟨n, hn, w607361⟩ := w633071 (L := L₁) (L' := L') fun ω hω ↦
    (hL' ω).mpr (hα ω hω)
  have w143865 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set u : ℂ := α / n with hu
  have hu0 : u ≠ 0 := div_ne_zero hα0 w143865
  have hint : ∀ β ∈ w036980 L₁ L₂, ∃ k : ℤ, β = k * u := by
    intro β hβ
    obtain ⟨k, hk⟩ := w890221 (n * β / α) fun ω hω ↦ by
      have hmem : β * ω / α ∈ L'.lattice := (hL' _).mpr (by
        rw [mul_div_cancel₀ _ hα0]; exact hβ ω hω)
      have := w607361 _ hmem
      rwa [show (n : ℂ) * β / α * ω = n * (β * ω / α) by ring]
    refine ⟨k, ?_⟩
    rw [← hk, hu]
    field_simp
  let f : ℤ →+ ℂ := (AddMonoidHom.mulRight u).comp (Int.castAddHom ℂ)
  have hf : ∀ k : ℤ, f k = k * u := fun k ↦ rfl
  obtain ⟨k₀, hk₀⟩ := Int.subgroup_cyclic ((w036980 L₁ L₂).comap f)
  rw [← AddSubgroup.zmultiples_eq_closure] at hk₀
  have w571942 : k₀ ∈ (w036980 L₁ L₂).comap f := hk₀ ▸ AddSubgroup.mem_zmultiples k₀
  refine ⟨k₀ * u, by simpa [hf] using w571942, ?_, ?_⟩
  · refine mul_ne_zero ?_ hu0
    rintro h0
    have w673664 : (n : ℤ) ∈ (w036980 L₁ L₂).comap f := by
      rw [AddSubgroup.mem_comap, hf]
      have : ((n : ℤ) : ℂ) * u = α := by rw [hu]; push_cast; field_simp
      rwa [this]
    rw [hk₀, Int.cast_eq_zero.mp h0, AddSubgroup.mem_zmultiples_iff] at w673664
    obtain ⟨m, hm⟩ := w673664
    simp at hm
    omega
  · intro β hβ
    obtain ⟨k, rfl⟩ := hint β hβ
    have w344537 : k ∈ (w036980 L₁ L₂).comap f := by simpa [hf] using hβ
    rw [hk₀, AddSubgroup.mem_zmultiples_iff] at w344537
    obtain ⟨m, rfl⟩ := w344537
    exact ⟨m, by push_cast [smul_eq_mul]; ring⟩

end w387988
