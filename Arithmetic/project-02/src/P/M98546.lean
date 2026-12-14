module
public import P.M76584
public import P.M62531

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

variable {t : L}

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
private theorem w950542 {K E : Type} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : Transcendental K x) : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)

theorem w595652.w852077 (ht : R.w595652 t) :
    (w269440 w091031 (R.v711957 t))⁻.degree = (w269440 k t)⁻.degree := by
  rw [w674317 ht.transcendental, w674317 (w133170 ht.transcendental), ht.finrank_eq]

theorem w595652.w094916 (ht : R.w595652 t) {m : ℕ} {f : L}
    (hf : f ∈ w169090 (m • (w269440 k t)⁻)) : R.v711957 f ∈ w169090 (m • (w269440 w091031 (R.v711957 t))⁻) := by
  have w846707 : t ≠ 0 := w950542 (w133170 ht.transcendental)
  have w311639 : R.v711957 t ≠ 0 := w950542 ht.transcendental
  by_cases hW : f ∈ R.W
  swap
  · rw [w162003 hW]
    exact (w169090 _).zero_mem
  rw [w877022 w846707] at hf
  rw [w877022 w311639]
  refine ⟨ht.w963770 hf.1, ?_⟩
  have h2 := ht.v308409.w963770 hf.2
  rwa [w307955 hW (pow_mem ht.v308409.mem m), w953031, w842133] at h2

theorem w595652.w554033 (ht : R.w595652 t) : w236986 w091031 w084172 ≤ w236986 k L := by
  have w143865 : 0 < (w269440 k t)⁻.degree := w841454 (w133170 ht.transcendental)
  set m : ℕ := 2 * (w236986 k L + w236986 w091031 w084172) with hm
  have hmn : (m : ℤ) ≤ m * (w269440 k t)⁻.degree := le_mul_of_one_le_right (by positivity) w143865
  have hd : (m • (w269440 k t)⁻).degree = m * (w269440 k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (w269440 w091031 (R.v711957 t))⁻).degree = m * (w269440 k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.w852077]
  have hg0 : (0 : ℤ) ≤ w236986 w091031 w084172 := Nat.cast_nonneg _
  have hg1 : (0 : ℤ) ≤ w236986 k L := Nat.cast_nonneg _
  have w171211 : (m : ℤ) = 2 * ((w236986 k L : ℤ) + w236986 w091031 w084172) := by rw [hm]; push_cast; ring
  have e := w691504 (D := m • (w269440 k t)⁻) (by rw [hd]; linarith)
  have w779527 := w691504 (D := m • (w269440 w091031 (R.v711957 t))⁻) (by rw [hdb]; linarith)
  have hle : v750528 (m • (w269440 k t)⁻) ≤ v750528 (m • (w269440 w091031 (R.v711957 t))⁻) :=
    ht.w135008 fun _ hf => ht.w094916 hf
  have hle' : (v750528 (m • (w269440 k t)⁻) : ℤ) ≤ v750528 (m • (w269440 w091031 (R.v711957 t))⁻) := by exact_mod_cast hle
  rw [hd] at e
  rw [hdb] at w779527
  have : (w236986 w091031 w084172 : ℤ) ≤ w236986 k L := by linarith
  exact_mod_cast this

theorem w595652.w303769 (ht : R.w595652 t) (hg : w236986 k L = w236986 w091031 w084172) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ b ∈ w169090 (m • (w269440 w091031 (R.v711957 t))⁻),
      ∃ f ∈ w169090 (m • (w269440 k t)⁻), f ∈ R.W ∧ R.v711957 f = b := by
  have w143865 : 0 < (w269440 k t)⁻.degree := w841454 (w133170 ht.transcendental)
  refine ⟨2 * w236986 k L, fun m hm b hb => ?_⟩
  have hm' : ((2 * w236986 k L : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℤ) ≤ m * (w269440 k t)⁻.degree := le_mul_of_one_le_right (by positivity) w143865
  have hd : (m • (w269440 k t)⁻).degree = m * (w269440 k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (w269440 w091031 (R.v711957 t))⁻).degree = m * (w269440 k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.w852077]
  push_cast at hm'
  have e := w691504 (D := m • (w269440 k t)⁻) (by rw [hd]; linarith)
  have w779527 := w691504 (D := m • (w269440 w091031 (R.v711957 t))⁻) (by rw [hdb, ← hg]; linarith)
  rw [hd] at e
  rw [hdb, ← hg] at w779527
  have hle : (v750528 (m • (w269440 w091031 (R.v711957 t))⁻) : ℤ) ≤ v750528 (m • (w269440 k t)⁻) := by linarith
  have hres := ht.w265268 (E := w169090 (m • (w269440 k t)⁻)) (E' := w169090 (m • (w269440 w091031 (R.v711957 t))⁻))
    (fun _ hf => ht.w094916 hf) (by exact_mod_cast hle)
  rw [← hres, w905055] at hb
  exact hb

theorem w595652.w251483 (ht : R.w595652 t) (hg : w236986 k L = w236986 w091031 w084172) {b : w084172}
    (hb : b ∈ w557198 w091031 (R.v711957 t)) : ∃ f ∈ w557198 k t, f ∈ R.W ∧ R.v711957 f = b := by
  have w846707 : t ≠ 0 := w950542 (w133170 ht.transcendental)
  obtain ⟨m₀, hm₀⟩ := ht.w303769 hg
  obtain ⟨m₁, hm₁⟩ := w008773.mp hb
  obtain ⟨f, hf, w784762, hfb⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) b (hm₁ _ (le_max_right _ _))
  exact ⟨f, ((w877022 w846707 _).mp hf).1, w784762, hfb⟩

end v760493

end w439130.w250134
