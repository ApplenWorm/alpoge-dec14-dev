import P.M09808

noncomputable section

namespace w439130.w902588.Pair.w363944

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

def w390170 (U : Submodule k (F × F')) {s : F × F'} (hs : s ∈ U) : Subalgebra k (F × F') where
  carrier := {t | ∃ n : ℕ, t * s ^ n ∈ U ^ n}
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    have h : a * b * s ^ (n + m) = a * s ^ n * (b * s ^ m) := by rw [pow_add]; ring
    rw [h, pow_add]
    exact Submodule.mul_mem_mul ha hb
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    have h : (a + b) * s ^ (n + m) = a * s ^ n * s ^ m + b * s ^ m * s ^ n := by
      rw [pow_add]; ring
    rw [h]
    refine Submodule.add_mem _ ?_ ?_
    · rw [pow_add]
      exact Submodule.mul_mem_mul ha (Submodule.pow_mem_pow U hs m)
    · rw [add_comm n m, pow_add]
      exact Submodule.mul_mem_mul hb (Submodule.pow_mem_pow U hs n)
  algebraMap_mem' c := ⟨0, by
    rw [pow_zero, pow_zero, mul_one]
    exact Submodule.algebraMap_mem c⟩

variable {U : Submodule k (F × F')} {s : F × F'}

theorem w846511 (hs1 : s.1 ≠ 0) (w344415 : s.2 ≠ 0) : s⁻¹ * s = 1 :=
  Prod.ext (inv_mul_cancel₀ hs1) (inv_mul_cancel₀ w344415)

theorem w413665 (hs : s ∈ U) (hs1 : s.1 ≠ 0) (w344415 : s.2 ≠ 0) {q : F × F'}
    {n : ℕ} (hq : q ∈ U ^ n) : q * s⁻¹ ^ n ∈ w390170 U hs :=
  ⟨n, by rwa [mul_assoc, ← mul_pow, w846511 hs1 w344415, one_pow, mul_one]⟩

theorem w413619 (hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0)
    (hs : s ∈ U) (hs1 : s.1 ≠ 0) {t : F × F'} (ht : t ∈ w390170 U hs) (h2 : t.2 = 0) :
    t.1 = 0 := by
  obtain ⟨n, hn⟩ := ht
  have h := hsep n _ hn (by rw [Prod.snd_mul, h2, zero_mul])
  rw [Prod.fst_mul, Prod.pow_fst] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hs1)

variable (U) in
def w847076 : Subalgebra k (F × F') where
  carrier := {p | ∃ n : ℕ, ∃ a ∈ U ^ n, ∃ b ∈ U ^ n, b.1 ≠ 0 ∧ b.2 ≠ 0 ∧ p * b = a}
  mul_mem' := by
    rintro p p' ⟨n, a, ha, b, hb, hb1, hb2, hp⟩ ⟨m, a', ha', b', hb', w489760, hb2', hp'⟩
    refine ⟨n + m, a * a', ?_, b * b', ?_, mul_ne_zero hb1 w489760, mul_ne_zero hb2 hb2', ?_⟩
    · rw [pow_add]
      exact Submodule.mul_mem_mul ha ha'
    · rw [pow_add]
      exact Submodule.mul_mem_mul hb hb'
    · rw [← hp, ← hp']
      ring
  add_mem' := by
    rintro p p' ⟨n, a, ha, b, hb, hb1, hb2, hp⟩ ⟨m, a', ha', b', hb', w489760, hb2', hp'⟩
    refine ⟨n + m, a * b' + a' * b, ?_, b * b', ?_, mul_ne_zero hb1 w489760,
      mul_ne_zero hb2 hb2', ?_⟩
    · refine Submodule.add_mem _ ?_ ?_
      · rw [pow_add]
        exact Submodule.mul_mem_mul ha hb'
      · rw [add_comm n m, pow_add]
        exact Submodule.mul_mem_mul ha' hb
    · rw [pow_add]
      exact Submodule.mul_mem_mul hb hb'
    · rw [← hp, ← hp']
      ring
  algebraMap_mem' c := by
    refine ⟨0, algebraMap k _ c, ?_, 1, ?_, one_ne_zero, one_ne_zero, mul_one _⟩
    · rw [pow_zero]
      exact Submodule.algebraMap_mem c
    · rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨1, map_one _⟩

theorem w114675 {u u' : F × F'} (hu : u ∈ U) (hu' : u' ∈ U) (h1 : u'.1 ≠ 0)
    (h2 : u'.2 ≠ 0) : (u.1 / u'.1, u.2 / u'.2) ∈ w847076 U :=
  ⟨1, u, by rwa [pow_one], u', by rwa [pow_one], h1, h2,
    Prod.ext (div_mul_cancel₀ _ h1) (div_mul_cancel₀ _ h2)⟩

theorem w937019 (hiff : ∀ n : ℕ, ∀ a ∈ U ^ n, a.1 = 0 ↔ a.2 = 0)
    {p : F × F'} (hp : p ∈ w847076 U) : p.1 = 0 ↔ p.2 = 0 := by
  obtain ⟨n, a, ha, b, hb, hb1, hb2, hpb⟩ := hp
  have e1 : a.1 = p.1 * b.1 := by rw [← hpb, Prod.fst_mul]
  have e2 : a.2 = p.2 * b.2 := by rw [← hpb, Prod.snd_mul]
  have h := hiff n a ha
  rw [e1, e2, mul_eq_zero, mul_eq_zero, or_iff_left hb1, or_iff_left hb2] at h
  exact h

theorem w087682 {p : F × F'} (hp : p ∈ w847076 U) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    p⁻¹ ∈ w847076 U := by
  obtain ⟨n, a, ha, b, hb, hb1, hb2, hpb⟩ := hp
  refine ⟨n, b, hb, a, ha, ?_, ?_, ?_⟩
  · rw [← hpb, Prod.fst_mul]
    exact mul_ne_zero h1 hb1
  · rw [← hpb, Prod.snd_mul]
    exact mul_ne_zero h2 hb2
  · rw [← hpb, ← mul_assoc, w846511 h1 h2, one_mul]

theorem w502322 {A K : Type} [Ring A] [Algebra k A] [Field K] [Algebra k K]
    (π : A →ₐ[k] K) (G : Subalgebra k A)
    (hinv : ∀ p ∈ G, π p ≠ 0 → ∃ p' ∈ G, π p' = (π p)⁻¹) {S : Set K}
    (hS : IntermediateField.adjoin k S = ⊤) (hgen : ∀ f ∈ S, ∃ p ∈ G, π p = f) :
    Function.Surjective (π.comp G.val) := by
  let M : IntermediateField k K := (G.map π).toIntermediateField (by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := Subalgebra.mem_map.mp hf
    by_cases h : π p = 0
    · rw [h, inv_zero]
      exact Subalgebra.zero_mem _
    · obtain ⟨p', hp', he⟩ := hinv p hp h
      exact Subalgebra.mem_map.mpr ⟨p', hp', he⟩)
  have hle : IntermediateField.adjoin k S ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun f hf => Subalgebra.mem_map.mpr (hgen f hf)
  intro f
  have hf : f ∈ G.map π := hle (hS ▸ IntermediateField.mem_top)
  obtain ⟨p, hp, rfl⟩ := Subalgebra.mem_map.mp hf
  exact ⟨⟨p, hp⟩, rfl⟩

end w439130.w902588.Pair.w363944
