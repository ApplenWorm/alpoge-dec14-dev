module
public import P.M09017

@[expose] public section

namespace w387988

private lemma w778250 (p : ℕ) [Fact p.Prime] (b : w012249 p) :
    IsIntegral ℤ (b : ℂ) := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : w012249 p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hζ)
  exact hle b.2

private lemma w363225 (p : ℕ) [Fact p.Prime] (L : Subfield ℂ)
    (v : AbsoluteValue L ℝ) (w573381 : IsNonarchimedean v) (hL : ∀ b : w012249 p, (b : ℂ) ∈ L)
    (hint : ∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) :
    ∃ I : Ideal (w012249 p), I.IsPrime ∧ ∀ b, b ∈ I ↔ v ⟨b, hL b⟩ < 1 := by
  let ι : w012249 p →+* L := (w012249 p).subtype.codRestrict L hL
  have hι : ∀ b, ι b = ⟨b, hL b⟩ := fun _ => rfl
  have hle : ∀ b, v (ι b) ≤ 1 := fun b => hint _ (w778250 p b)
  let I : Ideal (w012249 p) :=
    { carrier := {b | v (ι b) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact lt_of_le_of_lt (w573381 _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hb ⊢
        calc v (ι c) * v (ι b) ≤ 1 * v (ι b) :=
              mul_le_mul_of_nonneg_right (hle c) (v.nonneg _)
          _ < 1 := by rwa [one_mul] }
  have hmem : ∀ b, b ∈ I ↔ v (ι b) < 1 := fun _ => Iff.rfl
  refine ⟨I, ⟨fun htop => ?_, fun {a b} hab => ?_⟩, fun b => hmem b⟩
  · have h1 : (1 : w012249 p) ∈ I := htop ▸ Submodule.mem_top
    rw [hmem, map_one, map_one] at h1
    exact lt_irrefl _ h1
  · rw [hmem, map_mul, map_mul] at hab
    rw [hmem, hmem]
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact absurd hab (not_lt.mpr (one_le_mul_of_one_le_of_one_le h.1 h.2))

theorem w568999 : w495107 := by
  intro p _ L v w573381 hL hint
  obtain ⟨I, hI, hmem⟩ := w363225 p L v w573381 hL hint
  refine ⟨FractionRing (w012249 p ⧸ I), inferInstance,
    (algebraMap (w012249 p ⧸ I) (FractionRing (w012249 p ⧸ I))).comp
      (Ideal.Quotient.mk I), fun b c hbc => ?_⟩
  have hc : c = ⟨b, hL b⟩ := Subtype.ext hbc.symm
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem, hmem, hc]

end w387988
