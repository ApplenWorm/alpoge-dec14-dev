import P.M40524

noncomputable section

namespace w439130.w680124

open IntermediateField Module

section w933120

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def w890036 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0) :
    Derivation L K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    change δ ((c : K) * x) = (c : K) * δ x
    rw [δ.leibniz, h _ c.2]
    simp
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem w783249 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0)
    (a : K) : w890036 L δ h a = δ a := rfl

theorem w909998 [CharZero F] (δ : Derivation F K K) {a : K}
    (ha : IsAlgebraic F a) : δ a = 0 := by
  have hs : (minpoly F a).Separable := (minpoly.irreducible ha.isIntegral).separable
  have h0 := δ.map_aeval (minpoly F a) a
  rw [minpoly.aeval, δ.map_zero] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval F a))

def v996365 (δ : Derivation F K K) : IntermediateField F K where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz, ha, hb]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := δ.map_zero
  algebraMap_mem' c := δ.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz_inv, ha]

theorem w656541 [CharZero F] {ι : Type} {z : ι → K}
    (hz : IsTranscendenceBasis F z) (δ : Derivation F K K) (h : ∀ i, δ (z i) = 0) : δ = 0 := by
  have hL : ∀ a ∈ adjoin F (Set.range z), δ a = 0 := fun a ha =>
    (adjoin_le_iff (T := v996365 δ)).2 (by rintro _ ⟨i, rfl⟩; exact h i) ha
  have := hz.isAlgebraic_field
  ext a
  simpa using w909998 (w890036 _ δ hL) (Algebra.IsAlgebraic.isAlgebraic a)

end w933120

section Dual

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def w698588 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun l j => b l (z j)

theorem w161444 (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : (w698588 b z).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, w573381⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hc
  have hδ : (∑ l, c l • b l) = 0 := by
    apply w656541 hz
    intro j
    have := congrFun w573381 j
    simpa [w698588, Matrix.vecMul, dotProduct] using this
  exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent c hδ l

def v757872 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Fin n → Derivation ℚ K K :=
  fun i => ∑ l, (w698588 b z)⁻¹ i l • b l

theorem w201022 (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    w698588 (v757872 b z) u = (w698588 b z)⁻¹ * w698588 b u := by
  ext i j
  simp [w698588, v757872, Matrix.mul_apply]

theorem w263368 (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : w698588 (v757872 b z) z = 1 := by
  rw [w201022]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (w161444 b hz))

theorem w214282 (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    (w698588 (v757872 b z) u).det = ((w698588 b z).det)⁻¹ * (w698588 b u).det := by
  rw [w201022, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end Dual

end w439130.w680124
