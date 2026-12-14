module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module MvPolynomial w596018

private theorem w974978 {X : Scheme.{0}} [IsIntegral X] {x x' : X}
    (h : x ⤳ x') {y : X.functionField} (hy : w078076 x' y) : w078076 x y := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(X.presheaf.stalkSpecializes h).hom c, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf _ h c

private theorem w079580 {X : Scheme.{0}} [IsIntegral X] (x : X)
    (y : X.functionField) :
    w078076 x y ↔ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  (RingHom.mem_range).symm

private theorem w078076.mul' {X : Scheme.{0}} [IsIntegral X] {x : X}
    {y z : X.functionField} (hy : w078076 x y) (hz : w078076 x z) :
    w078076 x (y * z) := by
  rw [w079580] at *
  exact mul_mem hy hz

variable {k : Type} [Field k] {V : w596018 k}

private theorem w271933 {b : Fin (V.M + 1)} {x : V.X} (hx : x ∈ (V.w667821 b).1) (c : k) :
    w078076 x (algebraMap k V.K c) :=
  (V.w663707 b _).2 (Subalgebra.algebraMap_mem _ c) x hx

variable [NumberField k]

private theorem w905189 (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) :
    V.w335257 θ i / V.w335257 θ j =
      V.coord ⟨i / 2, by have := i.isLt; omega⟩ / V.coord ⟨j / 2, by have := j.isLt; omega⟩ *
        algebraMap k V.K ((θ : k) ^ (i.val % 2) / (θ : k) ^ (j.val % 2)) := by
  have h0 := V.w979042 0
  simp only [w335257, w741981, map_div₀, map_pow]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ h0, div_mul_div_comm]

private theorem w941834 (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.w667821 ⟨j / 2, by have := j.isLt; omega⟩).1) :
    w078076 x (V.w335257 θ i / V.w335257 θ j) := by
  rw [w905189]
  exact ((V.w483615 _ x).1 hx _).mul' (w271933 hx _)

private theorem w352640 (θ : 𝓞 k) (j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.w667821 ⟨j / 2, by have := j.isLt; omega⟩).1)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) :
    w078076 x (aeval (fun i => V.w335257 θ i / V.w335257 θ j) g) := by
  rw [w079580]
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_intCast]; exact intCast_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp ((w079580 _ _).1 (w941834 θ i j hx))

private theorem w642113 {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    {w107538 : Basis (Fin n) K (Derivation ℚ K K)} {E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K}
    (hE : w721826 w107538 E) (u : Fin n → K) :
    E (exteriorPower.ιMulti K n fun i => (u i)⁻¹ • KaehlerDifferential.D k K (u i)) =
      (Matrix.of fun i j => w107538 j (u i) / u i).det := by
  rw [AlternatingMap.map_smul_univ, map_smul, hE, smul_eq_mul, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem w185554 : w154873 := by
  intro hCS w829539 w908336 k _ _ V D hD d E hE a ω hω j q
  obtain ⟨x, hx, hreg⟩ := hCS k V D d j q
  have hj : j.val / 2 < V.M + 1 := by have : j.val < 2 * V.M + 1 + 1 := j.isLt; omega
  obtain ⟨x', hx', hxx', w005232⟩ := w829539 k V x (V.w667821 ⟨j / 2, hj⟩).1 hx
  obtain ⟨T, c, u, hc, hu, hsum⟩ := w908336 k V D hD a ω hω x' ⟨j / 2, hj⟩ w005232 hx'
  have hθ : algebraMap k V.K (d.θ : k) ≠ 0 := (map_ne_zero _).2 (by exact_mod_cast d.w633198)
  refine ⟨T, fun τ => algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ, fun τ _ => u τ,
    fun τ => ?_, fun τ _ i => ?_, ?_⟩
  · rw [hreg]
    exact (w271933 hx _).mul' (w974978 hxx' (hc τ))
  · obtain ⟨w713276, w860678, hoff⟩ := hu τ i
    have hf := w352640 d.θ j hx'
    refine ⟨w713276, fun j' => ⟨1, (hreg _).2 ?_, (hreg _).2 ?_⟩⟩ <;> rw [pow_one]
    · exact w974978 hxx' ((hf (d.g j')).mul' w860678)
    · exact w974978 hxx' (hoff _ (hf (d.g j')) fun z hz w201816 =>
        d.w314307 j' z w201816 j (hz.mem_open (V.w667821 ⟨j / 2, hj⟩).1.isOpen hx'))
  · have w745764 : (V.coord 0 / V.coord ⟨j / 2, hj⟩) ^ a * E ω =
        ∑ τ, c τ * (Matrix.of fun i l => d.w107538 l (u τ i) / u τ i).det := by
      have h := congrArg E hsum
      rw [map_smul, smul_eq_mul, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, smul_eq_mul, w642113 hE]
    have h0 := V.w979042 0
    have hb := V.w979042 ⟨j / 2, hj⟩
    change E ω / V.w335257 d.θ j ^ a =
      ∑ τ, algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ *
        ∏ _e : Fin 1, (Matrix.of fun i l => d.w107538 l (u τ i) / u τ i).det
    simp only [Fin.prod_univ_one, mul_assoc, ← Finset.mul_sum, ← w745764, w335257, w741981, map_inv₀,
      map_pow]
    field_simp
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

end w439130.V.w052580
