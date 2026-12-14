module
public import P.M53251
public import P.M28137

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w482896 {σ R ι : Type} [CommSemiring R] {w : σ → ℝ} {m : ℝ} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨i, hi, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact h i hi w713276

theorem w069832 {σ R : Type} [CommRing R] {w : σ → ℝ} {m : ℝ} {φ ψ : MvPolynomial σ R}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  intro d hd
  rw [MvPolynomial.coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact hψ hd
  · exact hφ h

theorem w690449 {σ R : Type} [CommSemiring R] {w : σ → ℝ} {m m' : ℝ}
    {φ : MvPolynomial σ R} (h : φ.IsWeightedHomogeneous w m) (e : m = m') : φ.IsWeightedHomogeneous w m' :=
  e ▸ h

theorem w543194 (a b : ℕ) (i : Fin 2) : w755173 a b i = (w439130.v447140.wt a b i : ℝ) := by
  fin_cases i <;> simp [w755173, w439130.v447140.wt]

theorem w502380 (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    w755173 a b i * w269440 p (w321856 i 0) = (w439130.v447140.wt a b i : ℝ) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : w269440 p (w321856 i 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
  rw [hd, zero_add, pow_one, w543194]
  field_simp <;> ring

theorem w813153 (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    w755173 a b i * w269440 p (w321856 i 1) = (w439130.v447140.wt a b i : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : w269440 p (w321856 i 1) = (p : ℝ) ^ 2 / (p : ℝ) ^ 2 := rfl
  rw [hd, div_self (pow_ne_zero 2 hp), mul_one, w543194]

theorem w329497 (p : ℕ) [Fact p.Prime] (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) (m.mapDomain fun i => w321856 i 0) =
      (Finsupp.weight (w439130.v447140.wt a b) m : ℝ) / p := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, Nat.cast_add, add_div]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
    have h : w755173 a b (w321856 i 0).1.1 * w269440 p (w321856 i 0) = (w439130.v447140.wt a b i : ℝ) / p :=
      w502380 p a b i
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    rw [h]
    ring

theorem w107957 {p : ℕ} [Fact p.Prime] (a b e : ℕ) {f : w669257 p}
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) e) :
    (lo p f).IsWeightedHomogeneous (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) ((e : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine w482896 _ _ fun m hm => ?_
  rw [lo, rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [w329497, hf (mem_support_iff.1 hm)]

theorem w625972 (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    (w847231 p a b).IsWeightedHomogeneous (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t1 := ((isWeightedHomogeneous_C (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) (b : w646443 p)).mul
    ((isWeightedHomogeneous_X (w646443 p) (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) (w321856 1 0)).pow p)).mul
    (isWeightedHomogeneous_X (w646443 p) (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) (w321856 0 1))
  have t2 := ((isWeightedHomogeneous_C (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) (a : w646443 p)).mul
    ((isWeightedHomogeneous_X (w646443 p) (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) (w321856 0 0)).pow p)).mul
    (isWeightedHomogeneous_X (w646443 p) (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) (w321856 1 1))
  have h0 : (w439130.v447140.wt a b 0 : ℝ) = a := by simp [w439130.v447140.wt]
  have h1 : (w439130.v447140.wt a b 1 : ℝ) = b := by simp [w439130.v447140.wt]
  have e1 : (0 : ℝ) + p • (w755173 a b 1 * w269440 p (w321856 1 0)) + w755173 a b 0 * w269440 p (w321856 0 1) = a + b := by
    rw [w502380, w813153, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  have e2 : (0 : ℝ) + p • (w755173 a b 0 * w269440 p (w321856 0 0)) + w755173 a b 1 * w269440 p (w321856 1 1) = a + b := by
    rw [w502380, w813153, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  unfold w847231
  exact w069832 (w690449 t1 e1) (w690449 t2 e2)

theorem w963248 : w878540 := by
  intro p _ a b E Q hQ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (v602423 p a b Q).IsWeightedHomogeneous (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v) ((E : ℝ) / p) := by
    rw [v602423, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine w482896 _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (w107957 a b _ (hQ j).1).mul ((w625972 p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro d hd
      exact absurd (by simp) hd
  exact w606670.2 fun m hm => (hh (mem_support_iff.1 hm)).le

end w439130.v447140.w851393
