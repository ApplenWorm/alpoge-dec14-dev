import Mathlib
set_option autoImplicit false

namespace w675311.E.v342601
open NumberField Module IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]

theorem v791575 {ι : Type} [Fintype ι] (d : ι → K) {M D : ℕ} (i₀ : ι) (w109557 : 0 < D) (u : 𝓞 K) (hu : u * d i₀ = D)
    (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∃ i, O.valuation (d i) = 1) :
    ∃ (t k : ℕ) (y : ι → 𝓞 K), 0 < t ∧ t ≤ D ∧ t ∣ M ^ k ∧ ∑ i, (y i : K) * d i = t := by
  let Q : Ideal (𝓞 K) := (Submodule.span (𝓞 K) (Set.range d)).comap (Algebra.linearMap (𝓞 K) K)
  have mQ : ∀ (a s : 𝓞 K) i, (a : K) * d i = s → s ∈ Q := fun a s i e =>
    Submodule.mem_comap.2 (Set.mem_of_eq_of_mem e.symm (Submodule.smul_mem _ a (Submodule.subset_span ⟨i, rfl⟩)))
  have hD : (D : 𝓞 K) ∈ Q := mQ u _ i₀ hu
  have hM : (M : 𝓞 K) ∈ Q.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨le, pr⟩
    by_contra n
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, pr, fun z => Nat.cast_ne_zero.2 w109557.ne' ((Submodule.mem_bot _).1 (z.le (le hD)))⟩
    have q := fun x => (v.valuation K).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one (x := x)
    obtain ⟨i, hi⟩ := h (v.valuation K).valuationSubring ((q _).1 ((v.valuation_eq_one_iff_notMem (K := K) (r := (M : 𝓞 K))).2 n))
    rw [← q] at hi
    obtain ⟨a, s, e⟩ := v.exists_primeCompl_mul_eq_of_integer (d i)⁻¹ (by rw [map_inv₀, hi, inv_one])
    have z : d i ≠ 0 := fun z => by simp [z] at hi
    exact s.2 (le (mQ a s i (by rw [show (a : K) = _ from e.symm, mul_right_comm, inv_mul_cancel₀ z, one_mul])))
  obtain ⟨k, hk⟩ := hM
  have g : ((D.gcd (M ^ k) : ℕ) : 𝓞 K) ∈ Q := by
    have e := congrArg (Int.cast : ℤ → 𝓞 K) (Nat.gcd_eq_gcd_ab D (M ^ k))
    push_cast at e
    rw [e]
    exact add_mem (Q.mul_mem_right _ hD) (Q.mul_mem_right _ hk)
  obtain ⟨y, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 g
  exact ⟨_, k, y, Nat.gcd_pos_of_pos_left _ w109557, Nat.gcd_le_left _ w109557, Nat.gcd_dvd_right _ _, e⟩

theorem int (O : ValuationSubring K) (a : 𝓞 K) : (a : K) ∈ O := by
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (a.isIntegral_coe.tower_top : IsIntegral O (a : K))
  exact Set.mem_of_eq_of_mem e.symm y.2

theorem w293545 {μ : Type} [Fintype μ] [DecidableEq μ] (O : ValuationSubring K) (A : Matrix μ μ K) (h : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

theorem w215508 {μ : Type} [DecidableEq μ] (p : K → Prop) (z : p 0) (o : p 1) (A : Matrix μ μ K) (h : ∀ i j, p (A i j)) (a b i j : μ) : p (A.updateRow a (Pi.single b 1) i j) := by
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [o, z, h i j]

end w675311.E.v342601
