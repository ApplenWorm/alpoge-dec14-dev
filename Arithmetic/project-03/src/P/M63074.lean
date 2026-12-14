import P.M00775

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

section w084059
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def w084059 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem w740527 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (w084059 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [w084059, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem w128030 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    w084059 ℓ (F + G) = w084059 ℓ F + w084059 ℓ G := by
  ext b
  simp [w740527]

private theorem w675926 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    w084059 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [w740527, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem w392563 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    w084059 ℓ (map (algebraMap K L) F * G) = F * w084059 ℓ G := by
  classical
  ext b
  rw [w740527, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, w740527, ← Algebra.smul_def, map_smul, smul_eq_mul]

end w084059

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

omit [Fact p.Prime] in
private theorem w198864 (R : Type) [Field R] (c : R) : w199037 p dep R (C c) = C c := by
  rw [w199037, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem w492580 (l : ι) :
    map (algebraMap K L) ((w317477 p dep K l).coeff 0) = (w317477 p dep L l).coeff 0 := by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem w054521 (g : MvPolynomial ι K) :
    map (algebraMap K L) (w199037 p dep K g) = w199037 p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [w199037, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [w199037, aeval_X, map_pow, w492580]

omit [Fact p.Prime] in
private theorem w652646 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    w084059 ℓ (w199037 p dep L h) = w199037 p dep K (w084059 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) = C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [w675926, e L c, e K (ℓ c), map_mul, map_mul, w198864, w198864]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← w054521, mul_comm, w392563, ← monomial_zero', w675926, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, w128030, hf, hg, w128030, map_add]

private theorem w859784 (ℓ : L →ₗ[K] K) {c : ℝ} {Q : v129527 K dep} {x : v129527 L dep}
    (hx : x ∈ w652669 p c (map (algebraMap K L) Q)) : w084059 ℓ x ∈ w652669 p c Q := by
  suffices h : ∀ G : v129527 L dep, w084059 ℓ (G * x) ∈ w652669 p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [w308340, mul_comm, w392563]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show w084059 ℓ (0 : v129527 L dep) = 0 by ext b; simp [w740527]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, w128030]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem w966926 : w815987 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ w054075
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ w548977 p _ L 1 γ := by
    rw [w548977, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' w054075
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨w084059 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← w740527, e]
    rfl
  · rw [w740527, e, map_zero]
  · rw [← w652646]
    exact w859784 ℓ hmem

end w439130.w846084
