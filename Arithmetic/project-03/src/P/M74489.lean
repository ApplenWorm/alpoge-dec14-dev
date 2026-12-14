module
public import P.M50270
public import P.M67321

@[expose] public section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
  {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι)

private theorem w348507 {m : ℕ} {G : MvPolynomial ι B} (hG : G.IsHomogeneous m) :
    aeval (fun a => (w270602 B T hy o a : T ⊗[B] w208618 B y)) (map (algebraMap B T) G) =
      1 ⊗ₜ w342159 B y o m ⟨aeval y G, w771575.2 ⟨G, hG, rfl⟩⟩ := by
  rw [aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply (R := B) (A := T)]
  refine ((comp_aeval_apply (f := fun a => (w475831 B hy o a : w208618 B y)) _ G).symm.trans ?_)
  congr 1
  refine Subtype.ext ?_
  rw [← Subalgebra.coe_val, comp_aeval_apply]
  change aeval (fun a => y a / y o) G = aeval y G / y o ^ m
  simp_rw [div_eq_inv_mul, w306198 hG, inv_pow]

private theorem w570364 (m : ℕ) (z : T ⊗[B] w208618 B y) :
    z ∈ LinearMap.range ((w342159 B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (w270602 B T hy o a : T ⊗[B] w208618 B y)) G = z := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul t s =>
      obtain ⟨_, hs⟩ := s
      obtain ⟨G, hG, rfl⟩ := w771575.1 hs
      refine ⟨C t * map (algebraMap B T) G, (hG.map _).C_mul t, ?_⟩
      rw [map_mul, aeval_C, w348507 hy o hG, LinearMap.baseChange_tmul,
        ← Algebra.smul_def, smul_tmul', smul_eq_mul, mul_one]
    | add w w' hw hw' =>
      obtain ⟨G, hG, w089497⟩ := hw
      obtain ⟨G', hG', w778660⟩ := hw'
      exact ⟨G + G', hG.add hG', by rw [map_add, w089497, w778660, map_add]⟩
  · rintro ⟨G, hG, rfl⟩
    rw [G.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hm : (monomial d (1 : B)).IsHomogeneous m := isHomogeneous_monomial 1 <| by
      rw [Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.1 hd)
    rw [← mul_one (G.coeff d), ← C_mul_monomial, map_mul, aeval_C, ← map_one (algebraMap B T),
      ← map_monomial, w348507 hy o hm, ← Algebra.smul_def, smul_tmul', smul_eq_mul,
      mul_one, ← LinearMap.baseChange_tmul]
    exact LinearMap.mem_range_self _ _

theorem w498132 : w786793 := by
  intro B K ι T _ _ _ _ _ y hy o m z
  refine ⟨w570364 hy o m z, fun hz c => ?_⟩
  obtain ⟨G, hG, rfl⟩ := (w570364 hy o m z).1 hz
  rw [← w306198 hG, w709580, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, by simp [mul_comm]⟩

end w439130.w611278.w141474
