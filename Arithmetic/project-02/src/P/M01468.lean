module
public import P.M04861
public import P.M33687

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

namespace w883088

theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w075495 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

end w883088

namespace w473788
variable {E K L L' R : Type} [Field E] [Field K] [Field L] [Field L'] [Algebra k E] [Algebra k K] [Algebra k L] [Algebra k L']
  [Algebra E K] [Algebra E L] [Algebra E L']

theorem v294081.w440010.trans {P : ω.v294081 K} {p : ω.v294081 L} {p' : ω.v294081 L'} (h : P.w440010 E p)
    (h' : p.w440010 E p') : P.w440010 E p' :=
  fun q e hq h0 => h' q e hq (h q e hq h0)

theorem v294081.w068481 [CommRing R] [Algebra E R] (i : R →ₐ[E] K) (hi : Function.Injective i)
    (φ : R →ₐ[E] L) {P : ω.v294081 K} {p : ω.v294081 L} (z : Fin (r + 1) → R) (hP : P.v753664 fun l => i (z l))
    (hp : p.v753664 fun l => φ (z l)) : P.w440010 E p := by
  intro q e hq h0
  obtain ⟨u, hu, hrep⟩ := hP.w317189 (v294081.w627354 P)
  rw [hrep, w883088.w465852 hq, w883088.w075495] at h0
  have h1 : aeval z q = 0 := hi (by rw [map_zero]; exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hu))
  obtain ⟨v, -, w534835⟩ := hp.w317189 (v294081.w627354 p)
  rw [w534835, w883088.w465852 hq, w883088.w075495, h1, map_zero,
    mul_zero]

theorem v294081.w440010.w196662 (hρ : v178736 ρ) {P : ω.v294081 K} {p : ω.v294081 L}
    (h : P.w440010 E p) : ∃ (b : Fin (r + 1)) (ξ : Fin (r + 1) → K) (x : Fin (r + 1) → L), P.v753664 ξ ∧ p.v753664 x ∧
      ω.w402805 b ξ ∧ ω.w402805 b x ∧ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  obtain ⟨b, x, hx, hpx⟩ := v294081.w940428 hρ p
  have w218222 : P.1.rep b ≠ 0 := h.v915263 (v294081.w627354 P) hpx (by rw [hx.2.1]; exact one_ne_zero)
  have w704338 : P.v753664 ((P.1.rep b)⁻¹ • P.1.rep) := (v294081.w627354 P).smul (inv_ne_zero w218222)
  have w529691 : ((P.1.rep b)⁻¹ • P.1.rep) b = 1 := by simp [w218222]
  refine ⟨b, _, x, w704338, hpx, ⟨hx.1, w529691, w704338.v754373 hρ⟩, hx, ?_⟩
  exact (v294081.w486827 w704338 hpx w529691 hx.2.1).1 h

theorem v294081.w440010.w025440 {P : ω.v294081 K} {p : ω.v294081 L} {ξ : Fin (r + 1) → K}
    {x : Fin (r + 1) → L} {b : Fin (r + 1)} (h : P.w440010 E p) (hP : P.v753664 ξ) (hp : p.v753664 x) (hξ : ξ b = 1)
    (hx : x b = 1) (ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x))) : p.w440010 E P := by
  rw [v294081.w486827 hp hP hx hξ]
  exact fun q hq => w883088.w570264 ξ x ((v294081.w486827 hP hp hξ hx).1 h) ht q hq

end w473788
end w387988.w430892
