module
public import P.M11438
public import P.M20996

@[expose] public section

noncomputable section
namespace w439130.V.v878938.w657308.v811615
open MvPolynomial w439130.V.v878938.w657308.Derivation

theorem w266822 {ι A : Type} [CommRing A] [Algebra ℚ A] (s : Finset ι) (g : ι → A)
    (D : ι → Derivation ℚ A A) (y : A) : (∑ j ∈ s, g j • D j) y = ∑ j ∈ s, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

variable (S : System) (lead : S.B → S.σ)

def w800363 (i : S.ν) : MvPolynomial (S.σ ⊕ S.ν) ℚ := map (algebraMap ℤ ℚ) (S.ρ i)

def w709150 : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Ideal.span (Set.range (w800363 S) ∪ Set.range fun s : S.σ => X (.inl (lead (S.β (.inl s)))) - 1)

def w715026 : Matrix S.ν S.ν (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Matrix.of fun i j => pderiv (.inr j) ((w800363 S) i)

def w635958 (t : S.σ) : S.σ ⊕ S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ :=
  Sum.elim (fun s => if s = t then (w715026 S).det else 0)
    (-(Matrix.mulVec (w715026 S).adjugate fun i => pderiv (.inl t) ((w800363 S) i)))

def w018731 (t : S.σ) : Derivation ℚ (MvPolynomial (S.σ ⊕ S.ν) ℚ) (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  ∑ l, (w635958 S) t l • pderiv l

theorem w065247 (t : S.σ) (q : MvPolynomial (S.σ ⊕ S.ν) ℚ) :
    (w018731 S) t q = ∑ l, (w635958 S) t l * pderiv l q :=
  w266822 _ _ _ _

theorem w812316 (t : S.σ) (l : S.σ ⊕ S.ν) : (w018731 S) t (X l) = (w635958 S) t l := by
  rw [w065247]
  simp [pderiv_X, Pi.single_apply]

theorem w783708 (t : S.σ) (i : S.ν) : (w018731 S) t ((w800363 S) i) = 0 := by
  have h : Matrix.mulVec (w715026 S) (Matrix.mulVec (w715026 S).adjugate fun i => pderiv (.inl t) ((w800363 S) i)) =
      (w715026 S).det • fun i => pderiv (.inl t) ((w800363 S) i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : ∀ w : S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ,
      Matrix.mulVec (w715026 S) w = (w715026 S).det • (fun i => pderiv (.inl t) ((w800363 S) i)) →
      ∑ x, w x * pderiv (.inr x) ((w800363 S) i) = (w715026 S).det * pderiv (.inl t) ((w800363 S) i) := by
    intro w hw
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [w065247, Fintype.sum_sum_type]
  simp only [w635958, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
  rw [key _ h]
  ring

theorem w480761 (hl : S.w892719 lead) (t : S.v810589 lead) (s : S.σ) : lead (S.β (.inl s)) ≠ t.1 := by
  intro h
  apply t.2
  have := hl s
  rw [h] at this
  rw [this, h]

theorem w571850 (hl : S.w892719 lead) (t : S.v810589 lead) :
    ∀ a ∈ (w709150 S) lead, (w018731 S) t.1 a ∈ (w709150 S) lead := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · rw [w783708]; exact zero_mem _
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, w812316]
      simp only [w635958, Sum.elim_inl, if_neg ((w480761 S) lead hl t s)]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

theorem w760376 {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) :
    aeval x (w715026 S).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [w715026, w800363, pderiv_map, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [aeval_map_algebraMap]

theorem w135711 {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) (i : S.ν) :
    aeval x ((w800363 S) i) = aeval x (S.ρ i) := by
  rw [w800363, aeval_map_algebraMap]

end w439130.V.v878938.w657308.v811615
