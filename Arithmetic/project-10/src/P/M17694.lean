module
public import P.M79226

@[expose] public section

noncomputable section
namespace w439130.V.v878938.w657308.Field
open MvPolynomial w439130.V.v878938.w657308.Derivation w439130.V.v878938.w657308.v811615

variable {S : System} {lead : S.B → S.σ} {p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)} {K : Type} [Field K]
  [CharZero K] {f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K}

structure w567480 (S : System) (lead : S.B → S.σ) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Prop where
  w157087 : S.w892719 lead
  minimal : p ∈ ((w709150 S) lead).minimalPrimes
  w260363 : (w715026 S).det ∉ p
  ker : ∀ r, f r = 0 ↔ r ∈ p
  w348245 : w397534 f

namespace w567480
variable (hc : w567480 S lead p f)
include hc

theorem v292973 {r : MvPolynomial (S.σ ⊕ S.ν) ℚ} (hr : r ∈ (w709150 S) lead) : f r = 0 :=
  (hc.ker r).2 (hc.minimal.1.2 hr)

theorem w803807 (i : S.ν) : f ((w800363 S) i) = 0 :=
  hc.v292973 (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

theorem w910866 (s : S.σ) : f (X (.inl (lead (S.β (.inl s))))) = 1 :=
  sub_eq_zero.1 (by rw [← map_one f, ← map_sub]; exact hc.v292973 (Ideal.subset_span (Or.inr ⟨s, rfl⟩)))

theorem w980502 : f (w715026 S).det ≠ 0 := fun h => hc.w260363 ((hc.ker _).1 h)

def v466447 (t : S.v810589 lead) : Derivation ℚ K K :=
  (f (w715026 S).det)⁻¹ • w215283 ((w018731 S) t.1) hc.w348245 fun r hr => (hc.ker _).2
    (w943292 _ ((w571850 S) lead hc.w157087 t) hc.minimal ((hc.ker r).1 hr))

theorem w216301 (t : S.v810589 lead) (s : S.σ) : hc.v466447 t (f (X (.inl s))) = if t.1 = s then 1 else 0 := by
  simp only [v466447, Derivation.smul_apply, w592450, w812316, w635958, Sum.elim_inl,
    smul_eq_mul]
  by_cases h : t.1 = s
  · subst h; simp [inv_mul_cancel₀ hc.w980502]
  · simp [h, Ne.symm h]

theorem w181630 (E : Derivation ℚ K K) (hE : ∀ s, E (f (X (.inl s))) = 0) : E = 0 := by
  have w573381 : Matrix.mulVec (f.mapMatrix (w715026 S)) (fun j => E (f (X (.inr j)))) = 0 := by
    ext i
    have h0 := congrArg E (hc.w803807 i)
    rw [map_zero, w222028 f ((w800363 S) i), w936188, Fintype.sum_sum_type] at h0
    simp only [hE, mul_zero, Finset.sum_const_zero, zero_add] at h0
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w715026, Matrix.of_apply, w222028 f]
  have w557112 : (f.mapMatrix (w715026 S)).det ≠ 0 := by
    rw [← RingHom.map_det]; exact hc.w980502
  have w264725 : ∀ l, E (f (X l)) = 0 := by
    rintro (s | j)
    · exact hE s
    · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero w557112 w573381) j
  refine w767088 hc.w348245 E fun r => ?_
  rw [w222028 f r, w936188]
  simp [w264725]

omit hc in
abbrev w768681 (S : System) (lead : S.B → S.σ) : Fin (Fintype.card (S.v810589 lead)) ≃ S.v810589 lead :=
  (Fintype.equivFin _).symm

theorem w581924 :
    LinearIndependent K fun j => hc.v466447 (w768681 S lead j) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun E : Derivation ℚ K K => E (f (X (.inl (w768681 S lead i).1)))) hg
  simp only [w266822, w216301, Derivation.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hji
    rw [if_neg, mul_zero]
    intro h'
    exact hji ((w768681 S lead).injective (Subtype.ext h'))
  · intro h'; exact absurd hi h'

theorem w106603 : ⊤ ≤ Submodule.span K (Set.range fun j => hc.v466447 (w768681 S lead j)) := by
  intro E _
  have hE : E = ∑ j, E (f (X (.inl (w768681 S lead j).1))) • hc.v466447 (w768681 S lead j) := by
    rw [← sub_eq_zero]
    refine hc.w181630 _ fun s => ?_
    rw [Derivation.sub_apply, w266822]
    by_cases hs : lead (S.β (.inl s)) = s
    · have h1 := hc.w910866 s
      rw [hs] at h1
      simp [h1]
    · simp only [w216301]
      rw [Finset.sum_eq_single ((w768681 S lead).symm ⟨s, hs⟩)]
      · simp
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        apply hj
        rw [Equiv.eq_symm_apply]
        exact Subtype.ext h
      · simp
  rw [hE]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

def w720224 : Module.Basis (Fin (Fintype.card (S.v810589 lead))) K (Derivation ℚ K K) :=
  Module.Basis.mk hc.w581924 hc.w106603

theorem w266547 (j : Fin (Fintype.card (S.v810589 lead))) :
    hc.w720224 j = hc.v466447 (w768681 S lead j) :=
  Module.Basis.mk_apply _ _ _

end w567480

abbrev w818065 (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Type := {l : S.σ ⊕ S.ν // f (X l) ≠ 0}

def v812463 (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Fin (Nat.card (w818065 f) + 1) → K :=
  Fin.cons 1 fun i => f (X ((Finite.equivFin (w818065 f)).symm i).1)

theorem w100997 (l : S.σ ⊕ S.ν) (hl : f (X l) ≠ 0) :
    v812463 f ((Finite.equivFin (w818065 f) ⟨l, hl⟩).succ) = f (X l) := by
  simp [v812463]

namespace w567480
variable (hc : w567480 S lead p f)
include hc

theorem w121875 : IntermediateField.adjoin ℚ (Set.range (v812463 f)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := hc.w348245 y
  have h1 : ∀ l, f (X l) ∈ IntermediateField.adjoin ℚ (Set.range (v812463 f)) := by
    intro l
    by_cases hl : f (X l) = 0
    · rw [hl]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨_, w100997 l hl⟩
  have hmem : ∀ r, f r ∈ IntermediateField.adjoin ℚ (Set.range (v812463 f)) := by
    intro r
    rw [w222028 f r]
    induction r using MvPolynomial.induction_on with
    | C q => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ q
    | add r q hr hq => rw [map_add]; exact add_mem hr hq
    | mul_X r l hr => rw [map_mul, aeval_X]; exact mul_mem hr (h1 l)
  exact div_mem (hmem a) (hmem b)

def v908891 : w351061.Pair where
  K := K
  M := Nat.card (w818065 f)
  x := v812463 f
  x_zero := rfl
  x_ne := by
    intro b
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [v812463]
    · simpa [v812463] using ((Finite.equivFin (w818065 f)).symm i).2
  w501751 := hc.w121875
  n := Fintype.card (S.v810589 lead)
  w107538 := hc.w720224
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def v452872 : S.v827334 lead where
  P := hc.v908891
  X := fun l => f (X l)
  zero i := by
    show aeval (fun l => f (X l)) (S.ρ i) = 0
    rw [← (w135711 S), ← w222028 f]
    exact hc.w803807 i
  jacobian := by
    show (Matrix.of fun i j => aeval (fun l => f (X l)) (pderiv (.inr j) (S.ρ i))).det ≠ 0
    rw [← (w760376 S), ← w222028 f]
    exact hc.w980502
  w867146 := hc.w910866
  w734224 := by
    intro b
    refine Fin.cases (Or.inl ?_) (fun i => Or.inr ⟨((Finite.equivFin (w818065 f)).symm i).1, ?_⟩) b
    · exact hc.v908891.x_zero
    · show v812463 f i.succ = _
      exact Fin.cons_succ _ _ _
  coord := by
    intro l
    by_cases hl : f (X l) = 0
    · exact Or.inl hl
    · exact Or.inr ⟨(Finite.equivFin (w818065 f) ⟨l, hl⟩).succ, w100997 l hl⟩
  free := w768681 S lead
  dual := by
    intro j s
    have h := hc.w266547 j
    show hc.w720224 j (f (X (.inl s))) = _
    rw [h]
    exact hc.w216301 _ s

theorem w026673 {F : Type} [Field F] [CharZero F] (x : S.σ ⊕ S.ν → F)
    (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) →ₐ[ℚ] F,
      ∀ l, φ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = x l := by
  let g : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] K := aeval fun l => f (X l)
  have hg : ∀ r, g r = f r := fun r => (w222028 f r).symm
  have w441061 : ∀ a ∈ RingHom.ker g, aeval x a = 0 := by
    intro r hr
    apply hx
    rw [RingHom.mem_ker, hg] at hr
    exact (hc.ker r).1 hr
  have hadj : Algebra.adjoin ℚ (Set.range fun l => f (X l)) = g.range := Algebra.adjoin_range_eq_range_aeval ℚ _
  let e₁ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) ≃ₐ[ℚ] g.range :=
    Subalgebra.equivOfEq (Algebra.adjoin ℚ (Set.range fun l => f (X l))) g.range hadj
  let e₂ : (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ RingHom.ker g) ≃ₐ[ℚ] g.range := Ideal.quotientKerEquivRange g
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) w441061).comp (e₂.symm.toAlgHom.comp e₁.toAlgHom),
    fun l => ?_⟩
  have h1 : e₁ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = e₂ (Ideal.Quotient.mk _ (X l)) := by
    apply Subtype.ext
    simp [e₁, e₂, Ideal.quotientKerEquivRange, g]
  show Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) w441061 (e₂.symm (e₁ _)) = x l
  rw [h1, AlgEquiv.symm_apply_apply, Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk (RingHom.ker g) _ w441061).trans (by simp)

end w567480

end w439130.V.v878938.w657308.Field
