module
public import P.M50687

@[expose] public section

noncomputable section
namespace w439130.w979832.v174840
open MvPolynomial

namespace w244365

variable {m k : ℕ}

def w618560 (P : Fin k → MvPolynomial (Fin m) ℚ) :
    MvPolynomial (Fin (m + k)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval (Fin.append X P)

theorem w105829 (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin m) ℚ) :
    w618560 P (rename (Fin.castAdd k) f) = f := by
  simp [w618560, aeval_rename, Function.comp_def, Fin.append_left, aeval_X_left_apply]

theorem w128359 (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Function.Surjective (w618560 P) :=
  fun f => ⟨rename (Fin.castAdd k) f, w105829 P f⟩

theorem w481709 (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin (m + k)) ℚ) :
    f - rename (Fin.castAdd k) (w618560 P f) ∈
      Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i)) := by
  set J := Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))
  have h : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd k)).comp (w618560 P)) =
      Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [w618560, Fin.append_left]
    · simp only [AlgHom.comp_apply, w618560, aeval_X, Fin.append_right, Ideal.Quotient.mkₐ_eq_mk]
      symm
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  have := Ideal.Quotient.eq.mp this.symm
  exact this

theorem w357117 (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    w045757 I P = I.comap (w618560 P) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      simpa [Ideal.mem_comap, w105829] using hf
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [w618560, aeval_rename, Function.comp_def, Fin.append_left, Fin.append_right, aeval_X_left_apply]
  · intro f hf
    have hsplit : f = (f - rename (Fin.castAdd k) (w618560 P f)) + rename (Fin.castAdd k) (w618560 P f) := by
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (w481709 P f))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

def v594068 (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    (MvPolynomial (Fin (m + k)) ℚ ⧸ w045757 I P) ≃+* (MvPolynomial (Fin m) ℚ ⧸ I) :=
  (Ideal.quotEquivOfEq (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, w357117]; rfl :
      w045757 I P = RingHom.ker ((Ideal.Quotient.mk I).comp
        (w618560 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)))).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (w128359 P)))

end w244365

open w244365 in
theorem w961295 : w244365 := by
  intro m k I P
  refine ⟨?_, ringKrullDim_eq_of_ringEquiv (v594068 I P)⟩
  rw [w357117]
  constructor
  · intro h
    have hs : Function.Surjective
        (w618560 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) := w128359 P
    have hk : RingHom.ker (w618560 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) ≤
        I.comap (w618560 P) := fun x hx => by
      have hx' : w618560 P x = 0 := hx
      simp [Ideal.mem_comap, hx']
    have := Ideal.map_isPrime_of_surjective hs hk
    have e : Ideal.map (w618560 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)
        (I.comap (w618560 P)) = I := Ideal.map_comap_of_surjective _ hs I
    rwa [e] at this
  · intro h
    exact Ideal.comap_isPrime (w618560 P) I

end w439130.w979832.v174840
