import P.M25476

noncomputable section

open MvPolynomial w439130.V.w052580 w439130.w633140

namespace w439130.w691679

variable {K : Type} [Field K] [Algebra ℂ K] {t : K}

def w490695 (ht : Transcendental ℂ t) (hK : IntermediateField.adjoin ℂ {t} = ⊤) : v827334 ℂ K where
  M := 1
  x := ![1, t]
  x_zero := rfl
  x_ne b := by
    have h : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
    fin_cases b <;> simp [h]
  w501751 := top_unique (hK.symm.le.trans (IntermediateField.adjoin.mono ℂ _ _ (Set.singleton_subset_iff.2 ⟨1, rfl⟩)))

theorem w487203 {A : Type} [CommRing A] [Algebra ℂ A] (G : MvPolynomial (Fin 2) ℂ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) G) := by
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w487038 (X : v827334 ℂ K) (y : Fin (X.M + 1) → ℂ) (l b : Fin (X.M + 1)) (hb : y b ≠ 0) :
    w271602 X (X.x l / X.x b) y (y l / y b) :=
  ⟨.X l, .X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa using hb, by simp, by simp⟩

theorem w738175 (ht : Transcendental ℂ t) (hK : IntermediateField.adjoin ℂ {t} = ⊤)
    {D : Fin 1 → Derivation ℂ K K} (hD : w101243 D ![t]) :
    w449565 (w490695 ht hK) (0 : Fin 2) D ![t] Set.univ Set.univ fun w => (![1, w 0] : Fin 2 → ℂ) := by
  let A : (Fin 1 → ℂ) →L[ℂ] Fin 2 → ℂ := ContinuousLinearMap.pi ![0, ContinuousLinearMap.proj 0]
  have hψ : (fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ)) = fun w => ![1, 0] + A w := by
    funext w i
    fin_cases i <;> simp [A]
  have hconst : ∀ (y : Fin 2 → ℂ) (c : ℂ), w271602 (w490695 ht hK) (algebraMap ℂ K c) y c := fun y c =>
    ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩
  refine ⟨hD, ⟨isOpen_univ, isOpen_univ⟩, ?_, fun w _ => ⟨⟨fun h => one_ne_zero (congrFun h (0 : Fin 2)),
    fun G _ _ hG => ?_⟩, rfl, trivial⟩, fun y _ _ hy => ⟨fun _ => y (1 : Fin 2), trivial, ?_⟩, fun C _ hC => ?_,
    fun w _ i => ?_, fun w _ i l => ?_⟩
  · exact hψ ▸ (contDiff_const.add A.contDiff).contDiffOn
  · have h := transcendental_iff.1 ht _ ((w487203 G t).symm.trans hG)
    exact (w487203 G (w 0)).trans (by rw [h, map_zero])
  · exact funext fun i : Fin 2 => by fin_cases i; exacts [hy.symm, rfl]
  · have hc : Continuous fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ) := hψ ▸ continuous_const.add A.continuous
    refine (hC.image (f := fun (y : Fin 2 → ℂ) (_ : Fin 1) => y 1) (by fun_prop)).of_isClosed_subset
      (isClosed_univ.inter (hC.isClosed.preimage hc)) fun w hw => ⟨_, hw.2, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    rfl
  · obtain rfl := Subsingleton.elim i 0
    have h := w487038 (w490695 ht hK) (![1, w 0] : Fin 2 → ℂ) (1 : Fin 2) (0 : Fin 2) one_ne_zero
    exact (congrArg₂ (fun r v => w271602 (w490695 ht hK) r (![1, w 0] : Fin 2 → ℂ) v) (div_one t) (div_one (w 0))).mp h
  · obtain rfl := Subsingleton.elim i 0
    have hf : fderiv ℂ (fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ)) w = A := hψ ▸ (A.hasFDerivAt.const_add _).fderiv
    have key : ∀ l : Fin 2, D 0 ((![1, t] : Fin 2 → K) l / 1) = algebraMap ℂ K (A (Pi.single 0 1) l) := fun l => by
      have h := hD.1 0 0
      fin_cases l
      · simp [A]
      · simpa [A] using h
    exact (congrArg₂ (fun r (B : (Fin 1 → ℂ) →L[ℂ] Fin 2 → ℂ) => w271602 (w490695 ht hK) r
      (![1, w 0] : Fin 2 → ℂ) (B (Pi.single 0 1) l)) (key l) hf).mpr (hconst _ _)

end w439130.w691679
