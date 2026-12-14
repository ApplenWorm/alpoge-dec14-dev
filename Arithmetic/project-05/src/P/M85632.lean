module
public import P.M23553
public import P.M61191

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open MvPolynomial w439130.V.w052580 w439130.V.w618655 NumberField Height Module Filter w859968

def w947326 (H : MvPolynomial (Fin 2) ℤ) : w260135 := aeval ![(Polynomial.C Polynomial.X : w260135), Polynomial.X] H

theorem w972406 {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (H : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aevalAeval u v (w947326 H) = aeval ![u, v] H := by
  have := comp_aeval_apply (f := ![(Polynomial.C Polynomial.X : w260135), Polynomial.X])
    ((Polynomial.aevalAeval u v : w260135 →ₐ[ℚ] A).restrictScalars ℤ) H
  rw [AlgHom.restrictScalars_apply] at this
  rw [w947326, this]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w039471 : w462503 := by
  intro G w482950 K _ _ P s m φ hK hind hreg
  classical
  set a : Fin 4 → K := ![1, P.x, P.y, s] with ha
  have h0 : a 0 = 1 := rfl
  have hb := w038989 a h0
  let V := v439092 a h0
  let L := V.v777681
  let w := w223371 V (1 : ℚ) hb
  let T : Fin 2 → Fin (V.M + 1) := ![1, 2]
  let t : Fin 2 → L := fun l => w (some (T l))
  let e : L ≃+* K := RingEquiv.ofBijective (w019792 a h0) (w819349 a h0 hK)
  have he : ∀ o, e (w o) = o.elim 1 a := w218243 a h0 hb
  have het : ∀ l, e (t l) = ![P.x, P.y] l := fun l => by
    fin_cases l
    exacts [he (some 1), he (some 2)]
  have w703352 := w800022 P
  have htop : IntermediateField.adjoin ℚ (Set.range fun o => e (w o)) = ⊤ := by
    rw [eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl) <;> apply IntermediateField.subset_adjoin
    exacts [⟨some 1, he _⟩, ⟨some 2, he _⟩, ⟨some 3, he _⟩]
  have w990265 : (fun l => e (t l)) = ![P.x, P.y] := funext het
  have hq := fun i => w336825 e w htop (e.symm (φ i))
  have hr := fun o => w921815 e t (w o) (by rw [w990265]; exact w703352.isAlgebraic.isAlgebraic _)
  obtain ⟨g, w998494, hgr, hgq⟩ :=
    ((eventually_ge_atTop (V.M + m)).and ((eventually_all.2 hr).and (eventually_all.2 hq))).exists
  have hS := w998951 (Fin 2) (G g)
  let w357067 : Finset (MvPolynomial (Fin 2) ℤ) := hS.toFinset.filter (· ≠ 0)
  have w512847 := P.independent.restrictScalars (algebraMap ℤ ℚ).injective_int
  refine ⟨∏ H ∈ w357067, w947326 H, fun h => ?_, fun F _ _ => ?_⟩
  · have := congrArg (Polynomial.aevalAeval P.x P.y) h
    rw [map_zero, map_prod] at this
    obtain ⟨H, hH, hz⟩ := Finset.prod_eq_zero_iff.1 this
    rw [w972406] at hz
    exact (Finset.mem_filter.1 hH).2 (w512847.eq_zero_of_aeval_eq_zero H hz)
  have hθ : IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ := eq_top_iff.2 fun q _ => by
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {(1 : ℚ)}) q
  set H₀ : ℝ := G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  refine (Set.Finite.pi (t := fun _ : Fin 3 => {z : F | logHeight₁ z ≤ H₀}) fun _ => hfin).subset ?_
  rintro p ⟨w718960, w487474⟩
  rw [Set.mem_univ_pi]
  intro j
  let x : Fin (V.M + 1) → F := Fin.cons 1 p
  have w167635 : V.w884527 x := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), fun R hR => ?_⟩
    have hR' : aeval ![P.x, P.y, s] (aeval (Fin.cons 1 X : Fin 4 → MvPolynomial (Fin 3) ℚ) R) = 0 :=
      (w752311 ![P.x, P.y, s] R).trans (w351453 a R hR)
    exact (w752311 p R).symm.trans (w718960 _ hR')
  rcases w482950 g ℚ 1 V 0 hb 2 m T (fun i => e.symm (φ i)) hθ w998494
      (w111149 e (by rw [← w990265] at w703352; exact w703352.1)) hgr hgq
      (w906707 P e t het m φ hind hreg) F x w167635 one_ne_zero with ⟨H, w152520, w954584, w387121⟩ | hineq
  · exfalso
    have hxy : (fun l => x (T l) / x 0) = ![p 0, p 1] := funext fun l => by fin_cases l <;> exact div_one _
    rw [hxy] at w387121
    rw [map_prod] at w487474
    have hmem : H ∈ w357067 := Finset.mem_filter.2 ⟨hS.mem_toFinset.2 w954584, w152520⟩
    exact Finset.prod_ne_zero_iff.1 w487474 H hmem (by rw [w972406]; exact w387121)
  · have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hd] at hineq
    exact (w439130.V.w159965.w244254       p j).trans hineq

end w439130.v648205.w308999
