import P.M63038
import P.M84306
set_option autoImplicit false

noncomputable section
namespace w258468.w712138.S
open Set TensorProduct MvPolynomial IntermediateField w258468.S
theorem w680848 (w532554 : w258468.S.w164187) (w609940 : w803620.w854589) (w401430 : w803620.w357598) : w258468.S.w305891 := by
  intro k _ ac _ L π ρ σ _ _ _ _ _ β i R Z w fg ir hR
  rintro _ ⟨p, ⟨mp, bp, w460362, ap, dp, gp⟩, rfl⟩
  obtain ⟨F, _, _, η, w983202, hη⟩ := gen Z ir.2.1 ir.2.2
  obtain ⟨L', _, _, _, _, j, fr⟩ := w401430.2 k L fg F
  have ld := (w401430.1 k F L' L j fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) fr).2.1
  have w512847 (r : MvPolynomial π k) : aeval η r = 0 ↔ ∀ s ∈ (fun x => (aeval x : MvPolynomial π k →ₐ[k] k)) '' Z, s r = 0 := (hη r).trans ⟨fun h _ ⟨x, m, q⟩ => q ▸ h x m, fun h x m => h _ ⟨x, m, rfl⟩⟩
  let a (o : Option (Option σ)) : MvPolynomial π k ⊗[k] L := ∑ l, X (i o l) ⊗ₜ β l
  have e1 (q : π → k) (o) : w456816 (aeval q) (.id k L) (a o) = ∑ l, q (i o l) • β l := by simp [a, w264005]
  have e2 (o) : w456816 (aeval η) j (a o) = ∑ l, η (i o l) • (j ∘ β) l := by simp [a, w264005]
  have w784294 (q : π → k) : w q = fun o => w456816 (aeval q) (.id k L) (a (some o)) / w456816 (aeval q) (.id k L) (a none) := funext fun o => by rw [e1, e1]; rfl
  obtain ⟨w', hw, w015945⟩ : ∃ w' : Option σ → L', (w' = w022064 (j ∘ β) fun o l => η (i o l)) ∧ w' = fun o => w456816 (aeval η) j (a (some o)) / w456816 (aeval η) j (a none) :=
    ⟨_, rfl, funext fun o => by rw [e2, e2]; rfl⟩
  have r (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) {ν : Type} [Fintype ν] {c : ν → L} (h : w287700 k (w q ∘ some) c) : w287700 F (w' ∘ some) (j ∘ c) := by
    rw [w784294] at h
    rw [w015945]
    exact w072722 ld w512847 ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) (a := fun s => a (some (some s))) h
  have a' : AlgebraicIndependent F (w' ∘ some) := w560915.1 (by simpa [Function.comp_def] using r p mp bp (w560915.2 ap))
  have w669257 : map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R ≠ 0 := fun z => w460362 (MvPolynomial.ext _ _ fun d => by
    rw [coeff_map]
    exact (hη _).1 ((coeff_map _ R d).symm.trans (congrArg (·.coeff d) z)) p mp)
  have z : aeval w' (map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R) = 0 := by
    rw [w015945]
    refine rel ld w512847 ⟨p, mp, rfl⟩ ((e1 p none).symm ▸ bp) R (forall_mem_image.2 fun q m n => ?_)
    rw [← w784294]
    exact hR q m (e1 q none ▸ n)
  obtain ⟨it, d⟩ := v201174 a' w669257 z
  replace d : w390524 F w' ≤ R.degreeOf none := d.trans (degreeOf_le_iff.2 fun m h => monomial_le_degreeOf _ (support_map_subset _ _ h))
  obtain ⟨C, hC⟩ := w609940 k F L' L j ac fg fr (adjoin F (range w')) (by
    subst hw
    exact w532554 k F L' L j ac fg fr π ρ σ β i p η (eq_top_iff.2 fun c _ => (mem_adjoin_range_iff k η c).2 (w983202 c)) (fun f h => (hη f).1 h p mp) bp ap
      (fun h => w669257 (algebraicIndependent_iff.1 h _ z)) (d.trans dp) gp)
  have key (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) (w039537 : map (eval q) R ≠ 0) (w564880 : AlgebraicIndependent k (w q ∘ some)) (dq : R.degreeOf none ≤ w390524 k (w q)) : adjoin k (range (w q)) = C :=
    eq (v201174 w564880 w039537 (hR q m n)).1 (fun o => by
      have := hC.le (subset_adjoin F _ (mem_range_self o))
      rw [w015945] at this
      rw [w784294]
      exact v509008 ld w512847 ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) w983202 this) fun ν _ c w871141 h =>
        (up it (fun n => hC.ge (subset_adjoin F _ (mem_image_of_mem j (w871141 n)))) (w209985 (r q m n (w535553 w564880 h)))).trans (d.trans dq)
  rintro _ ⟨q, ⟨w246276, w810407, w039537, w564880, dq, -⟩, rfl⟩
  exact (key p mp bp w460362 ap dp).trans (key q w246276 w810407 w039537 w564880 dq).symm
end w258468.w712138.S
