import P.M08415

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w062986 MvPolynomial

private theorem w801608 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (w474281 p i ξ) = w474281 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, w474281, w474281, w450989, w450989, map_pow,
    WittVector.map_coeff]

theorem w149343 (h : w909264) : w895309 := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← w592792 (fun l i => w360443 c (dep l) (w474281 p i (w300491.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, w907001 hc]) hM, v908241, map_prod]
  refine Finset.prod_congr rfl fun β _ => (w401133 c _ (gen dep K ν : v129527 K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : v129527 K dep →+* A).comp (C : K →+* v129527 K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : v129527 K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, w801608, RingHom.coe_coe, w728889]
  rfl

end w439130.w906888.w731238.w853034
