import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w708563

theorem transfer {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (e : R ≃+* R') (ψ : A ≃+* A')
    (h : ∀ r, ψ (algebraMap R A r) = algebraMap R' A' (e r)) :
    (Module.Finite R' A' → Module.Finite R A) ∧
      (Algebra.FormallyUnramified R' A' → Algebra.FormallyUnramified R A) := by
  let : Algebra R R' := e.toRingHom.toAlgebra
  let : Algebra R A' := ((algebraMap R' A').comp e.toRingHom).toAlgebra
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ' : A ≃ₐ[R] A' := { ψ with commutes' := h }
  have hs : Function.Surjective (algebraMap R R') := e.surjective
  constructor
  · intro _
    have : Module.Finite R R' := Module.Finite.of_surjective (Algebra.linearMap R R') hs
    have : Module.Finite R A' := Module.Finite.trans R' A'
    exact Module.Finite.equiv ψ'.symm.toLinearEquiv
  · intro _
    have : Algebra.FormallyUnramified R R' :=
      Algebra.FormallyUnramified.of_surjective (Algebra.ofId R R') hs
    have : Algebra.FormallyUnramified R A' := Algebra.FormallyUnramified.comp R R' A'
    exact Algebra.FormallyUnramified.of_equiv ψ'.symm

end w708563

theorem w708563 : w000668 := by
  intro b w736285 w184031 F K _ _ _ _ g w O j hO hg ht hg0 T I hI hD
  obtain ⟨ι, μ, O', B, hdisc, w494166, hB, w477261, w387345, hfin, w916552⟩ := hD
  have e : O' = O.toSubring := Subring.ext fun a => (w494166 a).trans (hO a).symm
  subst e
  obtain ⟨V, φ, hfoc, hV⟩ := w184031 F K g w O j hO hg ht hg0 ι μ B hdisc hB w477261 w387345
  obtain ⟨w005232, -, -, -⟩ := w736285 F K g w O j hO hg ht V φ hfoc
  have hreg := (b.w160900 F K g j hg ht).1
  refine ⟨V, φ, hfoc, ?_⟩
  have hmem : ∀ c : v911682 O φ.1, j c.1 ∈ w801563 j := fun c =>
    (hreg _).2 ⟨c.1, ((w005232 c.1).1 c.2).1, rfl⟩
  have w597214 : ∀ c : v911682 O φ.1, (⟨j c.1, hmem c⟩ : w801563 j) ∈ B := fun c =>
    (hV c.1 _ rfl).2 ((w005232 c.1).1 c.2).2
  let w155750 : v911682 O φ.1 →+* B :=
    { toFun := fun c => ⟨⟨j c.1, hmem c⟩, w597214 c⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hinj : Function.Injective w155750 := fun x y hxy => by
    have := congrArg (fun z : B => z.1.1) hxy
    exact Subtype.ext (j.toRingHom.injective this)
  have hsurj : Function.Surjective w155750 := by
    intro z
    obtain ⟨f, hf, hfz⟩ := (hreg z.1.1).1 z.1.2
    have w118556 : f ∈ V := (hV f z.1 hfz).1 z.2
    exact ⟨⟨f, (w005232 f).2 ⟨hf, w118556⟩⟩, Subtype.ext (Subtype.ext hfz)⟩
  let ψ := RingEquiv.ofBijective w155750 ⟨hinj, hsurj⟩
  let J : Ideal (v911682 O φ.1) := (I.comap B.val).comap (ψ : v911682 O φ.1 →+* B)
  have w513829 : I.comap B.val = J.map (ψ : v911682 O φ.1 →+* B) :=
    (Ideal.map_comap_of_surjective (ψ : v911682 O φ.1 →+* B) ψ.surjective _).symm
  let Q := Ideal.quotientEquiv J (I.comap B.val) ψ w513829
  let e : O ≃+* O.toSubring :=
    { toFun := fun a => ⟨a.1, a.2⟩, invFun := fun a => ⟨a.1, a.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  have hc : ∀ r, Q (algebraMap O _ r) = algebraMap O.toSubring _ (e r) := by
    intro r
    show Q (Ideal.Quotient.mk J (algebraMap O _ r)) =
      Ideal.Quotient.mk (I.comap B.val) (algebraMap O.toSubring B (e r))
    rw [Ideal.quotientEquiv_mk]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    show j (algebraMap F K r.1) = algebraMap F _ r.1
    exact j.commutes r.1
  exact ⟨J, fun c => hI c.1 (ψ c).1 rfl, (w708563.transfer e Q hc).1 hfin,
    (w708563.transfer e Q hc).2 w916552⟩

end w439130.w285463
