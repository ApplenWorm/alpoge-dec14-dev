import P.M94421
import P.M27544

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

open w490561 in
theorem w931035 (h : w233325) : w478512.v622112 := by
  classical
  intro Φ y hy
  obtain ⟨χ, hχ⟩ := Φ.w196662 y
  obtain ⟨u, hu⟩ := ((w519636.w237478 _).2.2 χ y hχ).1 hy
  obtain ⟨N, hN⟩ := w519636.w637811 _ _ χ.δ χ.w829620 u
  refine ⟨_, χ.ι u, N, hu, fun K L _ _ _ _ d S hq => ?_⟩
  have mU := Φ.X.basicOpen_le _ hq
  obtain ⟨t, ρ, -, r1, r2, w080042⟩ := w815136 w519636 _ χ.tow558414 _ _ _ _ S.base mU
  have un : w784698 (v586620 S.q) (χ.ι (χ.δ u)) := ((w519636.w546907 _).2.2 _ χ.mem _ _ mU).2.2 hq
  have ne := (v050325 (r1 _)).2 un
  refine ⟨ρ u, r1 u, ?_, fun top => hN K L t ρ ⟨r2, w080042.trans top⟩ ne, ?_⟩
  · obtain ⟨γ, hγ⟩ := h.w762991 K L Φ d S
    obtain ⟨w586492, -, g2, -⟩ := hγ _ specializes_rfl
    have w145921 := ((w273237 w519636 Φ.tow945100).2.2 _).2.2 S.off
    have w198004 := w262505 (w262505 un (χ.unit _ mU)) w145921
    obtain ⟨e', he⟩ := ex w198004.2.1
    have c0 := (w519636.w859975 Φ.tow919280 (v586620 S.q)).1
    have := g2 _ _ _ _ ((χ.slope u).trans (congrArg (· • Φ.θ) (by
      have := w145921.1
      simp only [w945100.v222264]
      field_simp))) (r1 u) he
    intro z
    rw [z, zero_pow Φ.pos.ne'] at this
    exact pow_ne_zero _ (mul_ne_zero ((v050325 he).2 w198004) w586492) this.symm
  · obtain ⟨n, P, -⟩ := χ.w829620
    refine ⟨Finset.univ.image (ρ ∘ P.val), (subset_adjoin K _).trans (w080042.ge.trans (adjoin_le_iff.2 ?_)), ?_⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := P.aeval_val_surjective b
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, show ρ (algebraMap _ _ a) = _ from RingHom.congr_fun r2 a]
        exact IntermediateField.algebraMap_mem _ _
      | add p p' a b => rw [map_add, map_add]; exact add_mem a b
      | mul_X p i a =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X]
        exact mul_mem a (subset_adjoin K _ (by simp))
    · let M := adjoin K (Set.range ρ)
      let ρ' : χ.B →+* M := ρ.codRestrict M fun b => subset_adjoin K _ ⟨b, rfl⟩
      have fin := (hN K M t ρ' ⟨RingHom.ext fun a => Subtype.ext (RingHom.congr_fun r2 a), lift_injective M (by
        rw [lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)⟩ fun z => ne (congrArg Subtype.val z)).1
      have e0 : K⟮ρ' u⟯.map M.val = K⟮ρ u⟯ := by rw [adjoin_map]; simp [ρ']
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (Algebra.IsAlgebraic.isAlgebraic (R := K⟮ρ' u⟯) (ρ' (P.val i))).ringHom_of_comp_eq
        ((K⟮ρ' u⟯.equivMap M.val).trans (equivOfEq e0)).toRingEquiv.toRingHom M.val.toRingHom (RingHom.injective _) rfl

end w439130.v240138.w478512
