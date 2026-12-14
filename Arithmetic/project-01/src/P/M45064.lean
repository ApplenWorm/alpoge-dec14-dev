import P.M45289

set_option autoImplicit false

noncomputable section

open MvPolynomial IsLocalRing

namespace w675311.E

theorem w949959 : v119115 → w990209 → w236131 → w963990 → w639657 := by
  rintro w537204 - w603763 ⟨c, cc, st⟩
  refine ⟨c, cc, fun σ s N n d a b L _ _ F l a0 w281695 => ⟨(st σ).1, fun O w972854 ⟨pr, w457948⟩ => ?_⟩⟩
  have hq := (st σ).2 s N n d a b
  generalize c σ = q at hq w972854
  obtain ⟨F₀, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := F)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, pr.1 α⟩, rfl⟩
  have e : (w001567 d (map O.subtype F₀)).comap (map O.subtype) = v609327 (gen (w553143 d F₀)) := Ideal.ext fun f => by
    rw [w457948.cut, show {g | g ∈ (w001567 d (map O.subtype F₀)).comap (map O.subtype) ∧ g.IsHomogeneous d} =
      (Submodule.span O (Set.range (w553143 d F₀)) : Set (v288669 N O)) from Set.ext fun g => (w603763 s N n d a b L O F₀ w281695 pr g).symm,
      show Ideal.span (Submodule.span O (Set.range (w553143 d F₀)) : Set (v288669 N O)) = gen (w553143 d F₀) from
        Submodule.span_span_of_tower O (v288669 N O) _]
    rfl
  rw [e] at w457948
  have un : ∀ y : O, O.valuation (y : L) = 1 → residue O y ≠ 0 := fun y h =>
    (residue_ne_zero_iff_isUnit y).2 ((O.valuation_eq_one_iff y).2 h)
  have mp := (w537204.w547636 s N O F₀).2.2.2.2.2.1 _ (residue O)
  refine ⟨F₀, rfl, fun k _ φ x o => ?_, ?_⟩
  · obtain ⟨r, γ, hc⟩ := w457948.canonical
    obtain ⟨w, c, w247127, w187560, -⟩ := (((w537204.sat N O _).2.2.2.2.2.1 n a b r γ).1 hc).2 k φ x o.1 o.2
    exact ((((w537204.gen N O _ _).1 k φ x).2 o).2 n w ⟨w247127, w187560⟩).2.1
  · have e2 : v609327 ((v609327 (gen (w553143 d F₀))).map (map (residue O))) = w001567 d (map (residue O) F₀) := by
      obtain ⟨t, -, ht⟩ := (w537204.w553143 s N d).1
      rw [w001567, show w553143 d (map (residue O) F₀) = w910061 (residue O) (w553143 d F₀) from _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
        rw [ht, w910061, coeff_map, coeff_map, ht], ((w537204.gen N O _ _).2.2.2 _ (residue O)).1]
      exact le_antisymm (((w537204.sat N _ _).2.2.1 _ ((w537204.sat N O _).2.2.2.2.2.2 _ (residue O)).1).trans (w537204.sat N _ _).2.1.le)
        ((w537204.sat N _ _).2.2.1 _ (Ideal.map_mono (w537204.sat N O _).1))
    obtain ⟨I, hI⟩ := hq (ResidueField O) (map (residue O) F₀) (by omega)
      (map_natCast (residue O) q ▸ un q ((congrArg O.valuation (map_natCast O.subtype q)).trans w972854)) a0 w281695.pos
      (mp.2.2.2.2 d ((support_map_of_injective F₀ O.subtype_injective).ge.trans w281695.w248965)) (fun z => by
        obtain ⟨α, h⟩ := pr.2
        rw [coeff_map] at h
        refine un _ h ((coeff_map _ _ _).symm.trans ?_)
        rw [z]
        rfl)
      (e2 ▸ ((w537204.sat N O _).2.2.2.2.2.2 _ (residue O)).2.2.2.2 n d a b w457948)
    rw [mp.2.2.1] at hI
    exact ⟨I, (residue_ne_zero_iff_isUnit _).1 fun z => hI ((RingHom.map_det _ _).symm.trans z)⟩

end w675311.E
