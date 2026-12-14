import P.M19882
import P.M64048

noncomputable section
namespace w439130.v240138
open w391727 w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

namespace w466644

theorem v134199 {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N] {x y : M} {x' y' : N}
    {G : k[X][Y]} (tr : Transcendental k x) (w069996 : Transcendental k x') (top : k⟮x, y⟯ = ⊤) (m : G.Monic)
    (hd : G.natDegree = finrank k⟮x⟯ M) (hG : aevalAeval x y G = 0) (hG' : aevalAeval x' y' G = 0) :
    ∃ φ : M →+* N, (∀ a, φ (algebraMap k M a) = algebraMap k N a) ∧ φ x = x' ∧ φ y = y' := by
  obtain ⟨_, _, _, _, e⟩ := w827145 tr
  have e' : ∀ p, algebraMap k[X] k⟮x⟯ p = tov393366 x p := fun p => (algebraMap k⟮x⟯ M).injective (by
    rw [w904811, ← IsScalarTower.algebraMap_apply, e])
  let j : k⟮x⟯ →+* N := IsFractionRing.lift (A := k[X]) (g := (aeval x').toRingHom)
    (transcendental_iff_injective.1 w069996)
  have hj : ∀ p, j (tov393366 x p) = aeval x' p := fun p => e' p ▸ IsFractionRing.lift_algebraMap _ p
  let _ := j.toAlgebra
  have r : aeval y (G.map (tov393366 x)) = 0 := by rw [w432504, hG]
  have i : IsIntegral k⟮x⟯ y := ⟨_, m.map _, r⟩
  have mp : G.map (tov393366 x) = minpoly k⟮x⟯ y :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (m.map _) (minpoly.dvd _ _ r) (by
      rw [m.natDegree_map, hd, ← finrank_top', ← w333897 top, adjoin.finrank i])
  have r' : aeval y' (minpoly k⟮x⟯ (adjoin.powerBasis i).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, ← mp, ← hG', w497040, aeval_def, eval₂_map, eval_map]
    congr 1
    exact RingHom.ext hj
  let φ : M →ₐ[k⟮x⟯] N := ((adjoin.powerBasis i).lift y' r').comp
    ((equivOfEq (w333897 top)).trans topEquiv).symm.toAlgHom
  have hφ : ∀ p : k[X], φ (aeval x p) = aeval x' p := fun p => by
    rw [← w904811, φ.commutes]; exact hj p
  exact ⟨φ, fun a => by simpa using hφ (C a), by simpa using hφ X, (adjoin.powerBasis i).lift_gen y' r'⟩

end w466644
open w466644

theorem w393220 (h : w360796) : v900284 := by
  intro K L _ _ _ _ _ _ W hW k M _ _ _ _ _ ψ x y G x' y' w020667 tr m top hG w069996 top' hd hG'
  obtain ⟨_, _, hb, -⟩ := h.basic K L W hW
  obtain ⟨fin, ⟨V, hV⟩, -⟩ := h.closure K L W hW x tr
  obtain ⟨_, -, mv, -⟩ := hb V
  have := IsLocalHom.of_surjective ψ w020667
  let e : ResidueField W ≃+* k := RingEquiv.ofBijective (ResidueField.lift ψ) ⟨RingHom.injective _, fun a => by
    obtain ⟨a, rfl⟩ := w020667 a
    exact ⟨residue W a, rfl⟩⟩
  have he : ∀ a, e (residue W a) = ψ a := fun _ => rfl
  have m' := (m.map (mapRingHom W.subtype)).map (aeval x : K[X] →ₐ[K] L).toRingHom
  have w328124 : y ∈ V.V := w414807 V.V m'.ne_zero (fun i => by
    simpa using (w426850 V hV.1 hV.1 (C (G.coeff i))).1) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _)
    ((w497040 x y _).symm.trans hG)
  have t := (mv x).1 hV
  obtain ⟨φ, c, ex, w445233⟩ : ∃ φ : M →+* V.v760515, (∀ a, φ (algebraMap k M a) = algebraMap _ _ (e.symm a)) ∧ φ x' = V.v040221 x ∧
      φ y' = V.v040221 y := by
    let _ := ((algebraMap (ResidueField W) V.v760515).comp e.symm.toRingHom).toAlgebra
    refine v134199 w069996 (w148549.2 fun ⟨a, ha⟩ => w148549.1 t ⟨_, ha⟩) top' (m.map _)
      ((m.natDegree_map _).trans hd) hG' ?_
    have := (w426850 V hV.1 w328124 G).2
    rw [hG, V.w156057, w240831] at this
    rw [w240831, this]
    congr 2
    exact RingHom.ext fun a => congrArg (algebraMap (ResidueField W) V.v760515) (e.symm_apply_eq.2 (he a).symm)
  let μ : v838904 k M (ResidueField W) V.v760515 := ⟨φ, e.symm, c⟩
  have rk : finrank (ResidueField W)⟮V.v040221 x⟯ V.v760515 = G.natDegree * μ.v957260 := by
    have := w670178 μ k⟮x'⟯.toSubfield
    rw [← w014092] at this
    rw [hd, ← ex]
    exact this
  have le := v259755 top tr (m.map _).ne_zero hG
  rw [m.natDegree_map] at le
  have sum := (h.frame K L W hW x tr).1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 hV), rk] at sum
  have pos : 0 < G.natDegree := by
    have := w275895 w069996
    rw [hd]; exact finrank_pos
  have d1 : μ.v957260 = 1 := le_antisymm (Nat.le_of_mul_le_mul_left (by omega) pos) μ.v625252
  rw [d1, mul_one] at sum
  have one : w037300 W x = {V} := Set.eq_singleton_iff_unique_mem.2 ⟨hV, fun V' hV' => by
    by_contra n
    obtain ⟨_, -, mv, -⟩ := hb V'
    have := w275895 ((mv x).1 hV')
    exact finrank_pos.ne' (Finset.sum_eq_zero_iff.1 (show ∑ V' ∈ fin.toFinset.erase V,
      finrank (ResidueField W)⟮V'.v040221 x⟯ V'.v760515 = 0 by omega) V' (Finset.mem_erase.2 ⟨n, fin.mem_toFinset.2 hV'⟩))⟩
  let e' := (RingEquiv.ofBijective φ ⟨φ.injective, μ.w425789.1 d1⟩).symm
  refine ⟨?_, V, e, e', one, w328124, (RingEquiv.symm_apply_eq _).2 ex.symm, (RingEquiv.symm_apply_eq _).2 w445233.symm, he,
    fun a => (RingEquiv.symm_apply_eq _).2 ((c _).trans (by rw [e.symm_apply_apply])).symm, by omega⟩
  obtain ⟨-, ⟨c, -⟩, hc⟩ := h.sections K L W hW x tr
  obtain ⟨c, -, hD, hE⟩ := hc c c (-1)
  have := h.w252323 K L W hW x tr c ∅ (by simp)
  rw [(v838904.v939934 d1).2.2.1]
  simpa [one, hD, hE, v005280.g] using this

end w439130.v240138
