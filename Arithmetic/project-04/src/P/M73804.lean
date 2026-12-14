import P.M92971
import P.M99259
import P.M46121
import P.M91081
set_option autoImplicit false
open MvPolynomial IntermediateField w955610 E291425 w930540 w077334.w618655
open Module (finrank)
open w744256 (v154339)
open w456828 (Le w560616 w718892 w161764 w938509)
open w456828.B.Z (w122795 w979580 w788286)
open Fintype (card)
open scoped Classical
noncomputable section
namespace w756626.K

namespace w356661
theorem w446492 (k F : Type) {L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree := by
  have i : IsIntegral F c := IsAlgebraic.isIntegral ⟨q, q0, h⟩
  have := adjoin.finiteDimensional i
  have : FiniteDimensional k F⟮c⟯ := Module.Finite.trans F _
  have : IsScalarTower k F⟮c⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have a : (minpoly k (AdjoinSimple.gen F c)).natDegree ≤ finrank k F⟮c⟯ := minpoly.natDegree_le _
  have b : minpoly k c = minpoly k (AdjoinSimple.gen F c) :=
    minpoly.algebraMap_eq (algebraMap F⟮c⟯ L).injective (AdjoinSimple.gen F c)
  rw [← Module.finrank_mul_finrank k F F⟮c⟯, adjoin.finrank i, ← b] at a
  exact a.trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c q0 h)))
theorem w242273 {k L : Type} [Field k] [Field L] [Algebra k L] (F : IntermediateField k L) [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree :=
  w446492 k F c q q0 h

variable {τ : Type} {g : ℕ} {w : τ → w687479} {H : MvPolynomial (Option τ) ℤ}
theorem v057790 (hb : v992012 g H) : w596923 g (optionEquivLeft ℤ τ H) :=
  ⟨by rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ _).trans hb.1, w122795 hb⟩
theorem nz (hw : ¬ w536890 g w) (h0 : H ≠ 0) (hb : v992012 g H) :
    (optionEquivLeft ℤ τ H).map (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] w687479).toRingHom ≠ 0 := fun h => by
  refine hw ⟨(optionEquivLeft ℤ τ H).coeff (optionEquivLeft ℤ τ H).natDegree,
    Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0), w122795 hb _, ?_⟩
  have := Polynomial.coeff_map (p := optionEquivLeft ℤ τ H) (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] w687479).toRingHom
    (optionEquivLeft ℤ τ H).natDegree
  rw [h, Polynomial.coeff_zero] at this
  exact this.symm
theorem w361913 [Fintype τ] (hw : ¬ w536890 g w) (c : card τ ≤ g) :
    ∃ s : Finset w687479, s.card ≤ w456828.T 12 g ∧ ∀ a, a ∈ s ↔ w854558 g w a := by
  have c0 := w456828.B.w472507.w074208 (Option τ) g
  have f := Set.finite_of_encard_le_coe c0
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_option] at c0
  have t0 : g + (card τ + 1) ≤ w456828.T 2 g := w560616 2 0 ((Le.v570375 (w718892 0 le_rfl)).add ((Le.v570375 (w718892 0 c)).add Le.v952775))
  have t : w456828.T 8 (g + (card τ + 1)) ≤ w456828.T 11 g := w161764 (w938509 t0)
  refine ⟨(f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map
    (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] w687479).toRingHom).roots.toFinset).filter (w854558 g w),
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (w560616 1 11 ((Le.v570375 (c0.trans t)).mul (Le.v570375 (w718892 11 le_rfl))))),
    fun a => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (v057790 (f.mem_toFinset.1 m)).1))
  · obtain ⟨H, h0, hb, he⟩ := h
    refine Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (nz hw h0 hb), Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (w788286 a w H).trans he
theorem v957260 (F : IntermediateField ℚ w687479) [FiniteDimensional ℚ F] (hw : ¬ w536890 g w) (m : ∀ t, w t ∈ F) {a : w687479}
    (h : w854558 g w a) : (minpoly ℚ a).natDegree ≤ finrank ℚ F * g := by
  obtain ⟨H, h0, hb, he⟩ := h
  have e : (algebraMap F w687479).comp (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom =
      (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] w687479).toRingHom := ringHom_ext' (RingHom.ext_int _ _) fun i => by
    show algebraMap F w687479 (aeval (fun t => (⟨w t, m t⟩ : F)) (X i : MvPolynomial τ ℤ)) = aeval w (X i : MvPolynomial τ ℤ)
    rw [aeval_X, aeval_X]; rfl
  refine (w242273 F a ((optionEquivLeft ℤ τ H).map (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom)
    (fun z => nz hw h0 hb ?_) ?_).trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le.trans (v057790 hb).1))
  · rw [← e, ← Polynomial.map_map, z, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, e]
    exact (w788286 a w H).trans he
theorem w405061 (F : IntermediateField ℚ w687479) (fd : FiniteDimensional ℚ F) (r : finrank ℚ F ≤ w456828.T 12 g) {a : w687479} (u : a ∈ F)
    (h : v154339 a ≤ g) : w536022 (w456828.T 20 g) a := by
  haveI w086941 : NumberField F := { to_finiteDimensional := fd }
  have hq : ∀ x : F, v154339 x.1 = Height.logHeight₁ x / finrank ℚ F := w744256.w570065.w894305 ⟨F, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have ev : ∀ (x : F) (p : Polynomial ℤ), Polynomial.aeval x.1 p = (Polynomial.aeval x p).1 :=
    Polynomial.aeval_algHom_apply (algebraMap F w687479).toIntAlgHom
  obtain ⟨p, a0, a1, a2, a3⟩ := w495262.v037707 (K := F) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
  exact w979580 (w495262.w324344 ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩)
    (w560616 1 19 ((Le.v570375 le_rfl).add Le.v952775))
end w356661
open w356661
theorem w617402 : w318483 := by
  have i : ∀ a : w687479, IsIntegral ℚ a := fun a => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine ⟨fun g a d h => (w405061 ℚ⟮a⟯ (adjoin.finiteDimensional (i a)) (w718892 12 ((adjoin.finrank (i a)).trans_le d))
    (mem_adjoin_simple_self ℚ a) h).mono (w545763 (w187501 0 g)), fun Ω τ _ _ _ _ G M g hG hy => ?_⟩
  obtain ⟨w086941, r, -⟩ := (w930540.v952775 g).2.2.2.2.2.2
  have fd : FiniteDimensional ℚ (w036667 g) := w086941.to_finiteDimensional
  by_cases c : card τ ≤ g
  swap
  · exact ⟨⟨w036667 g, fd⟩, r.trans (w545763 (w187501 1 g)), fun a h => absurd h.1 c⟩
  have w139606 : g ≤ G := (w187501 1 g).trans hG
  have hw : ¬ w536890 g fun t => M.val (M.y t) := fun h => M.gen (w979580 h w139606)
  obtain ⟨s, sc, hs⟩ := w361913 hw c
  have V := w930540.w678027.val Ω τ G M
  have key : ∀ a, w117227 M.y g a → w854558 g (fun t => M.val (M.y t)) (M.val a) := fun a h => by
    obtain ⟨H, h0, hb, he⟩ := h.2
    have e := ((V.2.1 (Option τ) (fun o => o.elim a M.y) fun o => by cases o; exacts [(V.1 g a w139606 h).1, M.pt _]).2 H).2
    have e' : (fun o : Option τ => o.elim (M.val a) fun t => M.val (M.y t)) = fun l : Option τ => M.val (l.elim a M.y) := by
      funext o; cases o <;> rfl
    refine ⟨H, h0, hb, ?_⟩
    rw [e']
    exact e.symm.trans ((congrArg M.val he).trans (M.spec 0 0 (by simp)))
  have q : ∀ z ∈ s, ∃ q : Polynomial ℚ, q ≠ 0 ∧ q.natDegree ≤ w456828.T 15 g * g ∧ Polynomial.aeval z q = 0 := fun z m =>
    ⟨minpoly ℚ z, minpoly.ne_zero (i z), (v957260 (w036667 g) hw hy ((hs z).1 m)).trans (Nat.mul_le_mul_right _ r), minpoly.aeval ℚ z⟩
  have t : (w456828.T 15 g * g) ^ s.card ≤ w456828.T 18 g :=
    w560616 3 15 (((Le.v570375 le_rfl).mul (Le.v570375 (w718892 15 le_rfl))).pow (Le.v570375 (w161764 sc)))
  have t2 : 2 * g + 2 ≤ w456828.T 2 g := w560616 2 0 ((Le.mul Le.v952775 (Le.v570375 (w718892 0 le_rfl))).add Le.v952775)
  have w823203 : 2 * g + 2 ≤ U 1 g := t2.trans (w545763 (w187501 0 g))
  refine ⟨⟨adjoin ℚ (s : Set w687479), finiteDimensional_adjoin fun z _ => i z⟩,
    ((w495262.v301926 s q).trans t).trans (w545763 (w187501 1 g)), fun a h => ⟨subset_adjoin ℚ _ ((hs _).2 (key a h)), ?_⟩⟩
  obtain ⟨H, h0, hb, he⟩ := key a h
  refine ((w930540.w514559.2 τ g fun t => M.val (M.y t)).2 _ _ (v057790 hb) (nz hw h0 hb) ((w788286 _ _ H).trans he)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast w823203) ?_)
  exact add_nonneg (Finset.sum_nonneg fun l _ => (w930540.w514559.1 _ 0).1) zero_le_one
end w756626.K
