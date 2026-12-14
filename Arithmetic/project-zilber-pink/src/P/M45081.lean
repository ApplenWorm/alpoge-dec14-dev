import Mathlib
import P.M62824
import P.M81519

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L.w799779

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {w131897 w742685 : Type} [Field w131897] [Field w742685] [DecidableEq w131897] [DecidableEq w742685]
  (φ : w131897 →+* w742685) (l : w131897)
  (m : (w651222 l).toAffine.Point →+ (w651222 (φ l)).toAffine.Point)

def w661160 : Prop :=
  ∀ (x y : w131897) (h : (w651222 l).toAffine.Nonsingular x y),
    ∃ h' : (w651222 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem w774451 (hm : w661160 φ l m) (P : (w651222 l).toAffine.Point) : w972207 (m P) = φ (w972207 P) := by
  cases P with
  | zero =>
    show w972207 (m 0) = φ (w972207 (0 : (w651222 l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem w847061 (hinj : Function.Injective m) (C : AddSubgroup (w651222 l).toAffine.Point) :
    w571884 (φ l) (C.map m) = m '' w571884 l C := by
  simp only [w571884, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem w501323 (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] : (w571884 l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (w651222 l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem w770776 (x : w131897) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem w984614 (x : w131897) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem v003874 (hm : w661160 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (g : w131897 → w131897) (g' : w742685 → w742685)
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ w571884 (φ l) (C.map m), g' (w972207 T) = φ (∑ᶠ T ∈ w571884 l C, g (w972207 T)) := by
  rw [w847061 φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ w571884 l C, g (w972207 T)) = (φ : w131897 →+ w742685) (∑ᶠ T ∈ w571884 l C, g (w972207 T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (w501323 l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [w774451 φ l m hm, hg]
  rfl

theorem w732177 (hinj : Function.Injective m) (C : AddSubgroup (w651222 l).toAffine.Point) :
    v121985 (φ l) (C.map m) = v121985 l C :=
  AddSubgroup.card_map_of_injective hinj

theorem w586101 (hm : w661160 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (i : Fin 5) :
    w219778 (φ l) (C.map m) i = φ (w219778 l C i) := by
  have hsx : w986635 (φ l) (C.map m) = φ (w986635 l C) :=
    v003874 φ l m hm hinj C id id (fun _ => rfl)
  have w038255 : v379739 (φ l) (C.map m) = φ (v379739 l C) := by
    unfold v379739
    exact v003874 φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (w984614 φ l)
  have w342257 : v405800 (φ l) (C.map m) = φ (v405800 l C) := by
    unfold v405800
    exact v003874 φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, w770776 φ l, w984614 φ l])
  have ho : ((v121985 (φ l) (C.map m) : ℕ) : w742685) = φ (v121985 l C : w131897) := by
    rw [w732177 φ l m hinj C, map_natCast]
  have w158765 : v150566 (φ l) = φ (v150566 l) := by simp [v150566]
  fin_cases i
  · rfl
  · simp [w219778, a, map_div₀, map_ofNat]
  · simp only [w219778, P, p]
    rw [hsx, ho, w158765]; simp [map_div₀, map_ofNat]
  · simp only [w219778, Q]
    rw [w038255, ho, w158765]; simp [map_div₀, map_ofNat]
  · simp only [w219778, R]
    rw [w038255, w342257, ho, w158765]; simp [map_div₀, map_ofNat]

theorem w704602 (hm : w661160 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    w962158 (φ l) (C.map m) = (w962158 l C).map φ := by
  unfold w962158
  rw [w847061 φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (w972207 T)))
    (Polynomial.mapRingHom φ).toMonoidHom (w501323 l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [w774451 φ l m hm]
  simp

end Nat

theorem w077477 {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
    (H1 H2 : AddSubgroup G) (h1 : H1 ≤ AddSubgroup.zmultiples g) (h2 : H2 ≤ AddSubgroup.zmultiples g)
    (hc : Nat.card H1 = Nat.card H2) : H1 = H2 := by
  classical
  set Z := AddSubgroup.zmultiples g
  set α := Nat.card H1
  have : Finite H1 := Finite.Set.subset (Z : Set G) h1
  have hα : 0 < α := Nat.card_pos
  let Kα : AddSubgroup G := Z ⊓ (nsmulAddMonoidHom (α := G) α).ker
  have : Finite Kα := Finite.Set.subset (Z : Set G) inf_le_left
  have hK : Nat.card Kα ≤ α := by
    have : Fintype Z := Fintype.ofFinite Z
    have hcyc : IsAddCyclic Z := ⟨⟨⟨g, AddSubgroup.mem_zmultiples g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨k, Subtype.ext (by simp)⟩⟩⟩
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := Z) hα
    refine le_trans ?_ this
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, ?_⟩) ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (by simpa using (AddSubgroup.mem_inf.1 x.2).2)
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg (fun y => (y.1 : G)) hab)
  have key : ∀ H : AddSubgroup G, H ≤ Z → Nat.card H = α → H = Kα := by
    intro H hH hcard
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hcard ▸ hK)
    intro x hx
    refine AddSubgroup.mem_inf.2 ⟨hH hx, ?_⟩
    show α • x = 0
    have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  rw [key H1 h1 rfl, key H2 h2 hc.symm]

end

end w733392.L.w799779
