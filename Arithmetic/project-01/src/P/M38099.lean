import Mathlib
import P.M57542
import P.M94823

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial

namespace C

section Helpers

variable {L : Type} [Field L]

noncomputable def w138269 : L[X][X] →ₗ[L] (L × L → L) where
  toFun G := w018216.ev G
  map_add' G H := by
    funext z
    exact evalEval_add _ _ G H
  map_smul' c G := by
    funext z
    simp [w018216.ev, evalEval_smul]

theorem w631836 (G : L[X][X]) : w138269 G = w018216.ev G := rfl

theorem w082857 (p q : ℕ) : w018216.w225583 L p q = (w870571 (L := L) p q).map w138269 := by
  unfold w018216.w225583
  have : (w018216.ev '' (box p q : Set L[X][X])) =
      (w138269 : L[X][X] →ₗ[L] (L × L → L)) '' ((w870571 (L := L) p q : Set L[X][X])) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]

theorem w595734 {p q : ℕ} {φ : L × L → L} :
    φ ∈ w018216.w225583 L p q ↔ ∃ G ∈ box p q, w018216.ev G = φ := by
  rw [w082857, Submodule.mem_map]
  exact Iff.rfl

theorem w583001 (Z : Finset (L × L)) (p q : ℕ) :
    w018216.v857391 (w018216.w225583 L p q) Z = Module.finrank L (w413369 (Z : Set (L × L)) p q) := by
  unfold w018216.v857391
  rw [w082857, ← Submodule.map_comp]
  rfl

theorem w304108 (S : Set (L × L)) (p q : ℕ)
    (h : ∀ G ∈ box p q, (∀ z ∈ S, G.evalEval z.1 z.2 = 0) → G = 0) :
    Module.finrank L (w413369 S p q) = (p + 1) * (q + 1) := by
  obtain ⟨T, hT, hrange⟩ : ∃ T : w870571 (L := L) p q →ₗ[L] (S → L),
      (∀ G, T G = w462765 S (G : L[X][X])) ∧ LinearMap.range T = w413369 S p q :=
    ⟨(w462765 S).comp (w870571 p q).subtype, fun G => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    apply Subtype.ext
    exact h G (w908613.mp G.2) (fun z hz => by
      have := congrFun hG ⟨z, hz⟩
      rw [hT] at this
      exact this)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, w018216.v458626]

theorem w887650 (G : L[X][X]) (x y : L) :
    G.evalEval x y = ((Bivariate.swap G).map (evalRingHom y)).eval x := by
  rw [w557719, w079673]

theorem w098121 (G : L[X][X]) (y : L) :
    ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ w166291 G :=
  natDegree_map_le

theorem w508505 {p q : ℕ} (A : Finset L) (hA : p < A.card) (y : L) :
    Module.finrank L (w413369 ((A ×ˢ {y} : Finset (L × L)) : Set (L × L)) p q) = p + 1 := by
  set S : Set (L × L) := ((A ×ˢ {y} : Finset (L × L)) : Set (L × L))
  obtain ⟨T, hT, hrange⟩ : ∃ T : degreeLT L (p + 1) →ₗ[L] (S → L),
      (∀ g, T g = w462765 S (C (g : L[X]))) ∧
        LinearMap.range T = (degreeLT L (p + 1)).map ((w462765 S).comp w035672) :=
    ⟨((w462765 S).comp w035672).comp (degreeLT L (p + 1)).subtype, fun g => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]⟩
  have hS : ∀ z ∈ S, z.2 = y ∧ z.1 ∈ A := by
    intro z hz
    simp only [S, Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Finset.mem_coe,
      Set.mem_singleton_iff] at hz
    exact ⟨hz.2, hz.1⟩
  have heq : w413369 S p q = (degreeLT L (p + 1)).map ((w462765 S).comp w035672) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨(Bivariate.swap G).map (evalRingHom y), ?_, ?_⟩
      · rw [mem_degreeLT]
        have hd : ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ p :=
          (w098121 G y).trans (w908613.mp hG).1
        exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
      · funext z
        obtain ⟨hz2, -⟩ := hS z z.2
        show (C ((Bivariate.swap G).map (evalRingHom y))).evalEval (z : L × L).1 (z : L × L).2 =
          G.evalEval (z : L × L).1 (z : L × L).2
        rw [evalEval_C, w887650 G _ _, hz2]
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨C g, ?_, rfl⟩
      exact w570544 le_rfl (Nat.zero_le q) (w811202 (w428806 hg))
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
    · intro x hx
      have hxS : (x, y) ∈ S := by
        simp [S, hx]
      have := congrFun hg ⟨(x, y), hxS⟩
      rw [hT] at this
      change (C (g : L[X])).evalEval x y = 0 at this
      rwa [evalEval_C] at this
    · exact (w428806 g.2).trans_lt hA
  rw [heq, ← hrange, LinearMap.finrank_range_of_inj hinj,
    (Polynomial.degreeLTEquiv L (p + 1)).finrank_eq, Module.finrank_fin_fun]

end Helpers

theorem w185883 : w018216.v568754.w050044 := by
  intro L _ p q p' q' G H
  refine ⟨fun hG hH => w580702 hG hH, fun hG hH => (w870571 p q).add_mem hG hH,
    fun c hG => (w870571 p q).smul_mem c hG, w656167.symm,
    fun hG hH => ⟨w713721 hG hH, w573631 hG hH⟩,
    ⟨fun h => ⟨h.2, w767609.mp h.1⟩, fun h => ⟨w767609.mpr h.2, h.1⟩⟩,
    fun z => w079673 _ _ G, w899125 G, w027406 G, fun m h => w568666.mpr h, ?_,
    fun φ => w595734⟩
  have : Submodule.span L (box p q : Set L[X][X]) = w870571 p q :=
    Submodule.span_eq (w870571 p q)
  rw [this, w018216.v458626]

theorem w753077 : w018216.v568754.w684856 := by
  intro L _ m w131897 x w186381
  classical
  have w713276 : w018216.v892529 w131897 x ≠ 0 := w041573 w186381 x
  refine ⟨w713276, ?_, ?_⟩
  · unfold w018216.w715738
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  · intro y
    unfold w018216.w715738
    simp only [Multiset.mem_toFinset]
    rw [mem_roots w713276, IsRoot.def]
    exact w557719 x y w131897 ▸ Iff.rfl

theorem w183277 : w018216.v568754.w389766 := by
  intro L _ p q A B hA
  refine ⟨fun hB => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · intro G hG h
    exact w611123 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩))
  · rw [w583001]
    apply w304108
    intro G hG h
    exact w611123 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (by
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨hx, hy⟩))
  · rw [w583001]
    exact w508505 A hA y
  · intro G hG h x
    have hg : (Bivariate.swap G).map (evalRingHom y) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
      · intro x' hx'
        rw [← w887650]
        exact h x' hx'
      · exact ((w098121 G y).trans hG.1).trans_lt hA
    show G.evalEval x y = 0
    rw [w887650, hg, eval_zero]

theorem w054324 : w018216.v568754.w090717 := by
  intro L ι _ k g g' hg hg'
  rw [w082857, ← w087797 g g' hg hg', Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a z
  simp [w631836, w018216.ev, evalEval_mul, evalEval_C, evalEval_map_C]

end C

theorem C.w468026 : w018216.v568754.v739701 := by
  intro L W _ _ _ _ w131897 p q ψ w186381 hp hq hps hW
  refine w018216.v739701 w186381 hp hq ψ hps ?_
  have hYX : (p + 1 - w166291 w131897) * (q + 1 - w901615 w131897) ≤ (p + 1) * (q + 1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  generalize (p + 1) * (q + 1) = X at hW hYX ⊢
  generalize (p + 1 - w166291 w131897) * (q + 1 - w901615 w131897) = Y at hW hYX ⊢
  generalize Module.finrank L W = F at hW ⊢
  omega

theorem C.w778473 : w018216.v568754.w171972 := by
  intro L _ m p q w131897 G Z w186381 hG hdvd w512847
  exact w018216.w171972 w186381 hG hdvd Z w512847

theorem C.w345289 : w018216.v568754.w534748 := by
  intro L _ m k w131897 Z w186381 hk w512847 hcard
  have h := (w018216.w534748 w186381 (Z := (Z : Set (L × L))) (fun z hz => w512847 z hz) Z subset_rfl hcard hk).2
  have hab : w166291 w131897 * w901615 w131897 ≤ (w166291 w131897 + w901615 w131897) * (k + 1) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (by have := w186381.2.2.2.2; omega)
  rw [C.w583001, h]
  exact Nat.sub_add_cancel hab

end w018216
