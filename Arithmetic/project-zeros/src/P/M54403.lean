module

public import P.M33708
import P.M14080
import P.M61303
import P.M21882

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w647763
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem w586556 (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ)
    (y : V → v297605) :
    Continuous fun q => F.val (w156992 S (w935739 q y)) :=
  continuousOn_univ.1 ((w150191 F S y).continuousOn isOpen_univ)

private theorem v178992 (o b : v297605) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

theorem w300182 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    [MulAction G I] [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V}
    {c : X → I} (hG : w492574 G T u c) (y : V → v297605) (b : v297605) :
    F.val (w156992 T y) + (F.g (w935739 b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (w156992 (w128327 T u c) (w935739 b y)) := by
  have key := w432564
    (𝔲 := fun r => F.val (w156992 (w128327 T u c) (w935739 (AffineMap.lineMap (y u) b r) y)))
    (h := fun r => F.g (w935739 (AffineMap.lineMap (y u) b r) y) * Real.log (Fintype.card I))
    ((w586556 F _ y).comp AffineMap.lineMap_continuous)
    ((((w586556 F _ y).div_const _).comp AffineMap.lineMap_continuous).mul
      continuous_const) fun η r hη hr hr1 => by
      have := v791119 F hG h0
        (v178992 (y u) b (sub_nonneg.2 hr) (by linarith) (hη.trans_le hr))
        (v178992 (y u) b (by linarith) (le_add_of_nonneg_right hη.le)
          (by linarith))
        (by simp [AffineMap.lineMap_apply_module]; module)
      linarith
  have hr : Set.range (w935739 (y u) y) = Set.range y := by
    ext; constructor
    · rintro ⟨_ | v, rfl⟩ <;> exact ⟨_, rfl⟩
    · exact fun ⟨v, h⟩ => ⟨some v, h⟩
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, F.w147027 hr] at key
  linarith [w132382 T u c F.tov412880 y]

end w357961.v174784.w647763
