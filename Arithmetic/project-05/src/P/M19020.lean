module

public import P.M84332
public import P.M85227
import P.M92440

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w820203
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [v767560 X] [MulAction (w354531 v642603) X] [IsIsometricSMul (w354531 v642603) X]

abbrev w547644 (X : Type) [MulAction (w354531 v642603) X] (Z : v973332 v642603) : Set X := MulAction.fixedPoints (w006465 Z) X

omit [MetricSpace X] [v767560 X] [IsIsometricSMul (w354531 v642603) X] in
private theorem w308428 {H : Subgroup (w354531 v642603)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [v767560 X] [IsIsometricSMul (w354531 v642603) X] in
private theorem w247768 {H H' : Subgroup (w354531 v642603)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => w308428.2 fun g hg => w308428.1 hp g (h hg)

private theorem w890222 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (H : Subgroup (w354531 v642603)) :
    w248633 (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  w642648 (h.imp fun _ hp g => hp g.1)

private theorem w521241 {K K' : Set X} (hK : w248633 K) (g : w354531 v642603) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (w179507 (isometry_smul X g) hK p).symm

private theorem w007691 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) {H : Subgroup (w354531 v642603)}
    {s : w354531 v642603} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← w521241 (K' := MulAction.fixedPoints H X) (w890222 h H) s, hp]
  intro y
  refine w308428.trans (.trans (forall₂_congr fun g hg => ?_) w308428.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [v767560 X] in
private theorem v638665 {g s : w354531 v642603} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have w305471 : dist (s • q) q ≤ 2 * dist q'' q := by
    have w881442 := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at w881442
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have w881442 := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at w881442
  linarith

private theorem w361445 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) {I I' : Finset v642603} {p : X}
    (hp : p ∈ w547644 X (w253013 I')) :
    proj (⋂ S, MulAction.fixedPoints (v959090 I I' S) X) p ∈ w547644 X (w253013 (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (v959090 I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => w890222 h (v959090 I I' S)
  have lim := w019087 cc (fun _ _ le => w247768 (w687445 le)) ne p
  have mem := Set.mem_iInter.1 (w441289 (w248633.v189769 cc ne) p)
  refine w308428.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, w990904, comm, S', conj⟩ := w325795 S hg
  exact v638665 (w308428.1 (mem S') _ conj) (w007691 h comm (w308428.1 hp s w990904))

theorem w241026 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty)
    (I I' : Finset v642603) (p : X) (hp : p ∈ MulAction.fixedPoints (w006465 (w253013 I')) X) :
    proj (MulAction.fixedPoints (w006465 (w253013 I)) X) p =
      proj (MulAction.fixedPoints (w006465 (w253013 (I ∩ I'))) X) p := by
  have small : w547644 X (w253013 (I ∩ I')) ⊆ w547644 X (w253013 I) :=
    w247768 (w464933 (w581793 Finset.inter_subset_left))
  have w865349 : w547644 X (w253013 I) ⊆ ⋂ S, MulAction.fixedPoints (v959090 I I' S) X :=
    Set.subset_iInter fun S => w247768 (w858362 S)
  have cc := w248633.v189769 (fun S => w890222 h (v959090 I I' S)) ((w890222 h _).ne.mono w865349)
  have mem := w361445 (I := I) h hp
  rw [w260704 (w890222 h _) cc w865349 (small mem),
    w260704 (w890222 h _) cc (small.trans w865349) mem]
theorem w025697 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (Z : v973332 v642603) : w248633 (w547644 X Z) :=
  w890222 h _
omit [MetricSpace X] [v767560 X] [IsIsometricSMul (w354531 v642603) X] in
theorem w312939 {Z Z' : v973332 v642603} (h : Z ≤ Z') : w547644 X Z' ⊆ w547644 X Z := w247768 (w464933 h)
omit [MetricSpace X] [v767560 X] [IsIsometricSMul (w354531 v642603) X] in
theorem w066851 : w547644 X (w253013 ∅) = MulAction.fixedPoints (w354531 v642603) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem w964387 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (I I' : Finset v642603) :
    w547644 X (w253013 I) ∩ w547644 X (w253013 I') = w547644 X (w253013 (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (w312939 (w581793 Finset.inter_subset_left)) (w312939 (w581793 Finset.inter_subset_right)))
  rw [← w999090 (w025697 h _) hp.1, w241026 h I I' p hp.2]
  exact w441289 (w025697 h _) p
theorem w184729 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (I I' : Finset v642603) (p : X) :
    dist p (proj (w547644 X (w253013 (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (w547644 X (w253013 I)) p) ^ 2 + dist p (proj (w547644 X (w253013 I')) p) ^ 2 :=
  w820849 (K := fun I => w547644 X (w253013 I))
    ⟨fun _ => w025697 h _, w964387 h,
      fun S T y hy => (w241026 h S T y hy).symm ▸ w441289 (w025697 h _) y⟩ p I I'
theorem w339159 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (Z : v973332 v642603) (p : X) (r : ℝ)
    (hr : ∀ g ∈ w006465 Z, dist (g • p) p ≤ r) : dist p (proj (w547644 X Z) p) ≤ r := by
  have : IsIsometricSMul (w006465 Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := w928693 (G := w006465 Z) p r fun g => hr g.1 g.2
  exact (w655158 (w025697 h Z) p hy).trans (dist_comm y p ▸ hd)

end w357961
