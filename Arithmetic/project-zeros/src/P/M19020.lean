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
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p :=
  ⟨fun hp g hg => hp ⟨g, hg⟩, fun hp g => hp g g.2⟩
omit [MetricSpace X] [v767560 X] [IsIsometricSMul (w354531 v642603) X] in
private theorem w247768 {H H' : Subgroup (w354531 v642603)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => w308428.2 fun g hg => w308428.1 hp g (h hg)
private theorem w890222 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (H : Subgroup (w354531 v642603)) :
    w248633 (MulAction.fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X (g : w354531 v642603)⟩
  exact w642648 (let ⟨x, hx⟩ := h; ⟨x, w308428.2 fun g _ => hx g⟩)
private theorem w521241 {K K' : Set X} (hK : w248633 K) (g : w354531 v642603) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  rw [w179507 (isometry_smul X g) hK p]
  congr 1
  ext y
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, ← e, smul_inv_smul]
private theorem w007691 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) {H : Subgroup (w354531 v642603)}
    {s : w354531 v642603} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  have e : ∀ y, s • y ∈ MulAction.fixedPoints H X ↔ y ∈ MulAction.fixedPoints H X := fun y => by
    simp only [w308428]
    exact ⟨fun hy g hg => smul_left_cancel s (by rw [← mul_smul, comm g hg, mul_smul, hy g hg]),
      fun hy g hg => by rw [← mul_smul, ← comm g hg, mul_smul, hy g hg]⟩
  rw [← w521241 (w890222 h H) s e p, hp]
omit [v767560 X] in
private theorem v638665 {g s : w354531 v642603} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [_root_.dist_smul, hs, dist_comm q] at h1
  rw [_root_.dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, _root_.dist_smul, dist_comm q] at h2
  linarith
private theorem w361445 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) {I I' : Finset v642603} {p : X}
    (hp : p ∈ w547644 X (w253013 I')) :
    proj (⋂ S, MulAction.fixedPoints (v959090 I I' S) X) p ∈ w547644 X (w253013 (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (v959090 I I' S) X).Nonempty :=
    let ⟨x, hx⟩ := h; ⟨x, Set.mem_iInter.2 fun S => w308428.2 fun g _ => hx g⟩
  have hq := w441289 (w248633.v189769 (fun S => w890222 h _) ne) p
  have lim := (tendsto_iff_dist_tendsto_zero.1
    (w019087 (fun S => w890222 h _) (fun _ _ hST => w247768 (w687445 hST)) ne p)).const_mul (4 : ℝ)
  rw [mul_zero] at lim
  refine w308428.2 fun g hg => dist_le_zero.1 (ge_of_tendsto' lim fun S => ?_)
  obtain ⟨s, hs, comm, S', hS'⟩ := w325795 S hg
  exact v638665 (w308428.1 (Set.mem_iInter.1 hq S') _ hS')
    (w007691 h comm (w308428.1 hp s hs))
theorem w241026 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty)
    (I I' : Finset v642603) (p : X) (hp : p ∈ MulAction.fixedPoints (w006465 (w253013 I')) X) :
    proj (MulAction.fixedPoints (w006465 (w253013 I)) X) p =
      proj (MulAction.fixedPoints (w006465 (w253013 (I ∩ I'))) X) p := by
  have w660186 := w361445 (I := I) h hp
  have w397194 : w547644 X (w253013 (I ∩ I')) ⊆ ⋂ S, MulAction.fixedPoints (v959090 I I' S) X :=
    Set.subset_iInter fun S => w247768 inf_le_left
  have hK := w248633.v189769 (fun S => w890222 h _) ⟨_, w397194 w660186⟩
  exact (w260704 (w890222 h _) hK (Set.subset_iInter fun S => w247768 (w858362 S))
    (w247768 (w464933 (w581793 Finset.inter_subset_left)) w660186)).trans
    (w260704 (w890222 h _) hK w397194 w660186).symm
theorem w025697 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (Z : v973332 v642603) : w248633 (w547644 X Z) :=
  w890222 h (w006465 Z)
omit [MetricSpace X] [v767560 X] [IsIsometricSMul (w354531 v642603) X] in
theorem w312939 {Z Z' : v973332 v642603} (h : Z ≤ Z') : w547644 X Z' ⊆ w547644 X Z := w247768 (w464933 h)
omit [MetricSpace X] [v767560 X] [IsIsometricSMul (w354531 v642603) X] in
theorem w066851 : w547644 X (w253013 ∅) = MulAction.fixedPoints (w354531 v642603) X :=
  Set.ext fun _ => ⟨fun hp g => hp ⟨g, fun _ => funext fun n => (Finset.notMem_empty _ n.2).elim⟩,
    fun hp => w308428.2 fun g _ => hp g⟩
theorem w964387 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (I I' : Finset v642603) :
    w547644 X (w253013 I) ∩ w547644 X (w253013 I') = w547644 X (w253013 (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p ⟨h1, h2⟩ => ?_) (Set.subset_inter
    (w312939 (w581793 Finset.inter_subset_left)) (w312939 (w581793 Finset.inter_subset_right)))
  rw [← w999090 (w025697 h (w253013 I)) h1, w241026 h I I' p h2]
  exact w441289 (w025697 h _) p
theorem w184729 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (I I' : Finset v642603) (p : X) :
    dist p (proj (w547644 X (w253013 (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (w547644 X (w253013 I)) p) ^ 2 + dist p (proj (w547644 X (w253013 I')) p) ^ 2 := by
  have hb := w441289 (w025697 h (w253013 (I ∩ I'))) (proj (w547644 X (w253013 I')) p)
  rw [← w241026 h I I' _ (w441289 (w025697 h _) p)] at hb
  exact (pow_le_pow_left₀ dist_nonneg (w655158 (w025697 h _) p hb) 2).trans
    (w813468 (w025697 h (w253013 I)) p _)
theorem w339159 (h : (MulAction.fixedPoints (w354531 v642603) X).Nonempty) (Z : v973332 v642603) (p : X) (r : ℝ)
    (hr : ∀ g ∈ w006465 Z, dist (g • p) p ≤ r) : dist p (proj (w547644 X Z) p) ≤ r := by
  have : IsIsometricSMul (w006465 Z) X := ⟨fun g => isometry_smul X (g : w354531 v642603)⟩
  obtain ⟨q, hq, hd⟩ := w928693 (G := w006465 Z) p r fun g => hr g g.2
  exact (w655158 (w025697 h Z) p hq).trans ((dist_comm p q).trans_le hd)

end w357961
