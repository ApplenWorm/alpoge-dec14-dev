module

public import P.M18442
public import P.M96492
public import P.M69934

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace w357961.w080701.w711531
open w903466 w904492 v747052 w322504
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def w990512 (L : OnePoint K → w559729 M) (c : ℝ≥0) (s : OnePoint K) : w559729 (w284285 M) :=
  w842033 (w987627 M) w056045 (L s) ⊞₂ c • w282760 M s

section One
variable (hM : M.v296260 = 1) {L : OnePoint K → w559729 M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem w167178 (h : s ≠ s') (c : ℝ≥0) (x : w559729 M) :
    w478944 (c • w282760 M s) (c • w282760 M s') (w842033 (w987627 M) w056045 x) :=
  w478944.v391426 (((w194319 hM h).w584887 _).1 (w375669 hM s s' x)) c

theorem w053681 (h : s ≠ s') (o : w560912.w880964 (L s) (L s')) : w560912.w880964 (w990512 L c s) (w990512 L c s') :=
  (w710409 (w586972 (w194319 hM h) c) ((w699730 _ _).2 o) (w167178 hM h c _) (w167178 hM h c _)).1

theorem w721695 (h : s ≠ s') (o : w560912.w880964 (L s) (L s')) {y : w559729 M} (k : w560912.w746031 (L s) (L s') y) :
    w560912.w746031 (w990512 L c s) (w990512 L c s') (w842033 (w987627 M) w056045 y) :=
  ((w053681 hM h o).w584887 _).2 <|
    (w710409 (w586972 (w194319 hM h) c) ((w699730 _ _).2 o) (w167178 hM h c _) (w167178 hM h c _)).2 _
      (w167178 hM h c y) ((((w699730 _ _).2 o).w584887 _).1 (w391645 _ _ o k))

theorem w010721 (hc : c ≠ 0) (s : OnePoint K) : (w990512 L c s).v008408 = (L s).v008408 ∗ w501368 (c * (1 / 2)) := by
  have prod := w560912.w173550 (x := w842033 (w987627 M) w056045 (L s)) (y := c • w282760 M s) fun a b =>
    w583466 (w145047 hM) ⟨_, rfl⟩ ⟨s, _, w560912.w927538 hc _ b⟩
  rw [w990512, w560912.w773403, prod, w842033, w560912.w311355,
    w744668 (x := w282760 M s) (w124431 (L := v885827 (w284285 M)) (w624788 hM) (w289895 hM s)) hc]
  rfl

theorem w875285 (s : OnePoint K) : dist (w842033 (w987627 M) w056045 (L s)) (w990512 L c s) = c * (1 / 2) := by
  rw [w990512, w809199, w889675, w282760, w905501 (L := v885827 (w284285 M)) (w624788 hM) (w289895 hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem w548114 {L : OnePoint K → w559729 M} {y : w559729 M} : w105516 L y ↔
    w560912.w746031 (L (v343061 p (0 : ZMod p))) (L (v343061 p (1 : ZMod p))) y ∧
      w560912.w746031 (L (v343061 p (0 : ZMod p))) (L (v343061 p .infty)) y ∧
        w560912.w746031 (L (v343061 p (1 : ZMod p))) (L (v343061 p .infty)) y := by
  rw [w291200, w723175, w221422, w105516]

omit [CharP K p] [IsAlgClosed K] in
theorem w434031 {M' : w322504.{0} K} {L : OnePoint K → w559729 M} {L' : OnePoint K → w559729 M'} {y : w559729 M} {y' : w559729 M'}
    (h : ∀ s s', s ≠ s' → w560912.w746031 (L (v343061 p s)) (L (v343061 p s')) y → w560912.w746031 (L' (v343061 p s)) (L' (v343061 p s')) y')
    (k : w105516 L y) : w105516 L' y' :=
  (w548114 p).2 (((w548114 p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem w555112 (hM : M.v296260 = 1) {L : OnePoint K → w559729 M} (hL : w182691 p L) (i : ℕ) :
    w182691 p (w990512 L ((p : ℝ≥0) ^ i)⁻¹) where
  w224517 s s' h := w053681 hM ((v343061 p).injective.ne h) (hL.w224517 s s' h)
  w368210 s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (w116213 p (v259673 K) (fun v => w842033 (w987627 M) w056045 (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • w282760 M v)
      (v343061 p s) (w145047 hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, w560912.w927538 ne _ a⟩).trans ?_
    rw [w761758, hL.w368210 s, (w049108 p (w736010 p hM) i).w368210 s, w990512]

omit [IsAlgClosed K] in
theorem w491586 {N P : w322504.{0} K} {φ : M.tov747052.Hom N.tov747052} (hφ : ∀ A, w553964 (M := N) (φ.app Unit A) = w553964 A)
    {ψ : N.tov747052.Hom P.tov747052} (hψ : ∀ A, w553964 (M := P) (ψ.app Unit A) = w553964 A) (A : M.Sub Unit) :
    w553964 (M := P) ((ψ.comp φ).app Unit A) = w553964 A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem w363030 {N P : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052) (hφ) (ψ : N.tov747052.Hom P.tov747052) (hψ) (x : w559729 M) :
    w842033 (ψ.comp φ) (w491586 hφ hψ) x = w842033 ψ hψ (w842033 φ hφ x) := w560912.ext rfl

structure w456370 (L : OnePoint K → w559729 M) (r : ℝ) (ν : Measure ℝ) where
  N : w322504.{0} K
  mass : N.v296260 = 1
  φ : M.tov747052.Hom N.tov747052
  w463298 : ∀ A : M.Sub Unit, w553964 (M := N) (φ.app Unit A) = w553964 A
  T : OnePoint K → w559729 N
  w906104 : w182691 p T
  w990904 : ∀ s s' y, s ≠ s' → w560912.w746031 (L (v343061 p s)) (L (v343061 p s')) y →
    w560912.w746031 (T (v343061 p s)) (T (v343061 p s')) (w842033 φ w463298 y)
  dist_le : ∀ s, dist (T s) (w842033 φ w463298 (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, w560912.v804745 y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).v311397 A)
  law : ∀ s, (T s).v008408 = (L s).v008408 ∗ ν

variable {p} {L : OnePoint K → w559729 M} {r r' : ℝ} {ν : Measure ℝ}

def w456370.v665726 (hM : M.v296260 = 1) (hL : w182691 p L) : w456370 p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.v011996 _
  w463298 _ := rfl
  T := L
  w906104 := hL
  w990904 _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ w560912.w750666 (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def w456370.v639272 [SFinite ν] (S : w456370 p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    w456370 p L r' (ν ∗ w501368 ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := w284285 S.N
  mass := w624788 S.mass
  φ := (w987627 S.N).comp S.φ
  w463298 := w491586 S.w463298 w056045
  T := w990512 S.T ((p : ℝ≥0) ^ i)⁻¹
  w906104 := w555112 p S.mass S.w906104 i
  w990904 s s' y ne k := by
    rw [w363030 S.φ S.w463298 _ w056045]
    exact w721695 S.mass ((v343061 p).injective.ne ne) (S.w906104.w224517 s s' ne) (S.w990904 s s' y ne k)
  dist_le s := by
    rw [w363030 S.φ S.w463298 _ w056045]
    refine (dist_triangle_left _ _ (w842033 (w987627 S.N) w056045 (S.T s))).trans ?_
    have := (w483992 (w987627 S.N) w056045).dist_eq (S.T s) (w842033 S.φ S.w463298 (L s))
    exact (add_le_add (w875285 S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, w305471⟩ := S.tail s A
    refine ⟨w842033 (w987627 S.N) w056045 y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • w282760 S.N s,
      (v804745.box (v804745.v470658 _ _ _ hy) ((w193374 _).smul _)).mono (by linarith), (w933315 ..).trans ?_⟩
    rwa [dist_self, add_zero, (w483992 _ _).dist_eq]
  law s := by
    rw [w010721 S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def w692204 (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem w315235 (i₀ n : ℕ) : 0 < w692204 p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold w692204
  positivity

theorem w307233 (i₀ n : ℕ) : 2 * w692204 p i₀ (n + 1) ≤ w692204 p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : w692204 p i₀ n = p * w692204 p i₀ (n + 1) := by
    simp only [w692204, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (w315235 _ _).le

theorem w941905 (hM : M.v296260 = 1) (hL : w182691 p L) (i₀ n : ℕ) :
    Nonempty (w456370 p L (w692204 p i₀ 0 - w692204 p i₀ n) (w550154 (w692204 p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨w456370.v665726 hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.v639272 (i₀ + n) ?_⟩
    change _ + w692204 p i₀ n * _ ≤ _
    linarith [w307233 (p := p) i₀ n]
end w357961.w080701.w711531
