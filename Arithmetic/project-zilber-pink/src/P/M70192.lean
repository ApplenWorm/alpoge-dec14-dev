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

omit [IsAlgClosed K] in
private theorem w986012 (s : OnePoint K) : ∃ s', s ≠ s' := by
  by_cases h : s = OnePoint.infty
  · exact ⟨((0 : K) : OnePoint K), by rw [h]; exact (OnePoint.coe_ne_infty _).symm⟩
  · exact ⟨_, h⟩

section One
variable (hM : M.v296260 = 1) {L : OnePoint K → w559729 M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem w167178 (h : s ≠ s') (c : ℝ≥0) (x : w559729 M) :
    w478944 (c • w282760 M s) (c • w282760 M s') (w842033 (w987627 M) w056045 x) :=
  ((w194319 hM h).w083920.1 (w375669 hM s s' x)).v391426 c

theorem w053681 (h : s ≠ s') (o : w560912.w880964 (L s) (L s')) : w560912.w880964 (w990512 L c s) (w990512 L c s') :=
  (w710409 ((w194319 hM h).smul c) (w253856 _ _ o) (w167178 hM h c _) (w167178 hM h c _)).1

theorem w721695 (h : s ≠ s') (o : w560912.w880964 (L s) (L s')) {y : w559729 M} (k : w560912.w746031 (L s) (L s') y) :
    w560912.w746031 (w990512 L c s) (w990512 L c s') (w842033 (w987627 M) w056045 y) := by
  refine (w053681 hM h o).w083920.2 ((w710409 ((w194319 hM h).smul c) (w253856 _ _ o)
    (w167178 hM h c _) (w167178 hM h c _)).2 _ (w167178 hM h c _) ?_)
  have e := o.w083920.1 k
  rwa [w478944, w948989, w948989]

theorem w010721 (hc : c ≠ 0) (s : OnePoint K) : (w990512 L c s).v008408 = (L s).v008408 ∗ w501368 (c * (1 / 2)) := by
  have e : (w282760 M s).v008408 = w501368 (1 / 2) := w124431 (L := (w284285 M).Sub Unit) (w624788 hM) (w289895 hM s)
  rw [w990512, w560912.w773403, w560912.w173550, w186187, w744668 e hc]
  · rfl
  · intro a b
    exact w583466 (w145047 hM) ⟨_, rfl⟩ ⟨s, b / c, w560912.w927538 hc _ _⟩

theorem w875285 (s : OnePoint K) : dist (w842033 (w987627 M) w056045 (L s)) (w990512 L c s) = c * (1 / 2) := by
  rw [w990512, w809199, w889675, w282760, w905501 (L := (w284285 M).Sub Unit) (w624788 hM) (w289895 hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem w548114 {L : OnePoint K → w559729 M} {y : w559729 M} : w105516 L y ↔
    w560912.w746031 (L (v343061 p (0 : ZMod p))) (L (v343061 p (1 : ZMod p))) y ∧
      w560912.w746031 (L (v343061 p (0 : ZMod p))) (L (v343061 p .infty)) y ∧
        w560912.w746031 (L (v343061 p (1 : ZMod p))) (L (v343061 p .infty)) y := by
  rw [w291200, w723175, w221422]
  rfl

omit [CharP K p] [IsAlgClosed K] in
theorem w434031 {M' : w322504.{0} K} {L : OnePoint K → w559729 M} {L' : OnePoint K → w559729 M'} {y : w559729 M} {y' : w559729 M'}
    (h : ∀ s s', s ≠ s' → w560912.w746031 (L (v343061 p s)) (L (v343061 p s')) y → w560912.w746031 (L' (v343061 p s)) (L' (v343061 p s')) y')
    (k : w105516 L y) : w105516 L' y' := by
  rw [w548114 p] at k ⊢
  have w254759 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
  exact ⟨h _ _ w254759 k.1, h _ _ (OnePoint.coe_ne_infty _) k.2.1, h _ _ (OnePoint.coe_ne_infty _) k.2.2⟩

theorem w555112 (hM : M.v296260 = 1) {L : OnePoint K → w559729 M} (hL : w182691 p L) (i : ℕ) :
    w182691 p (w990512 L ((p : ℝ≥0) ^ i)⁻¹) := by
  have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  refine ⟨fun s s' h => w053681 hM ((v343061 p).injective.ne h) (hL.w224517 s s' h), fun s => ?_⟩
  have hz : ∀ v ∈ v259673 K, ∀ a, v747052.v968609 (Set.range ((w987627 M).app Unit)) Unit
      ((w842033 (w987627 M) w056045 (L v)).step a) := fun v _ a => .gen ⟨_, rfl⟩
  have hz' : ∀ v ∈ v259673 K, ∀ a,
      v747052.v968609 {U | ∃ s a, U = (w282760 M s).step a} Unit ((((p : ℝ≥0) ^ i)⁻¹ • w282760 M v).step a) :=
    fun v _ a => .gen ⟨v, _, w560912.w927538 hc _ _⟩
  have e₁ : w926984 p (v259673 K) L (v343061 p s) = L (v343061 p s) := hL.w368210 s
  have e₂ : w926984 p (v259673 K) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • w282760 M v) (v343061 p s) =
      ((p : ℝ≥0) ^ i)⁻¹ • w282760 M (v343061 p s) :=
    (w049108 p (w736010 p hM) i).w368210 s
  have e := w116213 p (v259673 K) _ _ (v343061 p s) (w145047 hM) hz hz'
  rw [w761758, e₁, e₂] at e
  exact e

omit [IsAlgClosed K] in
theorem w491586 {N P : w322504.{0} K} {φ : M.tov747052.Hom N.tov747052} (hφ : ∀ A, w553964 (M := N) (φ.app Unit A) = w553964 A)
    {ψ : N.tov747052.Hom P.tov747052} (hψ : ∀ A, w553964 (M := P) (ψ.app Unit A) = w553964 A) (A : M.Sub Unit) :
    w553964 (M := P) ((ψ.comp φ).app Unit A) = w553964 A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem w363030 {N P : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052) (hφ) (ψ : N.tov747052.Hom P.tov747052) (hψ) (x : w559729 M) :
    w842033 (ψ.comp φ) (w491586 hφ hψ) x = w842033 ψ hψ (w842033 φ hφ x) := w560912.ext (funext fun _ => rfl)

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
  tail s A := ⟨(L s).v311397 A, (w560912.w750666 _ _).mono (add_zero _).ge, le_rfl⟩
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
    rw [w363030 S.φ S.w463298 (w987627 S.N) w056045]
    exact w721695 S.mass ((v343061 p).injective.ne ne) (S.w906104.w224517 s s' ne) (S.w990904 s s' y ne k)
  dist_le s := by
    rw [w363030 S.φ S.w463298 (w987627 S.N) w056045]
    refine (dist_triangle _ (w842033 (w987627 S.N) w056045 (S.T s)) _).trans ?_
    rw [dist_comm, w875285 S.mass, (w483992 _ _).dist_eq]
    linarith [S.dist_le s]
  tail s A := by
    obtain ⟨y, hy, hd⟩ := S.tail s A
    obtain ⟨s', hs⟩ := w986012 s
    refine ⟨w842033 (w987627 S.N) w056045 y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • w282760 S.N s,
      (v804745.box (v804745.v470658 _ _ _ hy) ((w193374 _).smul _)).mono (by linarith), ?_⟩
    rw [w990512, w478944.w933315 ((w194319 S.mass hs).smul _) (w167178 S.mass hs _ _) (w167178 S.mass hs _ _),
      (w483992 _ _).dist_eq]
    exact hd
  law s := by
    have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    rw [w010721 S.mass hc, S.law, Measure.conv_assoc]

variable (p) in
def w692204 (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem w315235 (i₀ n : ℕ) : 0 < w692204 p i₀ n :=
  NNReal.coe_pos.2 (inv_pos.2 (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))

theorem w307233 (i₀ n : ℕ) : 2 * w692204 p i₀ (n + 1) ≤ w692204 p i₀ n := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hx : (0 : ℝ) < (p : ℝ) ^ (i₀ + n) := pow_pos (by linarith) _
  simp only [w692204, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, ← add_assoc, pow_succ, NNReal.coe_mul]
  rw [mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.2 hx.le)
    (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hp)

theorem w941905 (hM : M.v296260 = 1) (hL : w182691 p L) (i₀ n : ℕ) :
    Nonempty (w456370 p L (w692204 p i₀ 0 - w692204 p i₀ n) (w550154 (w692204 p i₀) n)) := by
  induction n with
  | zero =>
    rw [sub_self]
    exact ⟨w456370.v665726 hM hL⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    have h := w307233 (p := p) i₀ n
    exact ⟨S.v639272 (i₀ + n) (by simp only [w692204] at h ⊢; linarith)⟩
end w357961.w080701.w711531
