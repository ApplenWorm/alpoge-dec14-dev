module

public import P.M00617

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

structure w407354 {X Y : Type*} [w593988 X] [MetricSpace Y] [w903466 Y] (ι : X → Y) : Prop where
  w530770 : ∀ x z, w903466.w530770 (ι x) (ι z) = w530770 x z

namespace w407354
variable {X Y : Type*} [w593988 X] [MetricSpace Y] [w903466 Y] [v767560 Y] {ι : X → Y} (h : w407354 ι)
include h

omit [v767560 Y] in
theorem w803044 (x : X) : w903466.w225675 (ι x) ^ 2 = w593988.w530770 x x := by rw [← w206583, h.w530770]

omit [v767560 Y] in
theorem w225675 (x : X) : w903466.w225675 (ι x) = w225675 x := by
  rw [← sq_eq_sq₀ (w603083 _) dist_nonneg, h.w803044, w593988.w803044]

omit [v767560 Y] in
theorem v851367 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, v758105, h.w803044, h.w803044, h.w530770, w593988.w375710]

omit [v767560 Y] in
theorem v665726 : ι 0 = 0 := w196176.1 (by rw [h.w225675, w075803.w225675, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, v758105, w889675, mul_pow, w659468, h.w803044,
    h.w803044, h.w530770, w593988.w760490, w593988.w335579]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : w903466.w225675 (ι x ⊞₂ ι z) ^ 2 = w593988.w530770 (x ⊞ z) (x ⊞ z) := by
    rw [w909958, h.w803044, h.w803044, h.w530770, w593988.w666272]
  refine w966426 ((sq_le_sq₀ (w603083 _) (w603083 _)).1 (by rw [e, h.w803044])) ?_
  rw [e, h.w530770, h.w530770, w593988.w666272, w593988.w044525 (x ⊞ z), w593988.w044525 (x ⊞ z)]
  linarith [w593988.w445646 x x z, w593988.w445646 z x z, w593988.w044525 x z]
end w407354

namespace v232698
variable {R : w913560} {S : v232698 R} {u : ℕ → ℕ} (P : S.d.w157387 R.U u S.lam)

theorem w139672 {x z : S.w769829} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.v208099 y x) (h' : S.v208099 y' z)
    (sl : S.A.w493815 S.lam c y) (sl' : S.A.w493815 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.w723690 (max c c') y y' 1 (w194386.w729977 sl (le_max_left _ _))
    (w194386.w729977 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.w844922 h')

theorem w505266 : ∃ ι : S.X → w560912 P.𝔏, w407354 ι ∧ (∀ x, (ι x).w219048 = ι x) ∧
    ∀ (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.v832321 a), ∃ y c, S.v208099 y x.1.1 ∧ S.A.w493815 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := w039844 x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have w994276 : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (w139672 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.w601312.lipschitzWith_extend w994276).continuous
  have val : ∀ (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y →
      S.w601312.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := w090323 h sl'
    rw [S.w601312.extend_eq w994276.continuous ⟨x, mem⟩, ← dist_eq_zero, w139672 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine w421633 (f := fun p => w903466.w530770 (S.w601312.extend _ p.1) (S.w601312.extend _ p.2))
      (g := fun p => w530770 p.1 p.2) (w491093.comp (cont.prodMap cont)) w593988.w491093
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.w814368 c y y' sl sl') (h.w826453 h')
  · have mean : Continuous (w560912.v463997 : w560912 P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, w560912.w633724 P.v.w136977 a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.w601312.extend (fun x => P.cls (r x)) x).v463997 = 0 := by
      refine w267222 (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.w597634 c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [w560912.w219048, zero, neg_zero, w560912.w352774]
end v232698

end w357961.w075803
