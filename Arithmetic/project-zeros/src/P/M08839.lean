module
public import P.M81457

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.w993584
open w357961 w357961.w080701 w903466 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w759210 (a b : ℕ) (s : OnePoint K) :
    (w143928.v254319 K p).up (a + b) s = (w143928.v254319 K p).up a ((w143928.v254319 K p).up b s) := by
  unfold w143928.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem w972818 (s : OnePoint K) : (w143928.v254319 K p).up 0 s = s := by
  simp [w143928.up]

theorem w471485 : (w143928.v254319 K p).q = p := by
  rfl

variable (j : ℕ)

theorem w932619 (ξ : w250134 p M) :
    ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ).v593690 = ((w143928.v254319 K p).q : ENNReal) ^ j * ξ.v593690 := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (w628217.w577112 ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

theorem w198013 {ξ : w250134 p M} (hξ : ξ.w106031) : ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ).w106031 := by
  simp only [w628217.w106031] at hξ ⊢
  rw [w932619]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ

theorem w101167 {ξ : w250134 p M} (hξ : ξ.w106031) : ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ).v201174 = ((w143928.v254319 K p).q : ℝ) ^ j * ξ.v201174 := by
  simp only [w628217.v201174]
  rw [w932619, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem w776245 (ξ : w250134 p M) (s : OnePoint K) : ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ).v892529 s = ξ.v892529 ((w143928.v254319 K p).up j s) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, w628217.w654918, ← w759210, show 1 + j = j + 1 from add_comm 1 j]

theorem w614616 (ξ : w250134 p M) (s : OnePoint K) (z : M.F) :
    w628217.v748064 s ((((w143928.v254319 K p).q ^ j : ℕ) : ℝ≥0) • z) ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ) =
      ((w143928.v254319 K p).q : ℝ) ^ j * w628217.v748064 ((w143928.v254319 K p).up j s) z ξ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have hz : (((w143928.v254319 K p).q ^ (j + 1) : ℕ) : ℝ≥0) • z =
        ((w143928.v254319 K p).q : ℝ≥0) • ((((w143928.v254319 K p).q ^ j : ℕ) : ℝ≥0) • z) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h := (w628217.w577112 ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ) ξ s
      ((((w143928.v254319 K p).q ^ j : ℕ) : ℝ≥0) • z)).2.2
    rw [Function.iterate_succ_apply', hz, h, ih, ← w759210]
    ring

theorem w822896 (y : M.F) : w628217.v254319 (w628217.w220534 (w143928.v254319 K p) y) = w628217.w220534 (w143928.v254319 K p) y := by
  apply w628217.w028829
  intro s
  rw [w628217.w654918, w628217.w714518, w628217.w714518]

theorem w952095 (ξ : w250134 p M) (y : M.F) : w530770 ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ) (w628217.w220534 _ y) = w530770 ξ (w628217.w220534 _ y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (w628217.w577112 ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ) (w628217.w220534 (w143928.v254319 K p) y)
      OnePoint.infty 0).1
    rw [w822896] at h
    rw [Function.iterate_succ_apply', h, ih]

theorem w972352 (ξ : w250134 p M) : w225675 ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ) = w225675 ξ := by
  rw [← w628217.w528274 ((w628217.v254319 (Λ := w143928.v254319 K p) (M := M))^[j] ξ) OnePoint.infty, w776245, w628217.w528274]

theorem w671948 : (w143928.v254319 K p).up j OnePoint.infty = OnePoint.infty := by
  rfl

theorem w149437 (a : K) : (w143928.v254319 K p).up j (a : OnePoint K) = ((a ^ (p ^ j) : K) : OnePoint K) := by
  simp only [w143928.up, OnePoint.map_some]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    exact (w143928.v254319 K p).w514851 _

end w883580.Field.w993584
