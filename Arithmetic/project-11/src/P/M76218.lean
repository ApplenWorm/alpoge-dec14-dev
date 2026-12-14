module

public import P.M97127
public import P.M92897
import P.M27065
import P.M16222
import P.M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w325239
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062 w765227 w830403

section w710469
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : v287062 a}
theorem w572173 (X : v287062 a) : w924358 (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.w224517, w646004 X 1, w465020 X 1, w132681 X 1⟩
theorem w485879 (h : v874542 G X) (i : ℕ) : X.w628572 0 (G.f i) ∧ X.w628572 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.w381038 (w689043 0) (by simp) (v107074 i) (.inl (by simp [hi.symm])), h.w320653 X hi⟩
theorem w298941 (h : v874542 G X) : X.w628572 0 G.V ∧ X.w628572 0 G.V' :=
  ⟨X.w224517.w867545 h.1 h.2.2.1, X.w224517.w867545 h.2.1 h.2.2.2⟩
theorem w814743 (G : v287062 a) (y : M.F) :
    w316019 (G.f 1) (G.h 1) y ≤ w316019 (G.f 0) (G.h 0) y + w316019 G.V G.V' y := by
  rw [w333780, w524546, w316019, w316019, w316019]
  linarith [w828581 y (G.h 0) G.V, w828581 y (G.f 0) G.V']
theorem w767121 {d : w202324 a b} {X' : v287062 b} (h : d.w891620 X X') :
    d.w392085 X.V = X'.V ∧ d.w392085 X.V' = X'.V' := by
  have f (i) : d.tow976979.w392085 (X.f i) = X'.f i := (h.F (v107074 i)).symm
  have g (i) : d.tow976979.w392085 (X.h i) = X'.h i := (h.H (w689043 i)).symm
  constructor
  · rw [V, V, w202324.w392085, w739792 _ (by rw [f, f, X.w365569, X'.w365569]), f, f]
  · rw [V', V', w202324.w392085, w739792 _ (by rw [g, g, X.w332361, X'.w332361]), g, g]
end w710469

theorem w160910 (X : v287062 a) (t : OnePoint K) : w560912.w746031 X.V X.V' ((w351248 X.w803705).v892529 t) := by
  rw [w904430, w865830]
  exact w275538 p _ _ t X.w816516 (w437253 fun s => by
    rw [w568373]; exact (X.w863753.w341521 s).1)

variable {X G : v287062 a} {ε : ℝ} {Φ : v996760 X ε}
theorem v685013 {η η' : ℝ} {Z : M.F} (h : Φ.v010796 η Z) (le : η ≤ η') : Φ.v010796 η' Z := fun w512847 =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (w603083 Z)) _).trans (h w512847)
theorem w245844 {η η' : ℝ} (h : Φ.v240138 η) (le : η ≤ η') : Φ.v240138 η' := fun N φ hφ n n' hn hk =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (w603083 n)) _).trans (h N φ hφ n n' hn hk)
theorem w663189 (Φ : v996760 X ε) : w225675 Φ.H₀ ≤ w225675 X.w725965 + ε := by linarith [(abs_le.1 Φ.norm).2]
theorem w204137 (Φ : v996760 X ε) : w225675 Φ.b ≤ w225675 Φ.H₀ := Φ.w800454.w437044
theorem w795898 (Φ : v996760 X ε) : w225675 Φ.w283160 ≤ w225675 X.w725965 + ε + (p + 1) / 2 * w225675 (X.f 0) := by
  have h := w933315 Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [w360789, ← w225675, ← w225675, ← w225675, w889675, X.w224517.w362796] at h
  push_cast at h
  rw [v996760.w283160]
  linarith [w204137 Φ, w663189 Φ]

section Pos
variable (hΦ : ∀ Z, Φ.v010796 0 Z)
include hΦ
theorem w791108 {n n' : M.F} (hn : w560912.w880964 n n') (h : X.w628572 0 n ∧ X.w628572 0 n')
    (star : ∀ s, w560912.w746031 n n' (X.F (w924615 s))) : w316019 n n' Φ.H₀ ≤ 0 := by
  have sum : ∑ s, w530770 (X.F (w924615 s)) n + ∑ s, w530770 (X.F (w924615 s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.w584887 _).1 (star s)
  rw [w316019]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem w571224 (hc : v874542 X G) : w316019 (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  w791108 hΦ (w646004 G 2) (w485879 hc.symm 2) fun s =>
    hc.w381038 (w689043 2) (by simp) (w888454 s) (.inl (by cases s <;> simp [w924615]))
theorem w635588 (hc : v874542 X G) : w316019 G.V G.V' Φ.H₀ ≤ 0 :=
  w791108 hΦ G.w816516 (w298941 hc.symm) fun s => (hc.w341521 s).2.1
end Pos

theorem w832177 {Ψ : v996760 X.v757872 ε} (hΨ : ∀ Z, Ψ.v010796 0 Z) (hc : v874542 X G) :
    G.w628572 0 (a.w392085 (w825630 p 0 1) Ψ.w283160) := by
  have h := w471909 a (w825630 p 0 1) (Ψ.w856752 hc.v757872 (w571224 hΨ hc.v757872) 0).2
  rw [w150260, w810725, w463884, w556330, zero_add, Equiv.swap_apply_right] at h
  exact h.symm

end w357961.w080701.w325239
