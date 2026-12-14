module

public import P.M14304
public import P.M09174

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w563396 (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : w990057 u (-φ) ≤ 1 := by
  unfold w990057
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem w584766.v951855 (σ : w584766) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.w578772.const_div_atTop c

theorem w584766.w125888 (σ : w584766) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.v951855 c))
  filter_upwards [h, σ.v543941] with J w513829 pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem w584766.w456953 (σ : w584766) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (w990057 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.w125888 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.v543941.mono fun J w513829 => w409156 w513829.le ϑ)
  filter_upwards [σ.v543941] with J w513829 using (mul_div_cancel_right₀ _ w513829.ne').symm

namespace w243668
open v746865
variable {A : v746865} {σ : w584766}

theorem w091305 (d : v622112 A) {S : A.M.Sub Unit} (hS : A.v968609 S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.w921249 (w550236 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - w322504.w553964 S) * Real.log n| ≤ 3 * w894435 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have w907786 : ∀ {U : A.M.Sub Unit}, A.v968609 U → d.w921249 U (n • (1 : Matrix Unit Unit ℚ)) = w322504.w553964 U * Real.log n :=
    fun hU => by rw [d.w372065 hU _ h₀.ne', d.w092019 hU, v747052.Sub.v117787, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.w921249 (w550236 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.w921249 (w550236 (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    w013190 d (Equiv.sumComm _ _) (w999643 w515103 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.w760739 (t := n • (1 : Matrix Unit Unit ℚ)) w515103
    (by rw [v747052.Sub.w583701 unit, v747052.Sub.v117787]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [v622112.w592511, top_inf_eq, v747052.Sub.w956577 unit, v747052.Sub.w814341, w907786 hS, w907786 w515103,
    ← swap] at key
  have mass : w322504.w553964 (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem v290487 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) (h' : ∀ J, A.v968609 (S' J))
    (le : ∀ J, S J ≤ S' J) : (v121055 S h : w243668 A σ) ≤ v121055 S' h' :=
  w411676.2 ⟨fun _ => w996693 ℚ id, w315006 _, .of_forall fun J x hx => by
    rw [w491894]
    exact ⟨le J hx, rfl⟩⟩

theorem w607749 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) : (v121055 S h : w243668 A σ) ≤ o :=
  v290487 h _ fun _ => le_top

theorem w727262 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => w322504.w553964 (S J)) σ.𝒰 (𝓝 (w973788 σ.𝒰 fun J => w322504.w553964 (S J))) :=
  w329950 σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (w322504.w847496 _), ← A.mass]
    exact w322504.w168669 le_top)

variable {d : v622112 A} (R : (v956908 d σ).Real)

theorem w694106 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) : R.U (v121055 S h) ≤ R.C.o.pow Unit := by
  rw [v556251.w972527, ← R.w231934]
  exact R.mono (w607749 h)

theorem w917389 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.w282760 (R.U (v121055 S h)) φ = φ * w973788 σ.𝒰 fun J => w322504.w553964 (S J) := by
  have lim := σ.w125888 (a := (1 - w973788 σ.𝒰 fun J => w322504.w553964 (S J)) * -φ) ?_
    (.of_forall fun J => w091305 d (h J) (w997806 (σ.u J) (-φ)) (w563396 _ hφ))
  · have w907786 := tendsto_nhds_unique (w442988 R φ (w := h) (r := w150322 σ) (n := w804050 σ)) lim
    have w736987 := R.C.w217317 Unit
    rw [v556251.w282760, ← w924590.w899563, v556251.w533828 (R.C.w830435 φ _ (R.mem _))
      (v556251.w366062 φ w736987) le_sup_right, v556251.w823448 φ w736987, w738040.w464316]
    refine (congrArg (· - _) w907786).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (w727262 S)).mul (σ.w456953 (-φ))

theorem w584413 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) :
    R.C.v857391 (R.U (v121055 S h)) = w973788 σ.𝒰 fun J => w322504.w553964 (S J) :=
  (w917389 R h zero_le_one).trans (one_mul _)

theorem w161940 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) : R.C.v229830 (R.U (v121055 S h)) :=
  (v556251.w482162 (R.mem _) (w694106 R h)).2 fun φ hφ => by rw [w917389 R h hφ, w584413]

theorem w755402 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) (h' : ∀ J, A.v968609 (S' J))
    (e : Tendsto (fun J => w919496.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (v121055 (fun J => S J ⊓ S' J) fun J => w067405 (h J) (h' J)) = R.U (v121055 S h) := by
  refine (w161940 R _).v561332 (w161940 R h) (R.mono (v290487 _ _ fun _ => inf_le_left)) ?_
  rw [w584413, w584413]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((w727262 S).sub (w727262 fun J => S J ⊓ S' J)) e)).le

end w243668
end w357961
