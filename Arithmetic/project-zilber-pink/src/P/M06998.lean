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
  tendsto_const_nhds.div_atTop σ.w578772
theorem w584766.w125888 (σ : w584766) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a))
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine w113337.w780586 (fun ε hε => ?_) (fun ε hε => ?_) hg <;>
  filter_upwards [h, w113337.w027654 σ c hε] with J h h' <;> linarith [abs_le.1 h]
theorem w584766.w456953 (σ : w584766) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (w990057 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) :=
  w113337.w320129 σ ϑ
namespace w243668
open v746865
variable {A : v746865} {σ : w584766}

theorem w091305 (d : v622112 A) {S : A.M.Sub Unit} (hS : A.v968609 S)
    {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.w921249 (w550236 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - w322504.w553964 S) * Real.log n| ≤ 3 * w894435 3 := by
  have hn := h₀.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast h₀
  have key := d.w760739 (S₀ := (⊤ : A.M.Sub Unit)) (t := 1) w515103 (v747052.Sub.v117787 _) hS
    (inv_pos.2 h₀) fun _ _ => by simpa using (one_le_inv₀ hnR).2 (by exact_mod_cast h₁)
  rw [v622112.w592511, v747052.Sub.w814341, top_inf_eq, d.w092019 hS, d.w092019 w515103] at key
  have w169351 : d.w921249 (w550236 S ⊤) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.w921249 (w550236 ⊤ S) (n • Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) :=
    w013190 d (Equiv.sumComm Unit Unit) (w999643 w515103 hS) (fun _ => and_comm)
      (by rintro _ (_ | _) <;> simp [hn])
  have w373349 :
      (w550236 (⊤ : A.M.Sub Unit) S).map (Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) = ⊤ :=
    top_le_iff.1 fun y _ => ⟨Sum.elim y 0, v747052.Sub.w509559.2 ⟨trivial, S.1.zero_mem⟩, by
      funext k; cases k; simp [w830422, Fintype.sum_sum_type]⟩
  rw [w169351, d.w372065 (w999643 w515103 hS) _ hn, w373349, w322504.w038050, A.mass, abs_of_pos hnR]
  simp only [Fintype.card_unit, Nat.cast_one, mul_one, Nat.reduceAdd, Real.log_inv,
    Rat.cast_inv] at key ⊢
  convert key using 2
  ring
theorem v290487 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) (h' : ∀ J, A.v968609 (S' J))
    (le : ∀ J, S J ≤ S' J) : (v121055 S h : w243668 A σ) ≤ v121055 S' h' :=
  w411676.2 ⟨fun _ => 1, w776030 fun J k i => by cases k; cases i; simp,
    .of_forall fun J x hx => ⟨by rw [v834731]; exact v747052.Sub.v186788.1 (le J) hx, by simp [v834731]⟩⟩
theorem w607749 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) : (v121055 S h : w243668 A σ) ≤ o :=
  v290487 h (fun _ => w515103) fun _ => le_top
theorem w727262 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => w322504.w553964 (S J)) σ.𝒰 (𝓝 (w973788 σ.𝒰 fun J => w322504.w553964 (S J))) := by
  refine w329950 σ.𝒰 (C := 1) (.of_forall fun J => abs_le.2 ⟨?_, ?_⟩)
  · exact neg_one_lt_zero.le.trans ENNReal.toReal_nonneg
  · exact (w322504.w367611.monotone le_top).trans (by rw [w322504.w038050, A.mass, mul_one]; simp)
variable {d : v622112 A} (R : (v956908 d σ).Real)

theorem w694106 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) :
    R.U (v121055 S h) ≤ R.C.o.pow Unit := by
  rw [v556251.w972527]
  exact (R.mono (w607749 h)).trans R.w231934.le
theorem w917389 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.w282760 (R.U (v121055 S h)) φ = φ * w973788 σ.𝒰 fun J => w322504.w553964 (S J) := by
  have v := tendsto_nhds_unique (w442988 R φ (S := S) (t := fun _ => 1) (w := h)
    (r := w150322 σ) (n := w804050 σ)) (σ.w125888
      (((tendsto_const_nhds.sub (w727262 S)).mul (σ.w456953 (-φ))).congr fun J =>
        (mul_div_assoc _ _ _).symm)
      (.of_forall fun J => w091305 d (h J) (w997806 _ _) (w563396 _ hφ)))
  rw [v556251.w282760, ← R.C.w899563, v556251.w533828 (R.C.w830435 φ _ (R.mem _))
    (v556251.w366062 φ (R.C.w217317 Unit)) le_sup_right, v556251.w823448 φ (R.C.w217317 Unit),
    R.C.tow738040.w464316 Unit]
  erw [v]
  simp only [Fintype.card_unit, Nat.cast_one]
  ring
theorem w584413 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) :
    R.C.v857391 (R.U (v121055 S h)) = w973788 σ.𝒰 fun J => w322504.w553964 (S J) :=
  (w917389 R h zero_le_one).trans (one_mul _)
theorem w161940 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) : R.C.v229830 (R.U (v121055 S h)) :=
  (v556251.w482162 (R.mem _) (w694106 R h)).2 fun φ hφ => by rw [w917389 R h hφ, w584413 R h]
theorem w755402 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) (h' : ∀ J, A.v968609 (S' J))
    (e : Tendsto (fun J => w919496.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (v121055 (fun J => S J ⊓ S' J) fun J => w067405 (h J) (h' J)) = R.U (v121055 S h) := by
  refine (w161940 R _).v561332 (w161940 R h) (R.mono (v290487 _ h fun J => inf_le_left))
    (le_of_eq ?_)
  rw [w584413 R h, w584413 R]
  exact sub_eq_zero.1 (tendsto_nhds_unique ((w727262 S).sub (w727262 fun J => S J ⊓ S' J)) e)
end w243668
end w357961
