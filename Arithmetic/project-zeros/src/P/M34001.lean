module

public import P.M38286
public import P.M38995
public import P.M06998
public import P.M37816

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

namespace w584766
variable {σ : w584766} {m m' : ℕ → ℕ}
def v718277 (σ : w584766) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem w903970 (σ : w584766) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := by
  exact σ.w578772.eventually_ge_atTop 1
theorem v718277.mono (h : σ.v718277 m) (le : ∀ J, m' J ≤ m J) : σ.v718277 m' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun J w513829 => le_trans (by gcongr; exact le J) w513829⟩
theorem v718277.add (h : σ.v718277 m) (h' : σ.v718277 m') : σ.v718277 fun J => m J + m' J := by
  exact w113337.w493815.add h h'
theorem v718277.v305283 (h : σ.v718277 m) (k : ℕ) : σ.v718277 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J w513829 => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left w513829 (by positivity)
theorem w879936 (σ : w584766) : σ.v718277 fun _ => 1 := by
  exact w113337.w363778 σ 1
theorem v718277.v951855 (h : σ.v718277 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * w894435 (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have hC := (w243668.w342038 h).const_mul |C|
  rw [mul_zero] at hC
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hf, w113337.w580555 σ] with J w513829 pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, mul_div_assoc']
  gcongr
  exact w513829.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (Nat.cast_nonneg _) (w075866 _)))
theorem v718277.w342038 (h : σ.v718277 m) : Tendsto (fun J => w894435 (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [w113337.w493815.w549371 h (half_pos hε), w113337.w580555 σ] with J w513829 pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (w075866 _) pos.le), div_lt_iff₀ pos]
  linarith [mul_pos hε pos]
end w584766

namespace w243668
open v746865
variable {A : v746865} {σ : w584766} {l : w243668 A σ} {S : ℕ → A.M.Sub Unit}

theorem w954813 {hS : ∀ J, A.v968609 (S J)} {ϑ : ℝ} :
    v156606 ϑ (v121055 S hS) ≤ l ↔ w098372 σ S (fun J => w990057 (σ.u J) ϑ • 1) l.S l.t := by
  exact w444716.trans (w584627 (S' := S) (t' := fun J => w990057 (σ.u J) ϑ • 1)
    fun _ => Fintype.equivFin Unit)
variable {d : v622112 A} (R : (v956908 d σ).Real)
theorem w885672 (h : l.w909248) (hS : ∀ J, A.v968609 (S J)) (φ : ℝ) :
    Tendsto (fun J => d.w921249 (w550236 (l.S J) (S J))
      (Matrix.fromCols (l.t J) (w990057 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.tow738040.w907786 (R.U l ⊔ R.C.w857491 (-φ) (R.U (v121055 S hS))))) := by
  have lim := ((h.mono (w611988 l (v156606 φ (v121055 S hS)))).U R).2.2
  have e : R.U (v156606 φ (v121055 S hS)) = R.C.w857491 (-φ) (R.U (v121055 S hS)) := R.w565971 φ _
  rw [w273717 R, e] at lim
  refine lim.congr fun J => congrArg (· / σ.u J) ((w232475 d J).trans ?_)
  refine w013190 d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit))
    (w999643 (l.word J) (hS J)) (fun x => ?_) ?_
  · change _ ∧ _ ↔ _ ∧ _
    exact and_congr Iff.rfl w805911
  · rintro k (a | u) <;> rfl
end w243668
end w357961
