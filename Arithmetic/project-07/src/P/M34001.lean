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
def v718277 (σ : w584766) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem w903970 (σ : w584766) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.w578772.eventually_ge_atTop 1

theorem v718277.mono (h : σ.v718277 m) (le : ∀ J, m' J ≤ m J) : σ.v718277 m' :=
  h.imp fun _ hc => hc.mono fun J w513829 => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans w513829

theorem v718277.add (h : σ.v718277 m) (h' : σ.v718277 m') : σ.v718277 fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith

theorem v718277.v305283 (h : σ.v718277 m) (k : ℕ) : σ.v718277 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J w513829 => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left w513829 (by positivity)

theorem w879936 (σ : w584766) : σ.v718277 fun _ => 1 := ⟨1, σ.w903970.mono fun J w513829 => by simpa using w513829⟩

theorem v718277.v951855 (h : σ.v718277 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * w894435 (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (w243668.w342038 h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.w903970] with J w513829 hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr

theorem v718277.w342038 (h : σ.v718277 m) : Tendsto (fun J => w894435 (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.v951855 (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (w075866 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, w894435]
  · exact le_mul_of_one_le_left (w075866 _) (Nat.one_le_cast.2 e)

end w584766

namespace w243668
open v746865
variable {A : v746865} {σ : w584766} {l : w243668 A σ} {S : ℕ → A.M.Sub Unit}

theorem w954813 {hS : ∀ J, A.v968609 (S J)} {ϑ : ℝ} :
    v156606 ϑ (v121055 S hS) ≤ l ↔ w098372 σ S (fun J => w990057 (σ.u J) ϑ • 1) l.S l.t :=
  w444716.trans (w584627 (S' := S) (t' := fun J => w990057 (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)

variable {d : v622112 A} (R : (v956908 d σ).Real)
theorem w885672 (h : l.w909248) (hS : ∀ J, A.v968609 (S J)) (φ : ℝ) :
    Tendsto (fun J => d.w921249 (w550236 (l.S J) (S J)) (Matrix.fromCols (l.t J) (w990057 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.tow738040.w907786 (R.U l ⊔ R.C.w857491 (-φ) (R.U (v121055 S hS))))) := by
  have lim := ((h.mono (w611988 l (v156606 φ (v121055 S hS)))).U R).2.2
  rw [w273717, show R.U (v156606 φ (v121055 S hS)) = _ from R.w565971 φ _] at lim
  refine lim.congr fun J => ?_
  rw [v678372, w232475]
  congr 1
  refine w013190 d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (w999643 (l.word J) (hS J))
    (fun x => and_congr Iff.rfl w805911) ?_
  rintro k (i | i) <;> rfl

end w243668
end w357961
