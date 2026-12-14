module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M71756
public import P.M16091
public import P.M52460
public import P.M32286

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127.w206696

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w781461 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (θ : ℝ≥0) : (w134067 P θ).v364617 m k₀ k₁ := by
  obtain ⟨hanti, hle, w579418, hsupp⟩ := hP
  refine ⟨fun k i j hij => min_le_min_right _ (hanti k hij), fun j k => (min_le_left _ _).trans (hle j k),
    fun j k hj => by simp [w134067, w579418 j k hj], fun j k w713276 => hsupp j k ?_⟩
  intro h0
  apply w713276
  simp [w134067, h0]

theorem w342970 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (θ : ℝ≥0) : (w620148 P θ).v364617 m k₀ k₁ := by
  obtain ⟨hanti, hle, w579418, hsupp⟩ := hP
  refine ⟨fun k i j hij => tsub_le_tsub_right (hanti k hij) _, fun j k => tsub_le_self.trans (hle j k),
    fun j k hj => by simp [w620148, w579418 j k hj], fun j k w713276 => hsupp j k ?_⟩
  intro h0
  apply w713276
  simp [w620148, h0]

theorem w650219 (P : w189047) (θ : ℝ≥0) (h η : ℝ) :
    (w134067 P θ).w321324 h η = fun j μ => min (P.w321324 h η j μ) θ := by
  funext j μ
  unfold w189047.w321324 w134067
  split_ifs <;> simp

theorem w562361 (P : w189047) (θ : ℝ≥0) (h η : ℝ) :
    (w620148 P θ).w321324 h η = fun j μ => P.w321324 h η j μ - θ := by
  funext j μ
  unfold w189047.w321324 w620148
  split_ifs <;> simp

end w920300.v599355.w594127.w206696
