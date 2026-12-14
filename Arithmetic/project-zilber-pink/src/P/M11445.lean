module

public import P.M54925
public import P.M87166
public import P.M75790

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace w357961.w560388.w912045
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)
  {a b : ℕ} (h : a ≠ b)

abbrev w479769 (a b : ℕ) : w816164 Ω := X.v945348 (w392221 a b)
abbrev w389865 (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (w353116 0 a b s)
abbrev v004607 (a b : ℕ) (s : OnePoint (w702044 p)) : Ω.F := w915879 (X.w110838 a) (w389865 X a b 1) s
abbrev v229546 (a b : ℕ) (s : OnePoint (w702044 p)) : Ω.F :=
  w255853 (X.ζ (v657442 (v663444 a))) (w389865 X a b 1) (X.ζ (v657442 (v663444 b))) s

omit [Fact p.Prime] in
theorem w826190 (v : w617383 p m) : w480725 (v657442 v) := .inl (Submodule.fg_span_singleton v)
theorem w816860 (a : ℕ) (c : ℝ) : (X.w110838 a).up.v008408 {c} = 0 := by
  rw [X.w778701, X.w972567 (a := a) (by simp), X.w523976]
include h
theorem w571124 : (w479769 X a b).up = X.ζ (.span _ {v663444 a, v663444 b}) :=
  (X.w646789 _ (w572487 h)).1.trans (congrArg X.ζ (w437026 h))
theorem w658200 (s : ZMod (p ^ (m + 1))) : (w479769 X a b).w746031 (w389865 X a b s) :=
  X.w834862 (.inl (w721190 0 s)) (w417160 ((w755197 0 s).trans (w437026 h).ge))
theorem w937054 (s : OnePoint (w702044 p)) : (w479769 X a b).w746031 (v004607 X a b s) :=
  w785997 (X.w929397 _ _).1 (w658200 X h 1) (X.w929397 _ _).2 s
theorem w216472 : (X.w110838 a).w807418 ⊞₂ (w479769 X a b).up = X.ζ (v657442 (v663444 b)) := by
  rw [X.w198644, w571124 X h, X.w727006.mod _ _ (.inr (w995239 1 a)) (.inl (w779067 _ _)), w907712,
    w025503 h, X.w727006.top, w305512]
theorem w614159 (s : OnePoint (w702044 p)) : v229546 X a b s = v004607 X a b s ⊞₂ (w479769 X a b).up := by
  rw [v229546, ← w216472 X h, ← X.w778701 a]
  exact w062099 (X.w929397 _ _).1 (w658200 X h 1) (X.w929397 _ _).2 s
theorem w371456 : v229546 X a b (1 : w702044 p) = w389865 X a b 1 ⊞₂ (w479769 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := w002594 (p := p) (m := m) h
  rw [w661912, w571124 X h]
  convert X.w727006.w445052 g 1 using 2 <;> simp [h₀, h₁, w077249 h₀ h₁, ZMod.val_one, v343061]
theorem w684561 : v004607 X a b (1 : w702044 p) = w389865 X a b 1 := by
  have e := congrArg (· ⊞₂ (w479769 X a b).w807418) ((w614159 X h _).symm.trans (w371456 X h))
  simpa only [(w479769 X a b).w224517.w527326 (w937054 X h _),
    (w479769 X a b).w224517.w527326 (w658200 X h 1)] using e
theorem w599426 (s : w702044 p) : X.a (w691818 p m a b) • v229546 X a b s = v229546 X a b (1 - s : w702044 p) := by
  obtain ⟨g, h₀, h₁⟩ := w002594 (p := p) (m := m) h
  have e := X.w727006.base g
  simp only [h₀, h₁, w077249 h₀ h₁] at e
  rw [w119045, w389865, X.w217645 _ (w826190 _), X.w217645 _ (.inl (w721190 0 1)),
    X.w217645 _ (w826190 _), w650187, w650187, w346525 h, w051470 h, w724709, w926530 h,
    ← w427782, w255853, ← w865830, ← e, w865830]
theorem w882877 (s : w702044 p) : X.a (w691818 p m a b) • v004607 X a b s = v004607 X a b (1 - s : w702044 p) := by
  set g := X.a (w691818 p m a b)
  have M := X.w684678 (w053532 h)
  have up : g • (w479769 X a b).up = _ := congrArg w816164.up M
  have k := w033884.w990904 g (w937054 X h s)
  rw [up, show g • (w479769 X a b).w807418 = _ from congrArg w816164.w807418 M] at k
  have e := congrArg (g • ·) (w614159 X h s)
  rw [w599426 X h, w614159 X h, w033884.w658576, up] at e
  simpa only [(w479769 X a b).w224517.w527326 k, (w479769 X a b).w224517.w527326 (w937054 X h _)] using
    congrArg (· ⊞₂ (w479769 X a b).w807418) e.symm
theorem w515345 (D : ℕ) (t : (w702044 p)ˣ) : X.a (w691818 p m a b) • w287216 ((X.w110838 a).tor p D t)⁻¹ •
    w389865 X a b 1 =
    X.a (w519805 a (v663444 b)) • w287216 ((X.w110838 a).tor p D t)⁻¹ • w389865 X a b (-1) := by
  rw [w691818, map_mul, mul_smul, ← map_inv ((X.w110838 a).tor p D), ← mul_smul (X.a (w657456 b (-1))),
    X.w434651, mul_smul, w389865, X.w217645 _ (.inl (w721190 0 1)), w839345 h, w248723.w110838,
    X.w684678 (w296183 _ b _), one_mul, Units.val_neg, Units.val_one]
theorem w370752 (D : ℕ) {σ τ : (w702044 p)ˣ} (e : (σ : w702044 p) + τ = 1) :
    w623087 (X.a (w519805 a (v663444 b)) • w287216 ((X.w110838 a).tor p D σ)⁻¹ • w389865 X a b (-1))
      (w287216 ((X.w110838 a).tor p D τ)⁻¹ • w389865 X a b 1) (6 / (p : ℝ) ^ D) := by
  have fr : (1 - (σ : w702044 p) ^ p ^ D : w702044 p) = (τ : w702044 p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have n := w886048 (w816860 X a) (w684561 X h) D
  have hs := ((n σ).smul (X.a (w691818 p m a b))).symm
  rw [w515345 X h, w882877 X h, fr] at hs
  exact (hs.trans (n τ)).mono (by ring_nf; rfl)
theorem w331568 (D : ℕ) : (X.w110838 a).v286093 p D 1 (w389865 X a b 1) :=
  w191846 p (w161648 (w816860 X a) (w684561 X h)) D
end w357961.w560388.w912045
