module

public import P.M54925
public import P.M87166
public import P.M75790

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace w357961.w560388.w912045
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev w479769 (a b : ℕ) : w816164 Ω := X.v945348 (w392221 a b)
abbrev w389865 (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (w353116 0 a b s)
abbrev v004607 (a b : ℕ) (s : OnePoint (w702044 p)) : Ω.F := w915879 (X.w110838 a) (w389865 X a b 1) s
abbrev v229546 (a b : ℕ) (s : OnePoint (w702044 p)) : Ω.F := w255853 (X.ζ (v657442 (v663444 a))) (w389865 X a b 1) (X.ζ (v657442 (v663444 b))) s

omit [Fact p.Prime] in
theorem w826190 (v : w617383 p m) : w480725 (v657442 v) := .inl (Submodule.fg_span_singleton v)
theorem w816860 (a : ℕ) (c : ℝ) : (X.w110838 a).up.v008408 {c} = 0 := by
  rw [X.w778701, X.w972567 (a := a) Finsupp.single_eq_same, X.w523976]

include h
theorem w571124 : (w479769 X a b).up = X.ζ (.span _ {v663444 a, v663444 b}) := by rw [(X.w646789 _ (w572487 h)).1, w437026 h]
theorem w658200 (s : ZMod (p ^ (m + 1))) : (w479769 X a b).w746031 (w389865 X a b s) :=
  X.w834862 (.inl (w721190 0 s)) (w417160 ((w755197 0 s).trans (w437026 h).ge))
theorem w937054 (s : OnePoint (w702044 p)) : (w479769 X a b).w746031 (v004607 X a b s) :=
  w785997 (X.w929397 _ _).1 (w658200 X h 1) (X.w929397 _ _).2 s

theorem w216472 : (X.w110838 a).w807418 ⊞₂ (w479769 X a b).up = X.ζ (v657442 (v663444 b)) := by
  rw [X.w198644, w571124 X h, X.w727006.mod _ _ (.inr (w995239 1 a)) (.inl (w779067 _ _)), w907712, w025503 h,
    X.w727006.top, w661912, w360789]

theorem w614159 (s : OnePoint (w702044 p)) : v229546 X a b s = v004607 X a b s ⊞₂ (w479769 X a b).up := by
  rw [v229546, ← w216472 X h, ← X.w778701]
  exact w062099 (X.w929397 _ _).1 (w658200 X h 1) (X.w929397 _ _).2 s

theorem w371456 : v229546 X a b (1 : w702044 p) = w389865 X a b 1 ⊞₂ (w479769 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := w002594 (p := p) (m := m) h
  have fib := X.w727006.w445052 g 1
  rw [w077249 h₀ h₁, w077249 h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, w661912, ← w571124 X h] at fib
  have one : v343061 (K := w702044 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : w702044 p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (w702044 p)))
  rwa [one] at fib

theorem w684561 : v004607 X a b (1 : w702044 p) = w389865 X a b 1 :=
  (w479769 X a b).w224517.v193183 (w937054 X h _) (w658200 X h 1) ((w614159 X h _).symm.trans (w371456 X h))

theorem w599426 (s : w702044 p) : X.a (w691818 p m a b) • v229546 X a b s = v229546 X a b (1 - s : w702044 p) := by
  obtain ⟨g, h₀, h₁⟩ := w002594 (p := p) (m := m) h
  have base := congrArg (w904492.w628217.v892529 · ((1 - s : w702044 p) : OnePoint (w702044 p))) (X.w727006.base g)
  simp only [w865830, w077249 h₀ h₁, h₀, h₁] at base
  rw [v229546, w119045, X.w217645 _ (w826190 _), X.w217645 _ (w826190 _), X.w217645 _ (.inl (w721190 0 1)), w650187, w650187,
    w926530 h, w346525 h, w051470 h, w724709, ← w427782]
  exact base.symm

theorem w882877 (s : w702044 p) : X.a (w691818 p m a b) • v004607 X a b s = v004607 X a b (1 - s : w702044 p) := by
  have fix := X.w684678 (w053532 (p := p) (m := m) h)
  have up : X.a (w691818 p m a b) • (w479769 X a b).up = (w479769 X a b).up := congrArg w816164.up fix
  have w807418 : X.a (w691818 p m a b) • (w479769 X a b).w807418 = (w479769 X a b).w807418 := congrArg w816164.w807418 fix
  have w990904 := w033884.w990904 (X.a (w691818 p m a b)) (w937054 X h s)
  rw [up, w807418] at w990904
  refine (w479769 X a b).w224517.v193183 w990904 (w937054 X h _) ?_
  rw [← w614159 X h, ← w599426 X h, w614159 X h, w033884.w658576, up]

theorem w515345 (D : ℕ) (t : (w702044 p)ˣ) : X.a (w691818 p m a b) • w287216 ((X.w110838 a).tor p D t)⁻¹ • w389865 X a b 1 =
    X.a (w519805 a (v663444 b)) • w287216 ((X.w110838 a).tor p D t)⁻¹ • w389865 X a b (-1) := by
  have fix : X.w677758 (w657456 b (-1)) (X.w110838 a) = X.w110838 a := X.w684678 (w296183 _ b _)
  rw [w691818, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (w657456 b (-1))), X.w434651, fix, mul_smul,
    X.w217645 _ (.inl (w721190 0 1)), w839345 h, one_mul, Units.val_neg, Units.val_one]

theorem w370752 (D : ℕ) {σ τ : (w702044 p)ˣ} (e : (σ : w702044 p) + τ = 1) :
    w623087 (X.a (w519805 a (v663444 b)) • w287216 ((X.w110838 a).tor p D σ)⁻¹ • w389865 X a b (-1))
      (w287216 ((X.w110838 a).tor p D τ)⁻¹ • w389865 X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : w702044 p) ^ p ^ D = (τ : w702044 p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (w886048 (w816860 X a) (w684561 X h) D σ).smul (X.a (w691818 p m a b))
  rw [w882877 X h, w515345 X h, pow] at left
  have both := left.symm.trans (w886048 (w816860 X a) (w684561 X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem w331568 (D : ℕ) : (X.w110838 a).v286093 p D 1 (w389865 X a b 1) :=
  w191846 p (w161648 (w816860 X a) (w684561 X h)) D

end w357961.w560388.w912045
