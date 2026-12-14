module
public import P.M54722
public import P.M69400

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w730446 (hb : ∀ j, b j = (ω j : L)) (deg : v622112 A) (ℓ : Nat.Primes) (S : w613781.W.M.Sub κ)
    (hS : w613781.W.v968609 S) (a : 𝓞 L) (ha : a ≠ 0) :
    w613781.w979128 ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (w322504.w553964 S) := by
  classical
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have w083048 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have hlg : 0 ≤ w322504.w553964 S := w322504.w847496 S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by
    rw [Module.finrank_eq_card_basis b]
  have w372449 : (0 : ℝ) < Fintype.card D := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC⟩ := w613781.w527688 ω hb deg S hS
  set χ : 𝓞 L → ℝ := fun x => Real.log (ℓ : ℕ) * (w613781.w979128 ω ℓ x S).toReal with w153302
  have hχ : w507151 χ := by
    intro x y hx hy
    simp only [w153302]
    rw [w613781.w926006 ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (w613781.w435944 ω hb ℓ x hx S) (w613781.w435944 ω hb ℓ y hy S)]
    ring
  have hnn : ∀ x : 𝓞 L, x ≠ 0 → 0 ≤ χ x := fun x _ =>
    mul_nonneg w083048.le ENNReal.toReal_nonneg
  have w974735 : ∀ x : 𝓞 L, x ≠ 0 →
      χ x ≤ (Fintype.card D * w322504.w553964 S) * Real.log (NumberField.house (x : L)) + C := by
    intro x hx
    have hw : A.v968609 (w613781.e κ S) := w613781.w918207 S hS
    have hs := deg.summable (v675756 ω (x • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S) hw
    have hsum := A.w337974 hs
    have hle : Real.log (ℓ : ℕ) * A.w884184 ℓ (v675756 ω (x • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S) ≤
        A.v918804 (v675756 ω (x • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S) :=
      hsum.le_tsum ℓ (fun j _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast j.2.one_lt.le))
        (by rw [A.w868590]; exact ENNReal.toReal_nonneg))
    have h1 : χ x = Real.log (ℓ : ℕ) * A.w884184 ℓ (v675756 ω (x • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S) := by
      simp only [w153302]; rw [A.w868590]; rfl
    rw [h1]
    exact hle.trans (hC x hx)
  have hint : ∀ q : ℤ, q ≠ 0 →
      χ (q : 𝓞 L) = (Fintype.card D * w322504.w553964 S) * (padicValInt ℓ q : ℝ) * Real.log (ℓ : ℕ) := by
    intro q hq
    simp only [w153302]
    rw [w613781.w199224 ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring
  have key := hχ.w902383 (ℓ := (ℓ : ℕ)) hnn w974735 hint a ha
  simp only [w153302] at key
  rw [hd] at key
  have hT : (w613781.w979128 ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * w322504.w553964 S := by
    have h2 : Real.log (ℓ : ℕ) * (w613781.w979128 ω ℓ a S).toReal =
        Real.log (ℓ : ℕ) * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * w322504.w553964 S) := by
      rw [key]; field_simp
    exact mul_left_cancel₀ w083048.ne' h2
  rw [← ENNReal.ofReal_toReal (w613781.w435944 ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end w493996

end w883580.Field
