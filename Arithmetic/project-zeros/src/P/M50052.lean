module
public import P.M87576
public import P.M91504
public import P.M24918
public import P.M41619

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w264789
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w883580 w883580.Field w920300.w541013.w415458

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w232090 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ (F : E.w958371) (j : Fin F.M),
    v780494 (fun o => E.w.w623945 1 (w876644 F j) o ≠ E.w.w623945 1 F.X o + (1 : 𝓞 L) * E.w.w623945 1 (F.w220291 j) o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE F j => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have w747623 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have w190203 : 0 < F.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have w685501 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have w835752 : F.q₁ * E.Υ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_mul_le_self _ _
  have himp : ∀ o, E.w.w623945 1 (w876644 F j) o ≠ E.w.w623945 1 F.X o + (1 : 𝓞 L) * E.w.w623945 1 (F.w220291 j) o →
      ∃ d ∈ (Finset.univ : Finset E.w.D), F.q - F.q₁ ≤ (F.X o d).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have w573381 : ∀ d, (w876644 F j o d).val = (F.X o d).val + (F.w220291 j o d).val := by
      intro d
      have h1 := hno d (Finset.mem_univ _)
      have h2 := ZMod.val_lt (F.w220291 j o d)
      simp only [w876644, w541013.w947723]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (F.w220291 j o d).val < F.q),
        Nat.mod_eq_of_lt (by omega)]
    simp only [v690086.w178017.w623945, w883580.Field.w136914, w573381, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (w883580.w961856.w283086 himp).trans ?_
  refine (w883580.Field.w743368.w521121 _ _).trans ?_
  have hUX : w369767 F.X := w812984 (E' := fun ω k => F.w220291 k ω) F.w405995
  have hd : ∀ d, v780494 (fun o => F.q - F.q₁ ≤ (F.X o d).val) ≤ ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) := by
    intro d
    have w660390 : w369767 (fun o => F.X o d) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod F.q) d) :=
        fun y => ⟨fun _ => y, rfl⟩
      exact w369767.comp hUX (w904530 _ hs)
    have := w883580.w961856.w386162 w660390 (F.q - F.q₁)
    rwa [Nat.sub_sub_self w685501] at this
  refine (Finset.sum_le_sum fun d _ => hd d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.w654594.1
  obtain ⟨-, -, w874779, w691213, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hc1 : 1 ≤ E.w229224 := le_trans (by norm_num) hcR
  have w108647 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) w874779
  have w055743 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) w691213
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    simp only [w541013.Υ, Nat.cast_pow]
    exact this
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.w982104
    have w462571 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have w512847 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have w255358 : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast w190203
  have w965393 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast w747623
  have w313343 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have w594193 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hlo 2).trans hY
  have w502249 : ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) ≤ 1 / (E.g.β * E.sc.T) ^ 2 := by
    rw [div_le_div_iff₀ w255358 (by positivity)]
    have h1 : ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) ≤ (F.q : ℝ) := by exact_mod_cast w835752
    have h2 : ((F.q₁ : ℕ) : ℝ) * (E.g.β * E.sc.T) ^ 2 ≤ ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) :=
      mul_le_mul_of_nonneg_left w594193 (Nat.cast_nonneg _)
    linarith
  have w843468 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ w055743.le
    rwa [inv_mul_cancel₀ w055743.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ))
      ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 2) :=
        mul_le_mul hD w502249 (by positivity) (by linarith)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have w551961 : 0 < E.sc.τ := by nlinarith
        have h3 : E.sc.τ * (E.g.β * E.sc.T) ^ 2 = (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by ring
        rw [h3]
        have h4 : E.g.β * E.sc.T * E.sc.T ≤ (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by
          have := mul_le_mul_of_nonneg_right w843468 (by positivity : (0 : ℝ) ≤ E.g.β * E.sc.T * E.sc.T)
          nlinarith
        nlinarith

end w920300.w541013.w264789

end
