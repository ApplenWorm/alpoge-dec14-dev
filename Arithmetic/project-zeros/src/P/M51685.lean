module
public import P.M03453
public import P.M29159
public import P.M32921

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

def w713698 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ →
    sc.T ^ C * w397086 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log w397086 → w683295 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
        ∀ (v : Fin 3) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
          w369767 (fun o => (B' o, Z o)) →
            w225675 ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z) ^ 2 ≤ w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o))) ^ 2 + C * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ)

theorem w953737 : w713698 := by
  obtain ⟨w685684, hU⟩ := w161017.w146303
  obtain ⟨c, w473844, hL⟩ := w451662.w514378
  refine ⟨c, max w685684 0 + max w473844 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ hN hR h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 J ζ hζ
    v B' Z w182151
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.w350050.1)
  have hq : sc.T ^ w473844 * w397086 ≤ Q := le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le w857782 (le_trans (le_max_left _ _) (le_add_of_nonneg_left (le_max_right _ _))))
    (Nat.cast_nonneg _)) h3
  have w512847 : w369767 Z := v477383.w723595 v477383.w650351 _ w182151
  have w974735 := hU hR.env.w350050 hR.env.w219237 ζ hζ (some (w592841 v)) Z w512847
  have w800715 := hL hN hR h1 h2 hq h4 h5 w911673 h7 w376869 w004267 w754179 J v B' Z w182151
  have he : (0 : ℝ) ≤ w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) := by positivity
  have w768911 : w685684 * (w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ)) ≤
      max w685684 0 * (w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  have w686387 : w473844 * (w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ)) ≤
      max w473844 0 * (w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  nlinarith [w974735, w800715, w768911, w686387]

end w920300.v468098.w990366
