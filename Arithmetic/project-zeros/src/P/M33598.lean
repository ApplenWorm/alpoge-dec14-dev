module

public import P.M08298
public import P.M00916
import P.M23067
import P.M77798

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w315015 {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {S S' Λ e : ℝ} (h : v974137 y S Λ e) (hΛ : 0 ≤ Λ)
    (hS : S ≤ S') : v974137 y S' Λ e := by
  intro X X' hX hX' τ h0 h1 hpr
  refine (h X X' hX hX' τ h0 h1 hpr).trans ?_
  unfold w001460
  gcongr

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w341571 {θ : ℝ≥0} (hθ : θ ≤ 1) {y : w889322 w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : v974137 y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    v974137 (w792382 θ q' y) S (Λ + 20) e := by
  have w713276 : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [w182047.w614575, Real.log_prod (w713276 q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [w182047.w614575, Real.log_prod (w713276 q')]
    exact hq'
  have hpre : w607383 θ q' y = w062687 θ Prod.snd
      (v663963 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => w961946 a.1 a.2)
        (w182047.w028835 q') y) := rfl
  have h1 : v974137 (w607383 θ q' y) S (Λ + 2 * θ) e := by
    rw [hpre]
    exact w498021 θ Prod.snd hc' (w892367 _ h)
  have h2 : v974137 (v815277 2 Prod.fst Prod.snd (w607383 θ q' y)) S
      (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    w712419 2 (w498021 2 Prod.snd hc' (w498021 2 Prod.fst hc h1))
  refine w132258 (w911124 h2) ?_ le_rfl
  have w663229 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

end w920300.v477383
