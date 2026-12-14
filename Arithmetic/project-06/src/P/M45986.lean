module

public import P.M49694
import P.M50206

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w042289
open v747052.Sub w322504
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def w615550 (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => w194193 (g i.1) (q i.1) e i.2 j

abbrev w947419 (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := w498900 (fun v => Sigma.mk v) Λ

theorem w513946 (Λ : ∀ v, M.Sub (Fin (q v))) : w553964 (w947419 q Λ) = ∑ v, w553964 (Λ v) :=
  w664505 Function.bijective_id Λ

theorem w234715 (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (w947419 q Λ).v663963 (w615550 g q e) = ⨅ v, (Λ v).v663963 (w194193 (g v) (q v) e) :=
  w998530 fun _ => (v205885.trans (w410740 _)).trans (Iff.symm v048871)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem w439646 (e : ℕ) : (𝔟.b e).map (w615550 g q e) ≤ w947419 q fun v => 𝔟.w324956 (g v) (q v) :=
  w412472 _ fun v => (w210696 (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).v663963 (w741098 (g v) e)).map (trunc K (q v) e)) e)

theorem w563697 : w046221 𝔟.b (∏ v, w881701 (g v) 0 ^ q v) (∑ v, q v) :=
  w046221.v227210 _ fun v => (w046221.v957874 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem v364800 : ∏ v, w881701 (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (coeff · 1) h
    have h₁ := congrArg (coeff · 0) h
    simp only [w881701, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include w560302

theorem w322145 (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    w553964 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.v663963 (w615550 g q _)) - w553964 (𝔟.b e) =
      w553964 (M := M) ((𝔟.b (e + ∑ v, q v)).map (w615550 g q _) ⊓ T) := by
  have w577065 := w563697 𝔟 q hg
  have w441061 : v663963 (w615550 g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (v175771 g hg w560302 q e).2
  have htop : (T.v663963 (w615550 g q (e + ∑ v, q v))).v663963 (w165934 (∏ v, w881701 (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (w122697.1 (w441061.ge.trans (v698166 _ bot_le)))
  rw [w125694 (w011500 (v364800 q hg) e _ w577065.deg) w441061, w394889, v584414, htop,
    inf_top_eq, w577065.comap_eq e _ rfl, add_sub_cancel_right]

theorem w363276 (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => w553964 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).v663963 (w194193 (g v) (q v) _)) -
      w553964 (𝔟.b e)) atTop (𝓝 (∑ v, w553964 (M := M) (𝔟.w324956 (g v) (q v) ⊓ Λ v))) := by
  set T := w947419 q fun v => 𝔟.w324956 (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (w615550 g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => w439646 𝔟 q hg _
  have hlim : Tendsto (fun e => w553964 (I e)) atTop (𝓝 (w553964 T)) := by
    have h := w005753 𝔟 (∑ v, q v)
    simp only [hT, w513946, w476950 _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using w322145 𝔟 q hg w560302 e ⊤
  simp only [← w234715, w322145 𝔟 q hg w560302]
  rw [← w513946, show (w947419 q fun v => 𝔟.w324956 (g v) (q v) ⊓ Λ v) = T ⊓ w947419 q Λ from
    (w325324 _ _ _).symm]
  have w800715 : Tendsto (fun e => w553964 (M := M) (T ⊓ w947419 q Λ) - (w553964 T - w553964 (I e))) atTop
      (𝓝 (w553964 (M := M) (T ⊓ w947419 q Λ))) := by
    simpa using (hlim.const_sub (w553964 T)).const_sub (w553964 (M := M) (T ⊓ w947419 q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le w800715 tendsto_const_nhds (fun e => ?_) fun e =>
    w168669 (inf_le_inf_right _ (hle e))
  have h := w919496.w181751 (L := M.Sub _) (w947419 q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end w042289
end w904492
end w357961
