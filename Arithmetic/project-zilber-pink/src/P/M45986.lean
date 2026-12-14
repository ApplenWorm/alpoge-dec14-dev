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
  w664505 (f := fun v => Sigma.mk v) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ Λ

theorem w234715 (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (w947419 q Λ).v663963 (w615550 g q e) = ⨅ v, (Λ v).v663963 (w194193 (g v) (q v) e) := by
  rw [w947419, w498900, w322504.v693648]
  refine iInf_congr fun v => ?_
  rw [v747052.Sub.v915491]
  congr 1
  ext i j
  simp [w996693, w615550, Matrix.mul_apply]

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem w439646 (e : ℕ) : (𝔟.b e).map (w615550 g q e) ≤ w947419 q fun v => 𝔟.w324956 (g v) (q v) := by
  refine w412472 _ fun v => ?_
  change (𝔟.b e).map (w194193 (g v) (q v) e) ≤ _
  rw [w210696 (hg v)]
  exact le_iSup (fun e => ((𝔟.b e).v663963 (w741098 (g v) e)).map (trunc K (q v) e)) e

private theorem w033771 (v : Fin k) : (g v 0 0, g v 0 1) ≠ 0 :=
  fun h => hg v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

theorem w563697 : w046221 𝔟.b (∏ v, w881701 (g v) 0 ^ q v) (∑ v, q v) :=
  w046221.v227210 _ fun v => w046221.pow (w046221.v957874 𝔟.sat (w033771 hg v)) (q v)

theorem v364800 : ∏ v, w881701 (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => w033771 hg v <| by
    simpa [w881701, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)

variable (w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include w560302

theorem w322145 (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    w553964 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.v663963 (w615550 g q _)) - w553964 (𝔟.b e) =
      w553964 (M := M) ((𝔟.b (e + ∑ v, q v)).map (w615550 g q _) ⊓ T) := by
  have hP := w563697 𝔟 q hg
  have w441061 : v747052.Sub.v663963 (M := M.tov747052) (w615550 g q (e + ∑ v, q v)) ⊥ =
      v747052.Sub.map (w165934 (∏ v, w881701 (g v) 0 ^ q v) e _) ⊤ := (v175771 g hg w560302 q e).2
  have hlen := w125694 (w011500 (v364800 q hg) e _ hP.deg) w441061
    (𝔟.b (e + ∑ v, q v) ⊓ T.v663963 (w615550 g q _))
  have htop : (T.v663963 (w615550 g q (e + ∑ v, q v))).v663963 (w165934 (∏ v, w881701 (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (v747052.Sub.w122697.1 (w441061 ▸ v747052.Sub.v698166 _ bot_le))
  rw [v747052.Sub.w394889, v747052.Sub.v584414, htop, inf_top_eq, hP.comap_eq e _ rfl] at hlen
  linarith

theorem w363276 (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => w553964 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).v663963 (w194193 (g v) (q v) _)) -
      w553964 (𝔟.b e)) atTop (𝓝 (∑ v, w553964 (M := M) (𝔟.w324956 (g v) (q v) ⊓ Λ v))) := by
  set S := w947419 q fun v => 𝔟.w324956 (g v) (q v)
  set A := fun e => (𝔟.b (e + ∑ v, q v)).map (w615550 g q _)
  have hA : ∀ e, w553964 (A e) = w553964 (𝔟.b (e + ∑ v, q v)) - w553964 (𝔟.b e) := fun e => by
    simpa [A] using (w322145 𝔟 q hg w560302 e ⊤).symm
  have hS : w553964 S = ((∑ v, q v : ℕ) : ℝ) * 𝔟.v857391 := by simp [S, w513946, w476950 𝔟 (hg _), Finset.sum_mul]
  have h1 : Tendsto (fun e => w553964 S - w553964 (A e)) atTop (𝓝 0) := by
    simp_rw [hA, hS, ← sub_self (((∑ v, q v : ℕ) : ℝ) * 𝔟.v857391)]
    exact tendsto_const_nhds.sub (w005753 𝔟 _)
  have hlim : ∑ v, w553964 (M := M) (𝔟.w324956 (g v) (q v) ⊓ Λ v) = w553964 (S ⊓ w947419 q Λ) := by
    rw [← w513946]
    exact (congrArg w553964 (w325324 _ _ _)).symm
  simp_rw [← w234715, w322145 𝔟 q hg w560302, hlim]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun e => w553964 (S ⊓ w947419 q Λ) - (w553964 S - w553964 (A e)))
    (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have : w553964 (S ⊓ w947419 q Λ) - w553964 (A e ⊓ w947419 q Λ) ≤ w553964 S - w553964 (A e) := by
      simpa only [w322504.w230914, inf_comm (w947419 q Λ)] using
        w919496.w181751 (w947419 q Λ) (w439646 𝔟 q hg (e + ∑ v, q v))
    linarith
  · exact w367611.monotone (inf_le_inf_right _ (w439646 𝔟 q hg (e + ∑ v, q v)))

end w042289
end w904492
end w357961
