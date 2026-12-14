module

public import P.M00513
public import P.M48366
public import P.M67785
public import P.M67368
public import P.M90552
public import P.M19433
public import P.M94052

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem w338911 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (ξ : w889322 w (∀ α, ZMod (Q α))) (Y : w889322 w (∀ α, ZMod (q α))) {δ S Λ e : ℝ}
    (h : Le w961946 ξ Y δ) (hξ : v974137 ξ S Λ e) (hS : Real.log (∏ α, (Q α : ℝ)) ≤ S)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (w463900 : Real.log (∏ α, (Q' α : ℝ)) + Real.log (∏ α, (Q α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le w961946 (v493246 Q' v ρ₀ ξ) (v493246 q' v ρ₀ Y)
      (δ + e + Λ * w001460 (sc.T ^ (-3 : ℝ)) S + w648824.v670591 sc 5) := by
  classical
  have hbij : ∀ {a b : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a α)] (d : ∀ α, ZMod (b α)),
      Function.Bijective fun x : (∀ α, ZMod (a α)) => w961946 x d := by
    intro a b _ d
    refine ⟨fun x y hxy => ?_, fun z => ⟨fun α => z α - ((d α).val : ZMod (a α)), ?_⟩⟩
    · funext α
      have h1 := congrFun hxy α
      simpa [w961946] using h1
    · funext α
      simp [w961946]
  have w640850 : ∀ d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)),
      Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => (w961946 p.1 d.1, w961946 p.2 d.2) :=
    fun d => (hbij d.1).prodMap (hbij d.2)
  have w857782 : (1 : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h1.trans w890153.1
  have hτ1 : sc.T ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have hA := w867670.w030432 h hξ (τ := sc.T ^ (-3 : ℝ)) (by positivity) hτ1
    (fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => w177996 p.2 (w927692 v (lift p.1)))
    (w867670.w738775 v)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w177996 p.2 (w927692 v (lift p.1)))
    (w867670.w738775 v) w640850
    (fun P R hPR => w867670.w510958 v P R hPR)
    (fun P R hPR => w867670.w815763 w890153 v w573381 hQ' hq hnm P R hPR)
  have hB := w867670.w806166 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') v ρ₀
  have hAB := v637389 hA hB
  have hE : Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)))
        (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (w961946 p.1 d.1, w961946 p.2 d.2))
      (w822288 (q' := Q') v ρ₀ ξ) (w822288 (q' := q') v ρ₀ Y)
      (δ + e + Λ * w001460 (sc.T ^ (-3 : ℝ)) S + 0) := by
    refine ⟨hAB.1, fun A X w611673 => ?_⟩
    have h2 := hAB.2 A X w611673
    simpa only [add, w889322.w883630, v663963, w889322.v663963, v665726, w822288, w667609, w903466.w305512] using h2
  have hP := w452072 (hbij (a := Q') (b := q')) (fun _ _ => rfl) hE
  have w032394 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; positivity
  exact w879698 hP (by linarith)

end w920300.v173046
