module

public import P.M16091
public import P.M23479
public import P.M47867
public import P.M92708

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {q₁ q₁' : σ → ℕ} [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def w727154 (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
    (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (w961946 a.1 d.1, w961946 a.2 d.2)

theorem w712409 (θ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) (η : w889322 w (∀ α, ZMod (q₁ α))) {δ : ℝ}
    (h : Le w961946 y η δ) (hT : w841544 sc) :
    Le w961946 (w145985 θ y) (w145985 θ η) (δ + v670591 sc 3) := by
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have w032394 : 0 ≤ v670591 sc 3 := by
    unfold v670591
    exact Real.rpow_nonneg w404670 _
  exact w879698 (w920738 h θ) (by linarith)

theorem w015661 (hT : w841544 sc) : 0 ≤ (sc.T ^ 9)⁻¹ ∧ (sc.T ^ 9)⁻¹ ≤ 1 ∧ 0 ≤ v670591 sc 3 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one w857782
  refine ⟨inv_nonneg.mpr (pow_nonneg w404670 9), inv_le_one_of_one_le₀ (one_le_pow₀ w857782), ?_⟩
  unfold v670591
  exact Real.rpow_nonneg w404670 _

theorem w473597 (y : w889322 w (∀ α, ZMod (q α))) (η : w889322 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) (hT : w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (w434895 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (w767755 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le w961946 (v243971 1 q' y) (v243971 1 q₁' η) (δ + e + Λ * w001460 ((sc.T ^ 9)⁻¹) S + v670591 sc 3) := by
  obtain ⟨h0, h1, w032394⟩ := w015661 hT
  exact w879698 (w644814.w471901 h w245098 h0 h1
    (w088175.w400979 (q := q) hT hσ w434895 w767755)) (by linarith)

theorem w103970 (θ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) (η : w889322 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) (hT : w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (w434895 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (w767755 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le w961946 (w792382 θ q' y) (w792382 θ q₁' η) (δ + e + Λ * w001460 ((sc.T ^ 9)⁻¹) S + v670591 sc 3) := by
  obtain ⟨h0, h1, w032394⟩ := w015661 hT
  exact w879698 (w644814.w052018 θ h w245098 h0 h1
    (w088175.w566510 (q := q) hT hσ w434895 w767755)) (by linarith)

theorem w545983 (θ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) (η : w889322 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) (hT : w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (w434895 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (w767755 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le w727154 (w581646 θ q' y) (w581646 θ q₁' η) (δ + e + Λ * w001460 ((sc.T ^ 9)⁻¹) S + v670591 sc 3) := by
  obtain ⟨h0, h1, w032394⟩ := w015661 hT
  exact w879698 (w644814.w855321 θ h w245098 h0 h1
    (w088175.w566510 (q := q) hT hσ w434895 w767755)) (by linarith)

theorem w059850 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, w551197 w sc (q α) (a α)) (ζ' : ∀ α, w551197 w sc (q' α) (a α)) (hζ : ∀ α, w464626 (ζ α))
    (hζ' : ∀ α, w464626 (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.w514595 sc (Q α) (a α)) :
    w623087 (w581646 θ q' (w062687 θ id (w889322.v361912 fun α => (ζ α).tow889322)))
      (w889322.box (w889322.w780036 θ) (w889322.v361912 fun α => (ζ' α).tow889322)) (v670591 sc 3 * √(Fintype.card σ)) :=
  w064875.w059850 hθ₀ hθ hT hσ ζ ζ' hζ hζ' hq hQ w869645 _J

end w920300.w648824
