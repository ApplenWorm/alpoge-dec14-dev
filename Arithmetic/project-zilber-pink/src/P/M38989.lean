import Mathlib
import P.M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A

open Complex Metric

noncomputable section

def w536526 : Prop :=
  ∀ (μ μ' : ℕ) (κ κ' ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ),
    w214664 μ κ ρ f ζ → μ ≤ μ' → κ ≤ κ' → w214664 μ' κ' ρ f ζ

theorem w045430 : w536526 := by
  intro μ μ' κ κ' ρ f ζ h hμ hκ
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  refine ⟨h1.trans hκ, hd, l, hl.trans hμ, ha, fun t ht => ?_⟩
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.1 ht)
  calc ‖f t‖ ≤ κ * ‖w046811 l f ζ‖ * ρ ^ l := hb t ht
    _ ≤ κ' * ‖w046811 l f ζ‖ * ρ ^ l := by gcongr

theorem w312065 {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (h : w214664 μ κ ρ f ζ) : 1 ≤ κ := h.1

def w737268 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (i : Fin (δ + 1)) (q : ℂ) :
    ℂ :=
  ∑ j, w i j * g j q

def w875187 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) :
    Fin (K + 1) → Fin (δ + 1) → ℂ :=
  fun k i => w046811 (k : ℕ) (w737268 g w i) 0

def w833456 {δ K : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (u : ℂ) : ℂ :=
  ∑ k : Fin (K + 1), ∑ i : Fin (δ + 1), e k i * u ^ (i : ℕ) * w221971 ((k : ℂ) * u)

def v118388 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  w833456 (w875187 K g w) u

def w510915 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : Fin (δ + 1) → Fin N → ℂ,
      (∀ u : ℂ, ‖w221971 u‖ ≤ 1 / 4 →
        ‖w806145 g w u - v118388 K g w u‖ ≤
          C * ‖w875187 K g w‖ * ‖w221971 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) ∧
      ((∃ u ∈ v017302, w806145 g w u ≠ 0) → w875187 K g w ≠ 0)

theorem w024792 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    w806145 g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) * w737268 g w i (w221971 u) := rfl

theorem w938619 (k : ℕ) (u : ℂ) : w221971 ((k : ℂ) * u) = w221971 u ^ k := by
  unfold w221971
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem w404845 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) :
    w875187 K g (0 : Fin (δ + 1) → Fin N → ℂ) = 0 := by
  funext k i
  have h0 : w737268 g (0 : Fin (δ + 1) → Fin N → ℂ) i = 0 := by
    funext q
    simp [w737268]
  simp only [w875187, h0, w046811, Pi.zero_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simp

theorem w604371 :
    w875187 0 (fun _ : Fin 1 => fun _ : ℂ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) ≠ (0 : Fin 1 → Fin 1 → ℂ) := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [w875187, w737268, w046811] at h0

end

end w099071.A
