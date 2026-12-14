import P.M21610

set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix

def w293704 {g M : ℕ} (T : Finset (w529675 g M)) : Prop :=
  (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ∧
    Set.BijOn (fun (c : w529675 g M) i => 4 * (c i : ℕ) / M % 2) (T : Set (w529675 g M)) {e | ∀ i, e i < 2}

open Classical in
def w102747 (g M : ℕ) : Finset (Finset (w529675 g M)) := Finset.univ.filter w293704

theorem w052368 {g M : ℕ} {T : Finset (w529675 g M)} : T ∈ w102747 g M ↔ w293704 T := by simp [w102747]

def w393432 : Prop := ∀ g (c : ℝ), 0 < c → w143928 fun M => 4 ∣ M ∧ Base g M c (w102747 g M)

def w127222 : Prop := ∀ g, w143928 fun M => w816164 g M (w102747 g M)

def w164401 : Prop := ∀ g, w143928 fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ w499241 g, ∃ τ' ∈ w499241 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : w613553 g → ℤ, σ (w456816 τ fun i => (y i : ℚ) / L) =
      κ * w456816 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : v460876 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem w997839 (h : w393432) : w006228 := fun g c hc =>
  let ⟨M₀, h0, hM⟩ := h g c hc
  ⟨M₀, h0, fun M m d => ⟨(hM M m d).1, _, (hM M m d).2⟩⟩

theorem w822978 (hB : w393432) (hR : w883958) (hA : v191352) : w127222 := by
  intro g
  obtain ⟨c, hc, w418967⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, w815496⟩ := hA g c hc
  obtain ⟨M₀, h0, hM⟩ := hB g c' h1
  exact ⟨M₀, h0, fun M m d => ⟨m, (hM M m d).1, c, c', η, h1, h2, h3, w418967, w815496, (hM M m d).2⟩⟩

end w810138
