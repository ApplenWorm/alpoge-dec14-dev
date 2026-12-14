import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F

noncomputable section

open Filter Topology

abbrev w947202 : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev X (N ℓ : ℕ) : Type := (Fin N → ℂ) × (Fin ℓ → ℂ)

abbrev w211555 (α : Type) : Type := ℕ → Finset α

abbrev v623521 (N ℓ : ℕ) : Type := w211555 (X N ℓ)

def w221971 (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

def w435135 (T : ℕ → ℝ) (m : ℕ) : ℝ := Real.log (T m) ^ 2

def w662836 {α : Type} (S : w211555 α) (P : ℕ → α → Prop) : Prop :=
  ∀ᶠ m in w947202, ∀ x ∈ S m, P m x

def w524132 {α : Type} (T : ℕ → ℝ) (S : w211555 α) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in w947202, T m ^ η ≤ ((S m).card : ℝ)

def w538744 {α : Type} (S' S : w211555 α) : Prop := ∀ m, S' m ⊆ S m

def Base {N ℓ : ℕ} (T : ℕ → ℝ) (S : v623521 N ℓ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ w662836 S (fun m x => ‖x.1‖ ≤ T m ^ (-η))

structure w478944 (ℓ : ℕ) where
  r : ℕ
  p : ℕ
  lam : ℕ → Fin r → ℂ
  c : ℕ → Fin p → ℂ
  κ : Fin p → Fin ℓ → ℚ
  w427085 : ∀ m j, c m j ≠ 0
  w378891 : Tendsto lam w947202 (𝓝 0)

def w478944.v885041 {ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) : Fin π.p → ℂ :=
  fun j => π.c m j * w221971 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i)

abbrev w478944.W {ℓ : ℕ} (π : w478944 ℓ) (N : ℕ) : Type :=
  (Fin π.r → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)

def w478944.arg {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (x : X N ℓ) : π.W N :=
  (π.lam m, π.v885041 m x.2, x.1)

def w668408 {N ℓ : ℕ} (T : ℕ → ℝ) (π : w478944 ℓ) (S : v623521 N ℓ) : Prop :=
  ∀ C : ℝ, w662836 S (fun m x => ‖π.v885041 m x.2‖ ≤ T m ^ (-C))

def v162585 {ℓ : ℕ} (π' π : w478944 ℓ) : Prop :=
  ∃ R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ),
    AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧
      ∀ᶠ m in w947202, ∀ E : Fin ℓ → ℂ, (π.lam m, π.v885041 m E) = R (π'.lam m, π'.v885041 m E)

def w022429 {N ℓ : ℕ} (π : w478944 ℓ) (S : v623521 N ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  AnalyticAt ℂ Φ 0 ∧ ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧
    w662836 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ m * Φ (π.arg m y))

def w670009 {N ℓ : ℕ} (T : ℕ → ℝ) (S : v623521 N ℓ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  ∃ (π : w478944 ℓ) (Φ : π.W N → ℂ), w668408 T π S ∧ w022429 π S Φ f

def w580284 {N : ℕ} (j : ℕ) (t : Fin N → ℂ) : Fin N → ℂ := fun i => if (i : ℕ) < j then 0 else t i

def w626790 (N : ℕ) (j : ℕ) : Fin N → ℂ := fun i => if (i : ℕ) = j then 1 else 0

def w153461 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  Φ =ᶠ[𝓝 0] fun w => Φ (w.1, w.2.1, A.symm (w580284 j (A w.2.2)))

def w184553 {N ℓ : ℕ} (T : ℕ → ℝ) (S : v623521 N ℓ) (s : ℕ) (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) : Prop :=
  s ≤ N ∧ w668408 T π S ∧ ∀ j : Fin s,
    AnalyticAt ℂ (P j) 0 ∧ w153461 A j (P j) ∧
      ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (w626790 N j))) =ᶠ[𝓝 0] fun _ => 0) ∧
      w662836 S (fun m x => P j (π.arg m x) = 0 ∧
        fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (w626790 N j)) ≠ 0)

def v298554 {N ℓ : ℕ} (T : ℕ → ℝ) (S : v623521 N ℓ) (s : ℕ) : Prop :=
  ∃ (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ), w184553 T S s π A P

def w381933 {N ℓ s : ℕ} (π : w478944 ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) : Set (X N ℓ) :=
  {y | ∀ j, P j (π.arg m y) = 0}

def w164883 {N ℓ : ℕ} (T : ℕ → ℝ) (S : v623521 N ℓ) : Prop :=
  ∃ κ : Fin ℓ → ℚ, κ ≠ 0 ∧ ∀ᶠ m in w947202, ∃ c : ℝ, ∀ x ∈ S m,
    |(∑ i, ((κ i : ℚ) : ℂ) * x.2 i).im - c| ≤ w435135 T m

theorem w192889 {α : Type} (S : w211555 α) : w538744 S S := fun _ => subset_rfl

theorem w251443 {α : Type} {S : w211555 α} {P Q : ℕ → α → Prop} (h : w662836 S P)
    (hPQ : ∀ m x, P m x → Q m x) : w662836 S Q :=
  h.mono fun m hm x hx => hPQ m x (hm x hx)

theorem w758804 {α : Type} {S S' : w211555 α} {P : ℕ → α → Prop} (h : w662836 S P) (hs : w538744 S' S) :
    w662836 S' P :=
  h.mono fun m hm x hx => hm x (hs m hx)

theorem w276671 {α : Type} (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) :
    ¬ w524132 T (fun _ => (∅ : Finset α)) := by
  rintro ⟨η, -, h⟩
  have h2 : ∀ᶠ m in w947202, 1 ≤ T m := hT.eventually_ge_atTop 1
  obtain ⟨m, hm, h1⟩ := (h.and h2).exists
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  simp at hm
  linarith

end

end w211692.F
