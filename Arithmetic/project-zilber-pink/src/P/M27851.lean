module
public import P.M84723

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

variable {A : v746865} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev w785716 (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := v708981 ρ (v687841 A.tow058570 l q l₁ l₂ v)

theorem w104804 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (w785716 A l q l₁ l₂ ρ v) (v687841 A.tow058570 l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  w038937 A.tow058570 hq h hρ v

theorem w113558 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (w634286 A (w785716 A l q l₁ l₂ ρ)) (w392362 A.tow058570 l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨w824006, w733006⟩ := w759707 A.tow058570 l (q := q) (by omega) h
  obtain ⟨S, hS⟩ : ∃ S, 9 / 2 * (l ^ 2 * Real.log q : ℝ) = S := ⟨_, rfl⟩
  rw [hS] at w824006 ⊢
  have S0 : 0 ≤ S := w824006 ▸ sq_nonneg _
  have hF : w357961.w903466.w225675 (w392362 A.tow058570 l q l₁ l₂) = √S := by
    rw [← w824006, Real.sqrt_sq (w357961.w903466.w603083 _)]
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hx := (w924189 hA l hq ho h hρ).trans (show _ ≤ √S + 3 * δ by rw [hS]; linarith)
  have hx2 := pow_le_pow_left₀ (w357961.w903466.w603083 _) hx 2
  have w038678 : ∀ v, S / 3 - √S * δ ≤ w357961.w903466.w530770 (w785716 A l q l₁ l₂ ρ v) (w392362 A.tow058570 l q l₁ l₂) :=
      fun v => by
    have e := w357961.w903466.w366186 (w392362 A.tow058570 l q l₁ l₂) (v687841 A.tow058570 l q l₁ l₂ v)
      (w785716 A l q l₁ l₂ ρ v)
    rw [dist_comm, hF, w357961.w903466.w044525 (w392362 _ _ _ _ _), w357961.w903466.w044525 (w392362 _ _ _ _ _), (w733006 v).2] at e
    have d := mul_le_mul_of_nonneg_left ((w104804 (A := A) (by omega) h hρ v).trans hδ) (Real.sqrt_nonneg S)
    have := (abs_le.1 e).2
    linarith
  have sum := (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => w038678 v).trans
    (w484754 (fun v => w154408 ρ _) (w392362 A.tow058570 l q l₁ l₂))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [w357961.w903466.w530770, w824006] at sum
  have sq := Real.sq_sqrt S0
  nlinarith

theorem w670428 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : w634286 A (fun v => y v ⊞₂ f v) = w634286 A y ⊞₂ w634286 A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.w420401 P (y v ⊞₂ f v)) (A.w420401 P (y v) ⊞₂ A.w420401 P (f v)) ≤ 1)
    (h₂ : dist (A.w420401 P (w634286 A fun v => y v ⊞₂ f v)) (w958327 A P fun v => A.w420401 P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.w420401 P (w634286 A y ⊞₂ w634286 A f)) (A.w420401 P (w634286 A y) ⊞₂ A.w420401 P (w634286 A f)) ≤ 1)
    (h₄ : dist (A.w420401 P (w634286 A y)) (w958327 A P fun v => A.w420401 P (y v)) ≤ 1) :
    dist (w958327 A P fun v => w v ⊞₂ A.w420401 P (f' v)) (w958327 A P w ⊞₂ A.w420401 P u) ≤
      2 * ∑ v, dist (A.w420401 P (y v)) (w v) + (6 + 3 * δ + dist (w634286 A f) u) := by
  have red : ∀ a b, dist (A.w420401 P a) (A.w420401 P b) ≤ dist a b := fun a b => by
    simpa using (A.w586893 P).dist_le_mul a b
  have w994276 := fun z z' => (w603710 (A.res P).mass P w692289 z z' (0 : AlgebraicClosure (ZMod P))).1
  have w305471 : ∀ v, dist (w v ⊞₂ A.w420401 P (f' v)) (A.w420401 P (y v ⊞₂ f v)) ≤
      dist (A.w420401 P (y v)) (w v) + δ + 1 := fun v => by
    have b := w357961.w903466.w933315 (w v) (A.w420401 P (f' v)) (A.w420401 P (y v)) (A.w420401 P (f v))
    have := (red (f' v) (f v)).trans (dist_comm (f' v) (f v) ▸ hδ v)
    have := dist_triangle (w v ⊞₂ A.w420401 P (f' v)) (A.w420401 P (y v) ⊞₂ A.w420401 P (f v)) (A.w420401 P (y v ⊞₂ f v))
    rw [dist_comm (w v)] at b
    linarith [h₁ v, dist_comm (A.w420401 P (y v ⊞₂ f v)) (A.w420401 P (y v) ⊞₂ A.w420401 P (f v))]
  have s₁ : dist (w958327 A P fun v => w v ⊞₂ A.w420401 P (f' v)) (w958327 A P fun v => A.w420401 P (y v ⊞₂ f v)) ≤
      ∑ v, dist (w v ⊞₂ A.w420401 P (f' v)) (A.w420401 P (y v ⊞₂ f v)) := w994276 _ _
  have s₂ : dist (w958327 A P fun v => A.w420401 P (y v)) (w958327 A P w) ≤ ∑ v, dist (A.w420401 P (y v)) (w v) := w994276 _ _
  have b₂ := w357961.w903466.w933315 (A.w420401 P (w634286 A y)) (A.w420401 P (w634286 A f)) (w958327 A P w) (A.w420401 P u)
  have t₁ := dist_triangle (A.w420401 P (w634286 A y)) (w958327 A P fun v => A.w420401 P (y v)) (w958327 A P w)
  have t₂ := dist_triangle (A.w420401 P (w634286 A y ⊞₂ w634286 A f)) (A.w420401 P (w634286 A y) ⊞₂ A.w420401 P (w634286 A f))
    (w958327 A P w ⊞₂ A.w420401 P u)
  have t₃ := dist_triangle (w958327 A P fun v => A.w420401 P (y v ⊞₂ f v)) (A.w420401 P (w634286 A fun v => y v ⊞₂ f v))
    (w958327 A P w ⊞₂ A.w420401 P u)
  have t₄ := dist_triangle (w958327 A P fun v => w v ⊞₂ A.w420401 P (f' v)) (w958327 A P fun v => A.w420401 P (y v ⊞₂ f v))
    (w958327 A P w ⊞₂ A.w420401 P u)
  rw [add] at t₃ h₂
  rw [dist_comm] at h₂
  simp only [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [w305471 0, w305471 1, w305471 2, red (w634286 A f) u]

end w357961.w075803
