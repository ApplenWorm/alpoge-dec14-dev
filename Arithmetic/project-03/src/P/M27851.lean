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
  w038937 _ hq h hρ v

theorem w113558 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (w634286 A (w785716 A l q l₁ l₂ ρ)) (w392362 A.tow058570 l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, w573381⟩ := w759707 A.tow058570 l (by omega : 2 ≤ q) h
  set u := w392362 A.tow058570 l q l₁ l₂
  have up : w903466.w225675 (w634286 A (w785716 A l q l₁ l₂ ρ)) ≤ w903466.w225675 u + 3 * δ := by
    have := w924189 hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (w603083 u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - w903466.w225675 u * δ ≤ w903466.w530770 (w785716 A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := w000746 u (v687841 A.tow058570 l q l₁ l₂ v) (w785716 A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((w104804 (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (w603083 u)
    rw [w903466.w044525 u, w903466.w044525 u, (w573381 v).2, dist_comm] at h₁
    linarith
  have low := w484754 (f := w785716 A l q l₁ l₂ ρ) (fun v => w154408 ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (w603083 u), v758105]
  have := pow_le_pow_left₀ (w603083 _) up 2
  nlinarith [one 0, one 1, one 2]

theorem w670428 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : w634286 A (fun v => y v ⊞₂ f v) = w634286 A y ⊞₂ w634286 A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.w420401 P (y v ⊞₂ f v)) (A.w420401 P (y v) ⊞₂ A.w420401 P (f v)) ≤ 1)
    (h₂ : dist (A.w420401 P (w634286 A fun v => y v ⊞₂ f v)) (w958327 A P fun v => A.w420401 P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.w420401 P (w634286 A y ⊞₂ w634286 A f)) (A.w420401 P (w634286 A y) ⊞₂ A.w420401 P (w634286 A f)) ≤ 1)
    (h₄ : dist (A.w420401 P (w634286 A y)) (w958327 A P fun v => A.w420401 P (y v)) ≤ 1) :
    dist (w958327 A P fun v => w v ⊞₂ A.w420401 P (f' v)) (w958327 A P w ⊞₂ A.w420401 P u) ≤
      2 * ∑ v, dist (A.w420401 P (y v)) (w v) + (6 + 3 * δ + dist (w634286 A f) u) := by
  have red : ∀ x x', dist (A.w420401 P x) (A.w420401 P x') ≤ dist x x' := fun x x' => by
    simpa using (v746865.w586893 P).dist_le_mul x x'
  have w994276 : ∀ z z', dist (w958327 A P z) (w958327 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (w603710 (A.res P).mass P w692289 z z' _).1
  have w501155 : ∀ v, dist (A.w420401 P (y v ⊞₂ f v)) (w v ⊞₂ A.w420401 P (f' v)) ≤
      dist (A.w420401 P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.w420401 P (y v ⊞₂ f v)) (A.w420401 P (y v) ⊞₂ A.w420401 P (f v)) (w v ⊞₂ A.w420401 P (f' v))
    linarith [w933315 (A.w420401 P (y v)) (A.w420401 P (f v)) (w v) (A.w420401 P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := w994276 (fun v => A.w420401 P (y v ⊞₂ f v)) fun v => w v ⊞₂ A.w420401 P (f' v)
  have s₂ := w994276 (fun v => A.w420401 P (y v)) w
  have s₃ := w933315 (A.w420401 P (w634286 A y)) (A.w420401 P (w634286 A f)) (w958327 A P w) (A.w420401 P u)
  have s₄ := dist_triangle (A.w420401 P (w634286 A y)) (w958327 A P fun v => A.w420401 P (y v)) (w958327 A P w)
  have s₅ := dist_triangle4 (w958327 A P fun v => w v ⊞₂ A.w420401 P (f' v)) (A.w420401 P (w634286 A y ⊞₂ w634286 A f))
    (A.w420401 P (w634286 A y) ⊞₂ A.w420401 P (w634286 A f)) (w958327 A P w ⊞₂ A.w420401 P u)
  have s₆ := dist_triangle_left (w958327 A P fun v => w v ⊞₂ A.w420401 P (f' v)) (A.w420401 P (w634286 A y ⊞₂ w634286 A f))
    (w958327 A P fun v => A.w420401 P (y v ⊞₂ f v))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [w501155 0, w501155 1, w501155 2, red (w634286 A f) u]

end w357961.w075803
