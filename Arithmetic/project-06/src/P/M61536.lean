module

public import P.M75602
import P.M40509
import P.M57553
import P.M85290

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open w633356
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section w924222
variable (F : v412880 P)

theorem w912204 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (w819932 F y).w167355 (w595371 S T) (fun v a => ws v a.1 + wt v a.2) =
      (w819932 F y).w167355 S ws + (w819932 F y).w167355 T wt :=
  le_antisymm ((w819932 F y).w162459 hS hT ws wt) (w148278 F y hS hT ws wt)

theorem w394896 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : w119258 A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (w819932 F y).w167355 S ws ≤ (w819932 F y).w167355 T wt := w633356.w394896 F y A e h h0 hw

theorem w729870 {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((w819932 F y).w167355 (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (w819932 F y).w167355 (w322411 S m₀ T) wt := w633356.w729870 F y hT hg wt

theorem w059605 {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (w819932 F y).w167355 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (w819932 F (y ∘ h)).w167355 T wt :=
  le_antisymm (w658324 F h h0 y wt) (w588276 F h h0 y wt)

theorem w747703 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (w819932 F (Function.update y v q)).w167355 T wt ≤
      (w819932 F y).w167355 T wt + Real.log A.card * F.d (y v) q := by
  refine w315049.w784391 _ h0 wt fun n τ hτ => ?_
  have h1 := (w819932 F y).w259158 (fun _ a => a) wt T n τ hτ
  have h2 := F.move (v804236 (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((w509279 hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [w250731] at h1 ⊢
  linarith

theorem w994930 {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (w819932 F y).w167355 (w692556 S q c T) (fun v a => wt v a.1) ≤ (w819932 F y).w167355 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  w633356.w994930 F h0 y wt hS hc q

end w924222

section flat
variable (F : Flat)

theorem w332007 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → v297605) × (∀ v, X v → ℝ) => (w819932 F.tov412880 p.1).w167355 T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => w315049.w784391 _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((w819932 F.tov412880 p.1).w259158 (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((w819932 F.tov412880 q.1).w259158 (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.v851777 (v804236 (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : w287727 (a • p + b • q).2 τ = a * w287727 p.2 τ + b * w287727 q.2 τ := by
    simp [w287727, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [w250731, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem w841931 {T : (∀ v, X v) → ℚ} (y : V → v297605) (wt : ∀ v, X v → ℝ) (c : v297605) :
    (w819932 F.tov412880 fun v => y v + c).w167355 T wt = (w819932 F.tov412880 y).w167355 T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (w156992 R fun v => y v + c) = F.val (w156992 R y) :=
    F.v414582 (w156992 R y) c
  simp only [w315049.w167355, w250731, h]

theorem w869051 (hF : F.w735106) {T : (∀ v, X v) → ℚ} (y : V → v297605) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (w819932 F.tov412880 fun v => t • y v).w167355 T (fun v a => t * wt v a) = t * (w819932 F.tov412880 y).w167355 T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (w156992 R fun v => t • y v) + w287727 (fun v a => t * wt v a) τ) / n =
        t * ((F.val (w156992 R y) + w287727 wt τ) / n) := by
    have h1 : F.val (w156992 R fun v => t • y v) = t * F.val (w156992 R y) := hF (w156992 R y) t ht
    have h2 : w287727 (fun v a => t * wt v a) τ = t * w287727 wt τ := by simp only [w287727, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [w315049.w167355, w250731, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end w357961.v174784
