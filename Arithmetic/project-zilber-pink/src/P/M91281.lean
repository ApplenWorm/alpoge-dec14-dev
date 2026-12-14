module

public import P.M46990

@[expose] public section

open scoped NNReal BigOperators

namespace w357961.w075803.w024046
open w903466

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem w922320 {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem w156719 (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    v376252 σ n κ x y = v376252 σ n 1 x y * κ := by
  unfold v376252
  by_cases hxy : x = y <;> simp [hxy]

theorem w866054 {Γ : Type} [Fintype Γ] {E : Unit → w131897 → Γ} (h : w369767 fun ω α => E α ω) : w369767 (E ()) := by
  have h' := w080701.w834876.1 h
  exact h'.1 ()

theorem w118855 {L : Type*} [w694147 L] (x y : w560912 L) (A : ℝ≥0) :
    dist x (x.v311397 A) ≤ 2 * dist x y + dist y (y.v311397 A) := by
  have hlip : dist (x.v311397 A) (y.v311397 A) ≤ dist x y := by
    simpa using (w560912.w743507 A).dist_le_mul x y
  have t1 := dist_triangle x y (x.v311397 A)
  have t2 := dist_triangle y (y.v311397 A) (x.v311397 A)
  rw [dist_comm (y.v311397 A) (x.v311397 A)] at t2
  linarith

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : w216828 ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
  (hE : w369767 fun ω α => E α ω)
include h hE

theorem w483902 : ζ E 0 = 0 := by
  have hs := h.smul E 0 0 hE
  rw [zero_smul] at hs
  rw [hs, w903466.zero_smul']

theorem w453227 (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have hoff : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 := by
    intro r hr
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hr ⟨(), rfl⟩
  rw [h.sub E (only q.1) _ hE hoff]
  congr 1
  ext ⟨u, j⟩
  simp [Pi.single_apply, Prod.ext_iff]

theorem w953871 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : w903466.w225675 (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).v311397 (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have htail := h.tail E a (A * t) hE
  have h4 : w903466.w225675 (ζ E a) ^ 4 ≤ (c * t) ^ 4 := pow_le_pow_left₀ (w903466.w603083 _) hc 4
  have hsq : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).v311397 (A * t)) ≤ 2 * (c * t) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ((c * t) ^ 2)]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast at hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ hA']
  nlinarith

end w357961.w075803.w024046
