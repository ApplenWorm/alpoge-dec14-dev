module

public import P.M30832

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w049257
open w903466 w357961.w080701
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ κ₁ : ℝ}
  {l : ℝ≥0} {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → w131897 → ZMod (p ^ n)}

def w174216 (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q =>
  if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem w119480 (α : τ) : w174216 n α 0 = 0 := by
  funext q
  simp [w174216]

omit [Fintype τ] in
theorem w978772 (α : τ) (i : Fin n) : w174216 n α (i + 1) = Pi.single (α, i) 1 := by
  funext q
  simp [w174216, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : w075803.w216828 ζ κ κ₁ l) (hE : w369767 fun ω α => E α ω)
include h hE

theorem w483902 : ζ E 0 = 0 := by
  simpa using h.smul E 0 0 hE

theorem w338109 {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = w381257 s fun k => ζ E (a k) := by
  rw [w381257, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simpa using w483902 h hE
  | cons k l ih => simp [h.add E _ _ hE, ih]

theorem w604890 (α : τ) (i : Fin n) :
    ζ E (w174216 n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  rw [w978772, h.sub E (⟨fun _ => α, fun _ _ _ => rfl⟩ : Unit ↪ τ) _ hE fun q hq => ?_]
  · congr 1
    funext q
    simp [Pi.single_apply, Prod.ext_iff]
    exact if_congr (and_iff_right rfl) rfl rfl
  · rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hq ⟨(), rfl⟩

theorem w011158 (a b c : τ × Fin n → ℝ≥0) :
    w530770 (ζ E a) (ζ E (b + c)) = w530770 (ζ E a) (ζ E b) + w530770 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem w460754 (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    w530770 (ζ E (w174216 n α i)) (ζ E (w174216 n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  obtain _ | i := i
  · simp [w119480, w483902 h hE]
  obtain _ | k := k
  · simp [w119480, w483902 h hE]
  rw [show w174216 n α (i + 1) = _ from w978772 α ⟨i, hi⟩,
    show w174216 n γ (k + 1) = _ from w978772 γ ⟨k, hk⟩, h.gram E _ _ hE,
    Fintype.sum_eq_single (α, ⟨i, hi⟩) fun x hx => by simp [hx],
    Fintype.sum_eq_single (γ, ⟨k, hk⟩) fun y hy => by simp [hy]]
  simp [w075803.v376252, min_add_add_right]

end w357961.w560388.w779380.w049257
