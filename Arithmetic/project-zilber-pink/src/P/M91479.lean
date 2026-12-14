import Mathlib
import P.M76433
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w143684 {G : ℕ} (v : w541248 G) : (sym v).IsSymm := IsSymm.ext fun i j => by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
  · rfl
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
theorem w809892 {G : ℕ} {τ : w300491 G} (h : τ.IsSymm) : sym (w074208 τ) = τ := by
  ext i j
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e, w074208]
  · simp only [sym, of_apply, dif_neg e, w074208, h.apply]
theorem w016746 {G : ℕ} (v : w541248 G) : w074208 (sym v) = v := funext fun p => by simp only [w074208, sym, of_apply, dif_pos p.2]
theorem w578274 {G : ℕ} (v z : w541248 G) (t : ℂ) : sym (v + t • z) = sym v + t • sym z := by
  ext i j
  by_cases e : i ≤ j <;> simp [sym, e]

end w228282.w468798.w799655
