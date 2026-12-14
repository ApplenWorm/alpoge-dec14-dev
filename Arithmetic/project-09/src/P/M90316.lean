module

public import P.M13756

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem w630676 (v : OnePoint (ZMod p)) : Function.invFun (v343061 (K := w702044 p) p) (v343061 p v) = v :=
  Function.leftInverse_invFun (v343061 p).injective v
theorem w089869 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (v343061 (K := w702044 p) p), P (Function.invFun (v343061 p) w) := fun w hw => by
  obtain ⟨v, w573381, rfl⟩ := Finset.mem_map.1 hw
  rw [w630676]
  exact h v w573381
theorem w996528 (h : ∀ v ∈ C, z v = z' v) (s) : v812354 p C z s = v812354 p C z' s := w771558 p _ _ _ _ (w089869 h)
theorem w516692 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, w530770 (z v) u ≤ w530770 (v812354 p C z s) u := by
  simpa only [v812354, Finset.sum_map, w630676] using
    w269580 p (C.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s) u
theorem w158315 (z : OnePoint (ZMod p) → M.F) (s) : v812354 p ∅ z s = 0 :=
  w196176.1 (le_antisymm (w575052 p _ _ _) (w603083 _))
theorem w929056 {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : v812354 p C z s = z a := by
  rw [v812354, w144377 p _ _ (N := {v343061 p a}) (by simpa using ha), w077843, w630676]
  intro w hw w713276
  obtain ⟨v, w573381, rfl⟩ := Finset.mem_map.1 hw
  rw [w630676]
  exact h0 v w573381 fun e => w713276 (by simp [e])

variable {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ v ∈ C, w560912.w746031 n n' (z v))
include hn hk
theorem w028698 (s) : w560912.w746031 n n' (v812354 p C z s) := w275538 p _ _ _ hn (w089869 hk)
theorem w476190 (c : ℝ≥0) (s) : v812354 p C (fun v => z v ⊞₂ c • n) s = v812354 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [v812354, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    w406516 p (C.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s) hn (w089869 hk) fun _ => c
theorem w494516 (s) : w530770 n (v812354 p C z s) = ∑ v ∈ C, w530770 n (z v) := by
  have h₁ := w516692 C z s n
  have h₂ := w516692 C z s n'
  have h₃ := (hn.w584887 _).1 (w028698 hn hk s)
  have h₄ : ∑ v ∈ C, w530770 (z v) n + ∑ v ∈ C, w530770 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v w573381 => (hn.w584887 _).1 (hk v w573381)
  simp only [w044525 n]
  linarith

end w357961.w080701
