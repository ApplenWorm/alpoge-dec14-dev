module

public import P.M13756

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

theorem w089869 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (v343061 (K := w702044 p) p), P (Function.invFun (v343061 p) w) := by
  simpa [w737623] using h

theorem w996528 (h : ∀ v ∈ C, z v = z' v) (s) : v812354 p C z s = v812354 p C z' s :=
  w771558 p _ _ _ _ (w089869 h)

theorem w516692 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, w530770 (z v) u ≤ w530770 (v812354 p C z s) u := by
  simpa [v812354, w737623] using w269580 p (C.map (v343061 (K := w702044 p) p))
    (fun w => z (Function.invFun (v343061 p) w)) (v343061 p s) u

theorem w158315 (z : OnePoint (ZMod p) → M.F) (s) : v812354 p ∅ z s = 0 :=
  (w771558 p _ _ (fun _ => 0) _ (by simp)).trans (w686456 p _ _)

theorem w929056 {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) :
    v812354 p C z s = z a := by
  rw [v812354, w144377 p _ _ (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ ha)),
    w077843, w737623]
  simpa [w737623] using h0

private theorem w568839 {n n' : M.F} (hn : w560912.w880964 n n') {N : Finset (OnePoint (w702044 p))}
    {y : OnePoint (w702044 p) → M.F} (hy : ∀ v ∈ N, w560912.w746031 n n' (y v)) (t : OnePoint (w702044 p)) :
    w560912.w746031 n n' (w926984 p N y t) ∧ w530770 (w926984 p N y t) n = ∑ v ∈ N, w530770 (y v) n := by
  have e : ∑ v ∈ N, (w530770 (y v) n + w530770 (y v) n') = 0 :=
    Finset.sum_eq_zero fun v w573381 => (hn.w584887 _).1 (hy v w573381)
  rw [Finset.sum_add_distrib] at e
  have := w677269 hn (w926984 p N y t)
  have := w269580 p N y t n
  have := w269580 p N y t n'
  exact ⟨(hn.w584887 _).2 (by linarith), by linarith⟩

variable {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ v ∈ C, w560912.w746031 n n' (z v))
include hn hk

theorem w028698 (s) : w560912.w746031 n n' (v812354 p C z s) :=
  (w568839 hn (w089869 hk) _).1

theorem w476190 (c : ℝ≥0) (s) :
    v812354 p C (fun v => z v ⊞₂ c • n) s = v812354 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  have hy := w089869 hk
  set N := C.map (v343061 (K := w702044 p) p)
  set y : OnePoint (w702044 p) → M.F := fun w => z (Function.invFun (v343061 p) w)
  set η := w904492.w628217.w220534 (w904492.w143928.v254319 (w702044 p) p) (((C.card : ℝ≥0) * c) • n)
  have hip (t) :
      w530770 ((v090231 p N y).v892529 t) (η.v892529 t) = ((C.card : ℝ≥0) * c : ℝ≥0) * ∑ v ∈ N, w530770 (y v) n := by
    rw [w865830, w904492.w628217.w714518, w659468, (w568839 hn hy t).2]
  have hlim := w904492.w628217.w784594 (v090231 p N y) η
  simp only [hip] at hlim
  show w926984 p N (fun w => y w ⊞₂ c • n) (v343061 p s) = w926984 p N y (v343061 p s) ⊞₂ _
  rw [← w865830, w230053 p N y hn hy (fun _ => c), Finset.sum_const, Finset.card_map, nsmul_eq_mul,
    w904492.w628217.w649441 _ _ _ ((hip _).trans (tendsto_const_nhds_iff.1 hlim)).le, w865830, w904492.w628217.w714518]

theorem w494516 (s) : w530770 n (v812354 p C z s) = ∑ v ∈ C, w530770 n (z v) := by
  simpa [v812354, w737623, w044525 n] using
    (w568839 hn (w089869 hk) (v343061 p s)).2

end w357961.w080701
