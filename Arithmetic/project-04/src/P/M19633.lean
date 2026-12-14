module

public import P.M13756
public import P.M72247

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w188164
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem w737623 (v : OnePoint (ZMod p)) : Function.invFun (v343061 (K := w702044 p) p) (v343061 p v) = v :=
  Function.leftInverse_invFun (v343061 p).injective v

private theorem w650701 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (v343061 (K := w702044 p) p), P (Function.invFun (v343061 p) v) := fun v w573381 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
  rw [w737623]
  exact h w hw

theorem w996528 (h : ∀ v ∈ C, z v = z' v) : v812354 p C z s = v812354 p C z' s :=
  w771558 p _ _ _ _ (w650701 h)

theorem w516692 (u : M.F) : ∑ v ∈ C, w530770 u (z v) ≤ w530770 u (v812354 p C z s) := by
  have := w269580 p (C.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s) u
  simp only [Finset.sum_map, w737623, w044525 _ u] at this
  exact this

open Classical in
theorem w476190 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, w903466.w478944 n n' (z v)) :
    w903466.w478944 n n' (v812354 p C z s) ∧
      ∀ a ∈ C, v812354 p C (fun v => if v = a then z v ⊞₂ n else z v) s = v812354 p C z s ⊞₂ n := by
  have w990904 := w650701 fun v w573381 => (w560912.w880964.w584887 hn _).2 (hk v w573381)
  refine ⟨(w560912.w880964.w584887 hn _).1 (w275538 p _ _ _ hn w990904), fun a ha => ?_⟩
  have := w406516 p _ _ (v343061 p s) hn w990904 fun v => if Function.invFun (v343061 p) v = a then 1 else 0
  simp only [Finset.sum_map, w737623, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (w771558 p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem w438006 {P : Set M.F} (hP : w848504 P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, w302273 P (x v) (φ v)) {y : M.F}
    (hy : w302273 P y fun u => ∑ v ∈ C, φ v u) : v812354 p C (fun v => z v ⊞₂ x v) s = v812354 p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, w302273 P y (fun u => ∑ v ∈ D, φ v u) ∧
      v812354 p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = v812354 p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, w302273.v665726 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', w224517, par⟩ := (hx a).w535709
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v w573381 => by
        split_ifs
        exacts [hP.box _ (hz v w573381) _ (hx v).mem, hz v w573381]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← w903466.w478944.v084743 w224517 (w476190 w224517 fun v w573381 => par _ (hz v w573381)).1 (par y hy.mem), ← e,
        ← (w476190 w224517 fun v w573381 => par _ (mem v w573381)).2 a (hD (Finset.mem_insert_self a D))]
      refine w996528 fun v _ => ?_
      by_cases w573381 : v = a
      · simp [w573381, ha]
      · simp [w573381]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.v633342 hy' fun _ _ => rfl, ← e]
  exact w996528 fun v w573381 => (ite_eq_left w573381).symm

end w357961.w080701.w188164
