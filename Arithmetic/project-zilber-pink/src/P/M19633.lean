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
theorem w996528 (h : ∀ v ∈ C, z v = z' v) : v812354 p C z s = v812354 p C z' s :=
  w771558 p _ _ _ _ (Finset.forall_mem_map.2 fun v w573381 => by simp only [w737623, h v w573381])
theorem w516692 (u : M.F) : ∑ v ∈ C, w530770 u (z v) ≤ w530770 u (v812354 p C z s) := by
  simpa [w044525 u, w737623, v812354] using
    w269580 p (C.map (v343061 p)) (fun w => z (Function.invFun (v343061 p) w)) (v343061 p s) u
private theorem w929130 {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ v ∈ C, w903466.w478944 n n' (z v))
    (b : OnePoint (ZMod p) → ℝ≥0) : w903466.w478944 n n' (v812354 p C z s) ∧
      v812354 p C (fun v => z v ⊞₂ b v • n) s = v812354 p C z s ⊞₂ (∑ v ∈ C, b v) • n := by
  have hk' : ∀ w ∈ C.map (v343061 p), w560912.w746031 n n' (z (Function.invFun (v343061 (K := w702044 p) p) w)) :=
    Finset.forall_mem_map.2 fun v w573381 => by rw [w737623]; exact hn.w083920.2 (hk v w573381)
  have e := w406516 p _ _ (v343061 p s) hn hk' fun w => b (Function.invFun (v343061 (K := w702044 p) p) w)
  simp only [Finset.sum_map, w737623] at e
  exact ⟨hn.w083920.1 (w275538 p _ _ _ hn hk'), e⟩
open Classical in
theorem w476190 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, w903466.w478944 n n' (z v)) :
    w903466.w478944 n n' (v812354 p C z s) ∧
      ∀ a ∈ C, v812354 p C (fun v => if v = a then z v ⊞₂ n else z v) s = v812354 p C z s ⊞₂ n := by
  refine ⟨(w929130 hn hk 0).1, fun a ha => ?_⟩
  have e := (w929130 (s := s) hn hk fun v => if v = a then 1 else 0).2
  rw [Finset.sum_ite_eq', ite_eq_left ha, one_smul] at e; rw [← e]
  exact w996528 fun v _ => by split_ifs <;> simp [w360789]
theorem w438006 {P : Set M.F} (hP : w848504 P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, w302273 P (x v) (φ v))
    {y : M.F} (hy : w302273 P y fun u => ∑ v ∈ C, φ v u) :
    v812354 p C (fun v => z v ⊞₂ x v) s = v812354 p C z s ⊞₂ y := by
  classical
  have key : ∀ T ⊆ C, ∃ w, w302273 P w (fun u => ∑ v ∈ T, φ v u) ∧
      v812354 p C (fun v => if v ∈ T then z v ⊞₂ x v else z v) s = v812354 p C z s ⊞₂ w := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, (w302273.v665726 hP).congr fun u _ => by simp, by simp [w360789]⟩
    | insert a T ha ih =>
      intro hT; obtain ⟨w, hw, e⟩ := ih ((Finset.subset_insert a T).trans hT)
      obtain ⟨w426297, o, k⟩ := (hx a).w535709
      have st := (w476190 (s := s) (z := fun v => if v ∈ T then z v ⊞₂ x v else z v) o
        fun v w573381 => k _ (by split_ifs; exacts [hP.box _ (hz v w573381) _ (hx v).mem, hz v w573381])).2 a
        (hT (Finset.mem_insert_self a T))
      rw [e, w478944.v084743 o (w476190 o fun v w573381 => k _ (hz v w573381)).1 (k _ hw.mem), ← w996528] at st
      · exact ⟨w ⊞₂ x a, (hw.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm],
          st⟩
      · intro v _; by_cases hva : v = a <;> simp [hva, ha]
  obtain ⟨w, hw, e⟩ := key C subset_rfl
  rw [← w302273.v633342 hw hy fun _ _ => rfl, ← e]; exact w996528 fun v w573381 => by rw [ite_eq_left w573381]
end w357961.w080701.w188164
