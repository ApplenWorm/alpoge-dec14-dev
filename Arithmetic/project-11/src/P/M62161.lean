import P.M64596

noncomputable section

namespace w403962.w300987
open w357961 w439130 w439130.E.w541061
open w357961.w560388 (w689164 w816080)

private theorem w978310 (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏]
    (val : w588642 T → 𝔏) (a : w439130.w667447 T.ι (w300491 T)) :
    (G.w816080.S T.dep s a).eval val ≤ (G.w816080.M T.dep s : w689164 (w588642 T)).eval val := by
  cases a <;>
  · rw [G.w816080.S, w689164.w325544, w689164.w148012, G.w816080.v129527, w689164.w148012]
    exact sup_le inf_le_left inf_le_left

theorem w002629 (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏]
    (val : w588642 T → 𝔏) (b : Bool) (x : w689164 (w439130.w667447 T.ι T.V)) :
    (up T s b x).eval val ≤ (G.w816080.M T.dep s : w689164 (w588642 T)).eval val := by
  rw [up, w689164.w979088]
  induction x with
  | atom a => exact w978310 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem w005712 (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏]
    (val : w588642 T → 𝔏) (β : G.w036615 T.dep) :
    (G.w816080.M T.dep s : w689164 (w588642 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have w265939 (β : G.w036615 T.dep) :
      (G.w816080.w142726 T.dep s β : w689164 (w588642 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.w816080.w142726, w689164.w148012, w689164.w328088, w689164.w328088]
    exact inf_le_right
  unfold G.w816080.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (w265939 β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((w689164.w940768 val).1 le_rfl).1
    · exact ((w689164.w940768 val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem w761080 (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏]
    (val : w588642 T → 𝔏) (r : w439130.v922959 T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, w689164.w979088]
  refine ⟨((w689164.w945229 _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← w689164.w148012]
  exact ((w689164.w945229 _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end w403962.w300987
