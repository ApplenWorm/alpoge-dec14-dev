import P.M08194

noncomputable section
namespace w439130.E.w541061.w727035
open w357961
open w357961.w560388 (w689164 w816080)

theorem w642427 (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏] (val : w588642 T → 𝔏) :
    (G.w816080.v129527 T.dep s (V := w300491 T)).eval val ≤ (G.w816080.M T.dep s (V := w300491 T)).eval val := by
  rw [G.w816080.v129527, w689164.w148012]
  exact inf_le_left

theorem w217325 (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏] (val : w588642 T → 𝔏)
    (a : w439130.w667447 T.ι (w300491 T)) :
    (G.w816080.S T.dep s a).eval val ≤ (G.w816080.M T.dep s (V := w300491 T)).eval val := by
  cases a <;>
  · rw [G.w816080.S, w689164.w325544, w689164.w148012]
    exact sup_le inf_le_left (w642427 T s val)

theorem w303509 : w652842 := by
  intro T s 𝔏 _ val b x
  rw [up, w689164.w979088]
  induction x with
  | atom a => exact w217325 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem w051375 (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏] (val : w588642 T → 𝔏)
    (β : G.w036615 T.dep) :
    (G.w816080.w142726 T.dep s β (V := w300491 T)).eval val ≤ val ⟨(0 : w300491 T), 0, Pi.single β 1, 0⟩ := by
  rw [G.w816080.w142726, w689164.w148012, w689164.w328088, w689164.w328088]
  exact inf_le_right

theorem w525536 : w263817 := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.w036615 T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.w816080.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (w689164.w940768 val).1
      (le_refl ((w689164.v978533 (G.w816080.w142726 T.dep s β₀ (V := w300491 T)) (l.map (G.w816080.w142726 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (w051375 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (w051375 T s val _)

end w439130.E.w541061.w727035
