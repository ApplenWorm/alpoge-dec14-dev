import P.M28213

namespace w439130.w705092.w494574.w561867
open _root_.w439130.w705092.Order v256363 w823593 Filter Topology
open w459383 (w514462)

variable {k d n : ℕ}

private lemma w846881 (hG : w514462) {V : Type} [DecidableEq V] [Fintype V]
    {j : Fin (d + 2) ↪o Fin (d + n + 2)} {ε : Fin (d + 2) → Sym2 V} {ε' : Fin (d + n + 2) → Sym2 V}
    (hε : w024565 j ε ε') (h : w447035 ε') : w447035 ε := by
  obtain ⟨π, σ, -, -, w005232, w573381⟩ := hG.erase d (d + n) V j ε ε' hε
  intro v w
  obtain ⟨m, hm⟩ := h v w
  refine ⟨m, ?_⟩
  have hu : π (v394181 .univ) = v394181 .univ := by
    rw [w005232]
    congr 1
    ext i
    simp
  rw [← hm, ← ((w573381 v).1 (v394181 .univ ^ m)).1, map_pow, hu]

theorem w733625 : w120208 := by
  intro hC hG hE hN k d n Q u L a β v hu w469651 hcusp
  obtain ⟨O, hO, hOu⟩ := hN k d n Q (u 0) L a β w469651
  have w000881 : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O := hu.eventually hO
  by_cases hpc : w209440.w519440 (fun s => (u s).1)
  ·
    have hi : ∃ i, (u 0).1.w192684 ((u 0).2 i).1 := by
      by_contra w713276
      push Not at w713276
      exact hcusp ⟨hpc, w713276⟩
    obtain ⟨i, hi⟩ := hi
    filter_upwards [w000881] with s hs w col hw hcol
    by_contra hoff
    push Not at hoff
    have w559697 := hG.w659157 d (d + n) (Fin k) (Q.j w) (Q.ε w.w482450) (Q.ε' w) (Q.extend w) col v
      (w846881 hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    have hm : Q.m w i ∉ Set.range (Q.j w) := (Q.cover w (Q.m w i)).2 ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := w559697.2 (Q.m w i) hm
    obtain ⟨-, hβ, hnorm⟩ := (hOu w (hw ▸ hs)).2 col hcol
    exact hx ((hnorm _ (hcol.2 _).1).1 (hβ i ▸ hi) x)
  ·
    have w829438 := hC.w297205 k d Q.tow032377 (fun s => (u s).1) L a β v
      (continuous_fst.continuousAt.comp hu) w469651.1 hpc
    filter_upwards [w000881, w829438] with s hs w575261 w col hw hcol
    by_contra hoff
    push Not at hoff
    have w559697 := hG.w659157 d (d + n) (Fin k) (Q.j w) (Q.ε w.w482450) (Q.ε' w) (Q.extend w) col v
      (w846881 hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    obtain ⟨l, t, hlt⟩ := w575261 w.w482450 (col ∘ Q.j w) (by rw [← hw]; rfl) ((hOu w (hw ▸ hs)).2 col hcol).1
    exact w559697.1 l t hlt

end w439130.w705092.w494574.w561867
