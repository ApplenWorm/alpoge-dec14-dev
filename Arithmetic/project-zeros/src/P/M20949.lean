module
public import P.M14356
public import P.M03134
public import P.M69489
public import P.M69196
public import P.M77035

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w268495.w772410
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w156876 {E : w541013 L} (x y : E.w.W.M.F) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h1 : dist (x ⊞₂ y) x = w225675 y := by
    rw [dist_comm]
    exact w903466.w809199 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + w225675 y
  linarith

theorem w728627 {E : w541013 L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F) :
    w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w156876 _ _).trans (by linarith)

theorem w715694 {E : w541013 L} (u : Empty → E.w.W.M.F) : w381257 Finset.univ u = 0 := by
  simp [w381257]

theorem w629831 {E : w541013 L} (u : Unit → E.w.W.M.F) : w381257 Finset.univ u = u () := by
  simp [w381257]

theorem w364621 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.v970510 (F.w351293 w) ∧ (F.w351293 w).v463997 = 0 ∧ w225675 (F.w351293 w) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := w920300.w192360.w033484 (L := L) κ
  obtain ⟨c₂, h₂⟩ := w893547.w123737 (L := L)
  obtain ⟨c₃, h₃⟩ := w920300.w541013.w696611 (L := L) 0
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM w hw => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w530396 : E.v364617 c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w604799 : E.w323743 F.m F.c F.q := (h₂ E w463963 F).1 F.c (by simp) F.q (by simp)
  have hU : ∀ k, w369767 (E.w947723 F.X (F.w220291 k)) := (w996023.w618386 F).2.2.1
  have hT : E.v970510 (F.w351293 w) := by
    have h := h₁ E w371426 (ν := Fin F.M) (μ := Empty) F.m (fun _ => F.c) (fun _ => F.q)
      (fun k => E.w947723 F.X (F.w220291 k)) (fun _ => PUnit) (fun j => j.elim) w (fun _ => 0)
      (by simpa using hM) (by simp; positivity) (fun _ => w604799) hU (fun j => j.elim) (fun j => j.elim)
      (fun k => hw k) (fun j => j.elim)
    rw [w715694, w360789] at h
    exact h
  refine ⟨hT, hT.1.1, ?_⟩
  have w960916 : ∀ k, w225675 (F.w292559 k) ≤ E.Z := by
    intro k
    have h := h₃ E w530396 (ν := Unit) F.m (fun _ => F.c) (fun _ => F.q) (fun _ => E.w947723 F.X (F.w220291 k))
      (by simp) (fun _ => w604799) (fun _ => hU k)
    simpa [w541013.w158919, w629831, w958371.w292559] using h
  calc w225675 (F.w351293 w) ≤ ∑ k, w225675 (w k • F.w292559 k) := w728627 _ _
    _ ≤ ∑ _k : Fin F.M, E.Z := by
        gcongr with k
        rw [w889675]
        have hwk : (w k : ℝ) ≤ 1 := by exact_mod_cast hw k
        have hn := w603083 (F.w292559 k)
        nlinarith [w960916 k, (w k).2]
    _ = F.M * E.Z := by simp
    _ ≤ E.Z ^ κ * E.Z := by gcongr
    _ = E.Z ^ (κ + 1) := by ring

end w920300.w541013.w268495.w772410

end
