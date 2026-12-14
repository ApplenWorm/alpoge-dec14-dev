module

public import P.M08430

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L}

theorem w518810 : (v887503.o : (h.w683382 p).T.tow738040.X) ∈ w779828 (h.w683382 p) := by
  refine ⟨(h.w683382 p).v485645.w464316, (v887503.o : (h.w683382 p).T.tow738040.X).pt.2, 0, ?_⟩
  have e : (v887503.o : (h.w683382 p).T.tow738040.X).pt.1 = (h.w683382 p).T.o := by
    show (h.w683382 p).T.tow738040.o.pow Unit = (h.w683382 p).T.o
    exact v556251.w972527 _
  have hm : (h.w683382 p).T.o ∈ (h.w683382 p).T.L Unit := e ▸ (v887503.o : (h.w683382 p).T.tow738040.X).pt.2
  have hz := v556251.w033000 ((h.w683382 p).T.w455080 _ hm)
  rw [e]
  exact ⟨by rw [hz], by rw [neg_zero, hz]⟩

theorem v750023.w102126 {w668408 : Set h.W.M.F} {r' : ℝ} (hr' : 0 ≤ r')
    (w223311 : ∀ z ∈ w668408, w106374 z ∧ w636320 z ∧ w225675 z ≤ r' ∧ ∃ I : Finset v642603, w518530 I ∧ w964890 I z)
    {k : ℕ} {Λ : (h.w683382 p).T.tow738040.X}
    (hΛ : Λ ∈ (v640539.w435195 (h.w683382 p)).w003193 w668408 v887503.o k) :
    ∃ s : v750023 h p, s.v749107 = Λ ∧ s.w846178.length ≤ k ∧ s.v725453 ≤ k * r' ∧ ∀ z ∈ s.w846178, z ∈ w668408 := by
  induction k generalizing Λ with
  | zero =>
    have e : Λ = v887503.o := hΛ
    subst e
    exact ⟨⟨[], by simp, by simp, by simp⟩, rfl, by simp, by simp [v750023.v725453], by simp⟩
  | succ k ih =>
    obtain hΛ | ⟨n', hn', z, hz, rfl⟩ := hΛ
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih hΛ
      refine ⟨s, h1, by omega, ?_, h4⟩
      push_cast
      linarith
    · obtain ⟨s, rfl, h2, h3, h4⟩ := ih hn'
      obtain ⟨hc, hb, hn, w965006⟩ := w223311 z hz
      refine ⟨⟨s.w846178 ++ [z], ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.w243281 w hw
        · rw [List.mem_singleton.1 hw]
          exact hc
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.bdd w hw
        · rw [List.mem_singleton.1 hw]
          exact hb
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.w278090 w hw
        · rw [List.mem_singleton.1 hw]
          exact w965006
      · show (s.w846178 ++ [z]).foldl (w617739 (h.w683382 p)) v887503.o = w617739 (h.w683382 p) (s.w846178.foldl (w617739 (h.w683382 p)) v887503.o) z
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · simp only [List.length_append, List.length_singleton]
        omega
      · show ((s.w846178 ++ [z]).map w225675).sum ≤ ((k + 1 : ℕ) : ℝ) * r'
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have w977972 : (s.w846178.map w225675).sum ≤ k * r' := h3
        push_cast
        linarith
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact h4 w hw
        · rw [List.mem_singleton.1 hw]
          exact hz

end w920300.w196431
