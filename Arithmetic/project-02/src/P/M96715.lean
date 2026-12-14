import P.M08963
import P.M07408

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

open w500499 in
theorem w002403 : w634674 := by
  intro sl G _ C w351783 r I h
  have m := sl G C w351783 r I h
  have hc : ∀ {A B : G}, A ∈ C → B ∈ C → ∀ j, (Fin.cons B (fun _ => A) : Fin (r + 1) → G) j ∈ C :=
    fun hA hB => Fin.cases hB fun _ => hA
  have hh : ∀ A ∈ C, ∀ B ∈ C, ∀ a b : ℕ, 0 < a → 0 < b →
      I (Fin.cons (b • B) fun _ => a • A) = a ^ r * b * I (Fin.cons B fun _ => A) := fun A hA B hB a b ha hb => by
    have := m.hom _ (hc hA hB) (Fin.cons b fun _ => a) (Fin.cases hb fun _ => ha)
    rw [Fin.prod_univ_succ] at this
    convert this using 2
    · exact funext (Fin.cases rfl fun _ => rfl)
    · simp [mul_comm]
  have hd : ∀ A : G, (Fin.cons A (fun _ => A) : Fin (r + 1) → G) = fun _ => A := fun A =>
    funext (Fin.cases rfl fun _ => rfl)
  refine ⟨h.tov144735, fun A hA B hB => h.pos _ (hc hA hB), fun A hA => h.add _ fun _ => hA,
    fun A hA A' hA' B hB B' hB' e e' => m.mono _ _ (hc hA hB) (hc hA' hB') (Fin.cases e' fun _ => e), hh,
    fun A hA B hB => ?_, fun A hA B hB Q hQ N hN a e e' => ?_⟩
  · have : ∀ s : Finset (Fin (r + 1)), I (fun _ => A) + s.card * I (Fin.cons B fun _ => A) ≤
        I (s.piecewise (fun _ => A + B) fun _ => A) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        have h1 := fun i => v509008 s (fun _ => hA) (fun _ => h.w947723 _ hA _ hB) i
        have h2 := m.mono (Function.update (fun _ => A) j B)
          (Function.update (s.piecewise (fun _ => A + B) fun _ => A) j B)
          (Function.forall_update_iff _ (fun _ x => x ∈ C) |>.2 ⟨hB, fun _ _ => hA⟩)
          (Function.forall_update_iff _ (fun _ x => x ∈ C) |>.2 ⟨hB, fun i _ => h1 i⟩) fun i => by
            by_cases e : i = j
            · simpa [e] using h.zero
            · simp only [Function.update_of_ne e]
              by_cases e' : i ∈ s
              · simpa [e'] using h.sub hB
              · simpa [e'] using h.zero
        rw [w829821 h] at h2
        rw [Finset.piecewise_insert, m.add _ h1 j A hA B hB, v959090 (fun _ => A) _ hj, Finset.card_insert_of_notMem hj]
        change I (Fin.cons B fun _ => A) ≤ _ at h2
        push_cast
        linarith
    simpa [hd] using this Finset.univ
  · have : ∀ s : Finset (Fin r), (a + 1) * (I (Fin.cons N (s.piecewise (fun _ => A + B) fun _ => A)) -
        I (Fin.cons N fun _ => A)) ≤ s.card * (a + 1) ^ r * I (Fin.cons N fun _ => Q) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        have h1 : ∀ i, (Fin.cons N (s.piecewise (fun _ => A + B) fun _ => A) : Fin (r + 1) → G) i ∈ C :=
          Fin.cases hN fun i => v509008 s (fun _ => hA) (fun _ => h.w947723 _ hA _ hB) i
        have h0 := a.succ_pos
        have h2 := m.mono (Function.update _ j.succ ((a + 1) • B)) _
          (Function.forall_update_iff _ (fun _ x => x ∈ C) |>.2 ⟨h.tov144735.v891801 hB h0, fun i _ => h1 i⟩)
          (hc (h.tov144735.v891801 hQ h0) (h.tov144735.v891801 hN one_pos)) (by
            rw [← Fin.cons_update]
            refine Fin.cases (by simpa using h.zero) fun i => ?_
            simp only [Fin.cons_succ]
            by_cases e₀ : i = j
            · rw [e₀, Function.update_self, ← smul_sub]
              exact h.tov144735.w215139 e' _
            · rw [Function.update_of_ne e₀]
              refine s.piecewise_cases (fun _ => A + B) (fun _ => A) (fun x : G => (a + 1) • Q - x ∈ w351783) ?_ ?_
              · convert h.w046127 _ e _ e' using 1; module
              · convert h.w046127 _ e _ (h.sub hQ) using 1; module)
        rw [hom h _ h1 _ hB h0, hh Q hQ N hN _ _ h0 one_pos] at h2
        rw [Finset.piecewise_insert, Fin.cons_update, m.add _ h1 _ A hA B hB, ← Fin.cons_update,
          v959090 (fun _ => A) _ hj, Finset.card_insert_of_notMem hj]
        push_cast at h2 ⊢
        linarith
    simpa using this Finset.univ

end w439130.w034418.v610620
