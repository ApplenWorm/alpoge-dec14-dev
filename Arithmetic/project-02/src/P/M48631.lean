import P.M51939
import P.M26172
import P.M57118
import P.M18817
import P.M56704

noncomputable section

namespace w439130.w618655

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420
open scoped Classical

theorem w307627 : w008567 := by
  intro o w851052 k K _ _ _ _ z g n₀ n₁ N s
  have re := w678756 o.w537204.w482450 o.val.w308158
  have w097175 := w575336 o.term.w581994 (w793744 o.w537204.w482450 o.val.w308158 re)
    (w714954 o.w537204.w482450 o.val o.val.w801561 re)
  refine ⟨?_, fun X => ⟨?_, fun b => ?_⟩⟩
  · simp only [Set.ofPred_exists]
    exact Set.countable_iUnion fun j => Set.countable_iUnion fun l => Set.countable_iUnion fun l' =>
      Set.Subsingleton.countable fun X hX Y hY => (w851052.form k K).ext X Y (hX.trans hY.symm)
  · refine Set.Countable.mono ?_ (Set.countable_univ_pi fun _ : Fin s => (Set.countable_range (Nat.cast : ℕ → k)).union
      (X.K.support.countable_toSet.image fun y => y.val X.x))
    intro b hb i _
    rcases hb i with ⟨n, -, h⟩ | ⟨y, -, h1, h2⟩
    exacts [.inl ⟨n, h.symm⟩, .inr ⟨y, Finsupp.mem_support_iff.mpr h1, h2⟩]
  · refine (Set.countable_iUnion fun J : ∀ w : v673867 n₀ n₁, Fin (dim g w) → ℕ × ℕ × ℕ =>
      Set.Subsingleton.countable (s := {f : w710469 g n₀ n₁ → K | v782116 X b ∧ ∀ w : v673867 n₀ n₁,
        v359387 X w (fun i => f ⟨w, i⟩) ∧ (∀ j, ((J w j).1 : k) ∉ Set.range b) ∧
          ∀ i j, w664351 X z (J w j) (f ⟨w, i⟩) = if i = j then 1 else 0}) ?_).mono ?_
    · rintro f ⟨hb, hf⟩ f' ⟨-, hf'⟩
      funext ⟨w, i⟩
      obtain ⟨h1, h2, h3⟩ := hf w
      have : (Matrix.of fun i j => w664351 X z (J w j) (f ⟨w, i⟩)) = 1 := by
        ext i j
        rw [Matrix.of_apply, h3, Matrix.one_apply]
      exact ((w097175 k K X s b hb z w _ _ h1).2 (J w) h2 (by rw [this]; simp)).2.2 _ (v359387.v509008 h1 i) _
        (v359387.v509008 (hf' w).1 i) fun j => (h3 i j).trans ((hf' w).2.2 i j).symm
    · rintro _ ⟨e, he, rfl⟩
      choose J h1 h2 using fun w : v673867 n₀ n₁ => (he.basis w w.2).2
      exact Set.mem_iUnion.mpr ⟨J, he.branch, fun w => ⟨(he.basis w w.2).1, fun j => (h1 w j).2, h2 w⟩⟩

end w439130.w618655
