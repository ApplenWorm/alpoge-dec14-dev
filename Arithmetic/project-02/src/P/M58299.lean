import P.M70473
import P.M08963

namespace w439130.w034418.v610620

open w902588 IntermediateField Module
open scoped NNReal

theorem w082514 : w017910 := by
  intro hP hD hH hI hM hV hT F M _ _ _ _ _ r x hx
  obtain ⟨I, L⟩ := hI F M r x hx
  obtain ⟨X, w034423, w686601⟩ := hM F M _ x hx
  have ex : ∀ φ, ∃ A : Finset M, φ ∈ Cone F → w898903 F A ∧ v510590 id A = φ := fun φ => by
    by_cases h : φ ∈ Cone F (M := M)
    exacts [h.imp fun _ e _ => e, ⟨∅, fun e => absurd e h⟩]
  choose rep hr using ex
  have cone : v144735 (Cone F (M := M)) (w618655 F) :=
    ⟨by
      rintro _ ⟨A, a, rfl⟩ _ ⟨B, -, rfl⟩
      obtain ⟨S, s, -, e⟩ := hP M A B
      exact ⟨S, a.mono s, e⟩, by
      rintro _ ⟨A, -, rfl⟩
      exact w618655.v221160 (w259036 _ _), w618655.v221160 le_rfl, fun _ a _ b => w618655.add a b⟩
  have inter : Inter (Cone F (M := M)) (w618655 F) fun A => (I (rep ∘ A) : ℝ) :=
    { cone with
      symm := fun σ A => congrArg _ (L.symm σ (rep ∘ A))
      pos := fun A h => Nat.cast_pos.2 (L.pos _ fun j => (hr _ (h j)).1)
      add := fun A h B b B' b' => by
        obtain ⟨η, γ, e, -, c⟩ := L.w482450 (rep ∘ A) fun j => (hr _ (h j)).1
        have s := cone.w947723 B b B' b'
        simp only [Fin.comp_cons]
        rw [c _ (hr _ s).1, c _ (hr _ b).1, c _ (hr _ b').1,
          (hH F M η e).1 (rep B) (rep B') _ (by rw [(hr _ s).2, (hr _ b).2, (hr _ b').2]), mul_add]
      mono := fun A h B b B' b' d => by
        obtain ⟨η, γ, e, g, c⟩ := L.w482450 (rep ∘ A) fun j => (hr _ (h j)).1
        simp only [Fin.comp_cons]
        rw [c _ (hr _ b).1, c _ (hr _ b').1]
        exact mul_le_mul_of_nonneg_left ((hH F M η e).2 _ _ (by rwa [(hr _ b).2, (hr _ b').2])) g.le }
  have diag : ∀ A : Valuation M ℝ≥0 → ℝ, rep ∘ (Fin.cons A fun _ => A : Fin (r + 1) → _) = fun _ => rep A :=
    fun A => funext fun j => Fin.cases rfl (fun _ => rfl) j
  refine ⟨_, v510590 id X, ⟨hT _ _ _ r _ inter, ⟨X, w034423, rfl⟩, ?_, fun A a B b θ t0 t1 n₀ => ?_⟩, fun φ h => ?_⟩
  · rintro _ ⟨A, a, rfl⟩ _ ⟨B, -, rfl⟩
    exact hD F M A B a
  · simp only [diag] at t1 ⊢
    rw [Fin.comp_cons] at t1
    obtain ⟨n, hn, e, A', a', e', H⟩ := hV F M r I L X _ _ w034423 w686601 (hr _ a).1 (hr _ b).1 θ t0 t1 n₀
    rw [(hr _ a).2, (hr _ b).2] at e e'
    exact ⟨n, hn, e, _, ⟨A', a', rfl⟩, e', H _ (hr _ ⟨A', a', rfl⟩).1 (hr _ ⟨A', a', rfl⟩).2⟩
  · obtain ⟨η, γ, e, g, c⟩ := L.w482450 (fun _ => rep φ) fun _ => (hr _ h).1
    refine ⟨η, γ, e, g, fun B b => ?_⟩
    have s := hr _ ⟨B, b, rfl⟩
    simp only [Fin.comp_cons]
    refine (c _ s.1).trans (congrArg _ (le_antisymm ((hH F M η e).2 _ _ ?_) ((hH F M η e).2 _ _ ?_))) <;>
    · rw [s.2, sub_self]
      exact cone.zero

end w439130.w034418.v610620
