import P.M97857
import P.M04593

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w623008 : w166426 := by
  intro sp ch w097175 k K _ _ _ _ z g n₀ n₁ hz hg h2 h₀ h₁
  obtain ⟨j, l, l', X, s, b, hx, hb, hex, w713276⟩ := ch k K z hz
  have key (w : ℕ) : ∃ (e : Fin (dim g w) → K) (J : Fin (dim g w) → ℕ × ℕ × ℕ) (N : ℕ), 2 ≤ w → v359387 X w e ∧
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, w664351 X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : 2 ≤ w
    swap
    · exact ⟨0, 0, 0, fun h => absurd h hw⟩
    obtain ⟨f, hf⟩ := (v059528 sp X (hg X) h2).2 w hw
    obtain ⟨m1, w066881⟩ := w097175 k K X s b hb z w _ f hf
    obtain ⟨J, h3, h4⟩ := m1 hz
    obtain ⟨⟨e, h5, w911673⟩, -⟩ := w066881 J h3 h4
    refine ⟨e, J, Finset.univ.sup fun j => (J j).1 + (J j).2.1 + (J j).2.2, fun _ => ⟨h5, fun j => ⟨?_, h3 j⟩, w911673⟩⟩
    have := Finset.le_sup (f := fun j => (J j).1 + (J j).2.1 + (J j).2.2) (Finset.mem_univ j)
    exact ⟨le_trans (by omega) this, le_trans (by omega) this, le_trans (by omega) this⟩
  choose e J N he using key
  refine ⟨l + l' + (s * (2 * n₀ + n₁ + 1) * v957260 X + s + v957260 X) + (v673867 n₀ n₁).sup N, _, X, s, b, e, hex,
    ⟨h2, h₀, h₁⟩, hg X, ⟨j, l, l', by omega, by omega, hx⟩, hb, w713276, ⟨le_rfl, by omega⟩, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3⟩ := he w (w073174 h₀ h₁ hw).1
  have := (Finset.le_sup (f := N) hw).trans (Nat.le_add_left _ (l + l' + (s * (2 * n₀ + n₁ + 1) * v957260 X + s + v957260 X)))
  exact ⟨a1, J w, fun j => ⟨(a2 j).1.trans ⟨this, this, this⟩, (a2 j).2⟩, a3⟩

end w439130.w893729.v999155
