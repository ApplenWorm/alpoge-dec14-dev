module
public import P.M15122
public import P.M36008
public import P.M80188
public import P.M35996

@[expose] public section

namespace w387988.w624524
open w439130.V.w618655 w439130.V.w214750 w387988.w233111

def w053953 : ℕ → ℕ := w126701^[6] w958404

def w696583 : ℕ → ℕ := w126701^[7] w888625

def w915486 : Prop := ∀ G G' : ℕ → ℕ, v383889 1 G G' →
  ((w811703 G fun g d => G (g + d)) → w054166 G') ∧ (w291154 G G → w607234 G')

theorem w388959 {G : ℕ → ℕ} (h : w767388 G) : ∀ i, w767388 (w126701^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact (w174552 _ (w388959 h i)).2.2.1

theorem w255452 {G : ℕ → ℕ} (h : w767388 G) (i k j : ℕ) : v383889 k (w126701^[i] G) (w126701^[k + j + i] G) := by
  rw [Function.iterate_add_apply]
  exact (w174552 _ (w388959 h i)).2.2.2.2.2.2.2.2.2.1 k j

theorem w726273 (c : w011933) {G : ℕ → ℕ} (h : Computable G) : ∀ i, Computable (w126701^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact c _ (w726273 c h i)

theorem w246461 (c : w011933) (e : w211980) (fibre : w915486) (w265778 : w897473.w602133)
    (integral : Integral.w602133) : Computable w053953 ∧ w897473.w669514 w053953 ∧
      Integral.w194875 (w053953 0) ∧ Integral.w284652 w053953 ∧ Integral.w713787 w053953 := by
  have f : w054166 (w126701^[1] w958404) :=
    (fibre _ _ (w255452 e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨w726273 c e.2.1 6, (w265778 _ _ (w255452 e.1 1 5 0)).1 f,
    (integral _ _ (w255452 e.1 1 1 4)).1 f⟩

theorem w318802 {G : ℕ → ℕ} (h : w767388 G) (frames : w291154 G G) (fibre : w915486)
    (w265778 : w897473.w602133) (integral : Integral.w602133) (w948472 : w295499.w602133) :
    w897473.w101778 (w126701^[7] G) ∧ w897473.w174758 (w126701^[7] G) ∧
      Integral.w089154 (w126701^[7] G) ∧ Integral.w145467 (w126701^[7] G) ∧
      w295499.w911438 (w126701^[7] G 0) ∧ w295499.w457166 (w126701^[7] G 0) := by
  have j₁ : v383889 1 G (w126701^[1] G) := w255452 h 0 1 0
  have w099321 : v383889 1 G (w126701^[6] G) := w255452 h 0 1 5
  have w020633 : v383889 5 (w126701^[1] G) (w126701^[6] G) := w255452 h 1 5 0
  have w465851 : v383889 5 (w126701^[1] G) (w126701^[7] G) := w255452 h 1 5 1
  have w475396 : v383889 1 (w126701^[6] G) (w126701^[7] G) := w255452 h 6 1 0
  have f₁ := (fibre _ _ j₁).2 frames
  have f₆ := (fibre _ _ w099321).2 frames
  have c₆ := (w265778 _ _ w020633).2 f₁
  have w114470 := (w265778 _ _ w465851).2 f₁
  have i₇ := integral _ _ w475396
  exact ⟨w114470.1, w114470.2, i₇.2.1 f₆, i₇.2.2 c₆.2, w948472 _ _ w475396 f₆ c₆.1 c₆.2⟩

theorem w388078 (c : w011933) (e : w313652) (fibre : w915486) (w265778 : w897473.w602133)
    (integral : Integral.w602133) (w948472 : w295499.w602133) : Computable w696583 ∧
      w897473.w101778 w696583 ∧ w897473.w174758 w696583 ∧
      Integral.w089154 w696583 ∧ Integral.w145467 w696583 ∧
      w295499.w911438 (w696583 0) ∧ w295499.w457166 (w696583 0) := by
  unfold w696583
  exact ⟨w726273 c e.2.1 7, w318802 e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre w265778 integral w948472⟩

end w387988.w624524
