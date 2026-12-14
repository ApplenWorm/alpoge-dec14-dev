import P.M72197
import P.M01535
import P.M67697

namespace w439130.w705092.v256363
open w439130.w705092.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma w196855 (i : Fin d) : gen i * gen i = (1 : Order.v895175 d) := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma w420163 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.v895175 d) :=
  inv_eq_of_mul_eq_one_left (w196855 i)

private lemma w493148 (l : List (Fin d)) : v333374 l.reverse = (v333374 l)⁻¹ := by
  rw [v333374, v333374, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, w420163]

private lemma w894827 {l : List (Fin d)} (h : v035323 l) : v035323 l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma w753337 (hN : v092584) (g : Order.v895175 d) : v035323 (w086941 g) ∧ v333374 (w086941 g) = g :=
  Classical.epsilon_spec (p := fun l => v035323 l ∧ v333374 l = g) (hN d g).exists

private lemma w190042 (hN : v092584) {l : List (Fin d)} (hl : v035323 l) {g : Order.v895175 d}
    (h : v333374 l = g) : w086941 g = l :=
  (hN d g).unique (w753337 hN g) ⟨hl, h⟩

private lemma w265869 (hN : v092584) (g : Order.v895175 d) : w086941 g⁻¹ = (w086941 g).reverse :=
  w190042 hN (w894827 (w753337 hN g).1) (by rw [w493148, (w753337 hN g).2])

private lemma w158646 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (w649264 ε v l).2.length ≤ l.length := by
  induction l generalizing v with
  | nil => simp [w649264]
  | cons i l ih =>
    rw [w649264]
    split_ifs
    · simpa using ih _
    · exact (ih v).trans (Nat.le_succ _)

private lemma w131126 (ε : Fin d → Sym2 V) (v : V) (i : Fin d) (l : List (Fin d))
    (h : (w649264 ε v (i :: l)).2 = i :: l) : v ∈ ε i := by
  by_contra w573381
  have hl := w158646 ε v l
  rw [w649264, ite_eq_right w573381] at h
  have := congrArg List.length h
  simp at this
  omega

private theorem w254742 (hN : v092584) (hW : w014962) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) (g : Order.v895175 (d + 2)) (hg : g ∈ v121055 S) :
    (∀ i, (w086941 (v809484 ε v g)).head? = some i → v ∈ ε i) ∧
    (∀ i, (w086941 (v809484 ε v g)).getLast? = some i → v380217 ε v g ∈ ε i) ∧ ∀ i ∈ w086941 (v809484 ε v g), i ∈ S := by
  have head : ∀ (w : V) (k : Order.v895175 (d + 2)) i, (w086941 (v809484 ε w k)).head? = some i → w ∈ ε i := by
    intro w k i hi
    have hk := ((hW d V ε w).2.2.2.2 k).2.2.2.1
    cases h : w086941 (v809484 ε w k) with
    | nil => simp [h] at hi
    | cons j l =>
      rw [h] at hi hk
      simp only [List.head?_cons, Option.some.injEq] at hi
      subst hi
      exact w131126 ε w j l hk
  refine ⟨head v g, ?_, ?_⟩
  · intro i hi
    have hmul := ((hW d V ε v).2.2.2.2 g).1 g⁻¹
    rw [mul_inv_cancel, (hW d V ε v).2.1, (hW d V ε v).2.2.1] at hmul
    have hinv : v809484 ε (v380217 ε v g) g⁻¹ = (v809484 ε v g)⁻¹ := eq_inv_of_mul_eq_one_right hmul.2.symm
    apply head (v380217 ε v g) g⁻¹ i
    rw [hinv, w265869 hN, List.head?_reverse]
    exact hi
  · intro i hi
    have h1 := ((hW d V ε v).2.2.2.2 g).2.2.2.2.2 S hg
    exact (((hW d V ε v).2.2.2.2 (v809484 ε v g)).2.2.2.2.2 S h1.1).2 i hi

theorem w512718 : w866423 := by
  intro hN hB hS hW d V _ _ ε a b φ ε' hφ h1 h2
  refine ⟨fun w => if w ∈ ε b ∧ w ∉ ε a then -1 else 0, fun v g hg => ?_⟩
  obtain ⟨w519863, w450383⟩ := w438592.w155833.w734115.w778026 hW ε ε' a b φ hφ h1 h2 v g hg
  refine ⟨w519863, ?_⟩
  rw [w450383]
  obtain ⟨hhead, hlast, w984976⟩ := w254742 hN hW ε {a, b} v g hg
  have w754772 : ∀ i ∈ w086941 (v809484 ε v g), i = a ∨ i = b := fun i hi => by simpa using w984976 i hi
  obtain ⟨D2, w033410, D1⟩ := w438592.w155833.v875814.w773721 hN hB φ hφ (v809484 ε v g) w754772
  by_cases hx : v809484 ε v g = 1
  · have hw : v380217 ε v g = v := by
      have := ((hW d V ε v).2.2.2.2 g).2.1
      rw [hx, (hW d V ε v).2.1] at this
      exact this.symm
    rw [hx, hw, map_one, mul_one]
    split_ifs <;> simp [w420163, w196855]
  have w713276 : w086941 (v809484 ε v g) ≠ [] := by
    intro h
    apply hx
    rw [← (w753337 hN (v809484 ε v g)).2, h]
    rfl
  have w623877 : v ∉ ε a → (w086941 (v809484 ε v g)).head? = some b := by
    intro hva
    rcases hi : (w086941 (v809484 ε v g)).head? with _ | i
    · exact absurd (List.head?_eq_none_iff.1 hi) w713276
    · rcases w754772 i (List.mem_of_mem_head? hi) with rfl | rfl
      · exact absurd (hhead _ hi) hva
      · rfl
  have w471838 : v380217 ε v g ∉ ε a → (w086941 (v809484 ε v g)).getLast? = some b := by
    intro hwa
    rcases hi : (w086941 (v809484 ε v g)).getLast? with _ | i
    · exact absurd (List.getLast?_eq_none_iff.1 hi) w713276
    · rcases w754772 i (List.mem_of_mem_getLast? hi) with rfl | rfl
      · exact absurd (hlast _ hi) hwa
      · rfl
  by_cases w573381 : v ∈ ε b ∧ v ∉ ε a <;> by_cases hw : v380217 ε v g ∈ ε b ∧ v380217 ε v g ∉ ε a
  · obtain ⟨hw1, w503105⟩ := D1 (w623877 w573381.2) (w471838 hw.2)
    simp only [ite_eq_left w573381, ite_eq_left hw, w420163]
    exact ⟨⟨fun h => absurd h w503105, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, w503105⟩ := D2 (w623877 w573381.2)
    simp only [ite_eq_left w573381, ite_eq_right hw, w420163, mul_one]
    exact ⟨⟨fun h => absurd h w503105, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, w503105⟩ := w033410 (w471838 hw.2)
    simp only [ite_eq_right w573381, ite_eq_left hw, inv_one, one_mul]
    exact ⟨⟨fun h => absurd h w503105, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · simp only [ite_eq_right w573381, ite_eq_right hw, inv_one, one_mul, mul_one]
    exact ⟨MulEquiv.map_eq_one_iff φ, by rw [hS _ a b φ hφ]; ring⟩

end w439130.w705092.v256363
