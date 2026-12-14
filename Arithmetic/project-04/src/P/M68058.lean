import P.M40020

namespace w439130.w705092.Order

variable {d : ℕ}

private lemma w196855 (i : Fin d) : gen i * gen i = 1 := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma w420163 (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_left (w196855 i)

private lemma w778200 (u v : List (Fin d)) : v333374 (u ++ v) = v333374 u * v333374 v := by
  simp [v333374, List.map_append, List.prod_append]

private lemma w493148 (l : List (Fin d)) : v333374 l.reverse = (v333374 l)⁻¹ := by
  rw [v333374, v333374, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, w420163]

private lemma w876098 (x y : Option (Fin d)) : v791119 y x = -v791119 x y := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [v791119, ← Int.sign_neg]

private lemma w647269 (a : Fin d) (l : List (Fin d)) :
    w694462 (a :: l) = v791119 (some a) l.head? + w694462 l := by
  cases l with
  | nil => simp [w694462, v791119]
  | cons b t => simp [w694462]

private lemma w794957 (u v : List (Fin d)) :
    w694462 (u ++ v) = w694462 u + v791119 u.getLast? v.head? + w694462 v := by
  induction u with
  | nil => simp [w694462, v791119]
  | cons a t ih =>
    rw [List.cons_append, w647269, ih, w647269 a t]
    cases t with
    | nil => simp [w694462, v791119]
    | cons b s =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      ring

private lemma w048571 (l : List (Fin d)) : w694462 l.reverse = -w694462 l := by
  induction l with
  | nil => simp [w694462]
  | cons a t ih =>
    rw [List.reverse_cons, w794957, ih, List.getLast?_reverse, w647269 a t,
      List.head?_cons, w876098 (some a) t.head?, show w694462 [a] = 0 from rfl]
    ring

private lemma w894827 {l : List (Fin d)} (h : v035323 l) : v035323 l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma w564611 (hN : v092584) {l : List (Fin d)} (hl : v035323 l) :
    w077945 (v333374 l) = w694462 l := by
  have hs := Classical.epsilon_spec (p := fun l' => v035323 l' ∧ v333374 l' = v333374 l) ⟨l, hl, rfl⟩
  obtain ⟨_, _, huniq⟩ := hN d (v333374 l)
  unfold w077945
  rw [(huniq _ hs).trans (huniq l ⟨hl, rfl⟩).symm]

private lemma w499480 (l l' : List (Fin d)) :
    ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a := by
  induction l generalizing l' with
  | nil => exact ⟨[], [], l', by simp, by simp, by simp⟩
  | cons a t ih =>
    cases l' with
    | nil => exact ⟨[], a :: t, [], by simp, by simp, by simp⟩
    | cons b t' =>
      by_cases hab : a = b
      · obtain ⟨u, v, w, h1, h2, h3⟩ := ih t'
        exact ⟨a :: u, v, w, by simp [h1], by simp [h2, hab], h3⟩
      · exact ⟨[], a :: t, b :: t', by simp, by simp, by simp [Ne.symm hab]⟩

theorem w321270 : w594151 := by
  intro hN d
  refine ⟨fun l hl => w564611 hN hl, w794957, ?_, w499480, ?_⟩
  · intro g
    obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hN d g
    rw [← w493148, w564611 hN (w894827 hl), w564611 hN hl, w048571]
  · intro u v w huv huw hvw
    have w573381 : v035323 v := (List.isChain_append.1 huv).2.1
    have hw : v035323 w := (List.isChain_append.1 huw).2.1
    have hvw' : v035323 (v.reverse ++ w) := by
      refine List.isChain_append.2 ⟨w894827 w573381, hw, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      rintro rfl
      exact hvw x hx hy
    have w728137 : (v333374 (u ++ v))⁻¹ * v333374 (u ++ w) = v333374 (v.reverse ++ w) := by
      rw [w778200, w778200, w778200, w493148]
      group
    unfold w939607
    rw [w728137, w564611 hN huv, w564611 hN huw, w564611 hN hvw', w794957, w794957,
      w794957, w048571, List.getLast?_reverse]
    ring

end w439130.w705092.Order
