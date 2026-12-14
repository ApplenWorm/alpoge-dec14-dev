import P.M30414

noncomputable section

namespace w439130.w893729.Val.w162856

open scoped NNReal Classical

variable {k : Type} [Field k] (β : Valuation k ℝ≥0) {s : ℕ} (b : Fin s → k)

theorem w817094 (a c e : k) : β (a - e) ≤ max (β (a - c)) (β (c - e)) := by
  have h := β.map_add (a - c) (c - e)
  rwa [sub_add_sub_cancel] at h

theorem w686573 {a c e : k} (h : β (a - c) < β (c - e)) : β (a - e) = β (c - e) := by
  have h' := β.map_add_eq_of_lt_right h
  rwa [sub_add_sub_cancel] at h'

theorem w135200 {a c e : k} (h : β (c - e) < β (a - c)) : β (a - e) = β (a - c) := by
  have h' := β.map_add_eq_of_lt_left h
  rwa [sub_add_sub_cancel] at h'

theorem w531614 (hb : Function.Injective b) {i j : Fin s} (h : j ≠ i) : 0 < β (b i - b j) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
  exact fun e => h (hb e).symm

theorem w650134 (i : Fin s) : ∃ q : Fin s, (q < i ∨ (q = i ∧ ∀ j, ¬ j < i)) ∧
    (∀ j < i, β (b i - b q) ≤ β (b i - b j)) ∧
    (∀ j < i, β (b i - b j) = β (b i - b q) → q ≤ j) := by
  classical
  by_cases h : ∃ j, j < i
  · set S := Finset.univ.filter (· < i) with hS
    have w713276 : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [hS, hj]⟩
    obtain ⟨w271445, w810763, hj0⟩ := S.exists_min_image (fun j => β (b i - b j)) w713276
    set T := S.filter (fun j => ∀ j' ∈ S, β (b i - b j) ≤ β (b i - b j')) with hT
    have w172530 : T.Nonempty := ⟨w271445, Finset.mem_filter.2 ⟨w810763, hj0⟩⟩
    have hmem := Finset.mem_filter.1 (T.min'_mem w172530)
    refine ⟨T.min' w172530, ?_, ?_, ?_⟩
    · left
      simpa [hS] using hmem.1
    · intro j hj
      exact hmem.2 j (by simp [hS, hj])
    · intro j hj heq
      apply T.min'_le
      refine Finset.mem_filter.2 ⟨by simp [hS, hj], fun j' hj' => ?_⟩
      rw [heq]
      exact hmem.2 j' hj'
  · exact ⟨i, Or.inr ⟨rfl, fun j hj => h ⟨j, hj⟩⟩, fun j hj => (h ⟨j, hj⟩).elim,
      fun j hj _ => (h ⟨j, hj⟩).elim⟩

structure w269403 (p : Fin s → Fin s) : Prop where
  w740343 : ∀ i, p i < i ∨ (p i = i ∧ ∀ j, ¬ j < i)
  w305471 : ∀ i, ∀ j < i, β (b i - b (p i)) ≤ β (b i - b j)
  w562150 : ∀ i, ∀ j < i, β (b i - b j) = β (b i - b (p i)) → p i ≤ j

variable {β b} {p : Fin s → Fin s}

theorem w269403.w498814 (hp : w269403 β b p) (i : Fin s) : p i ≤ i := by
  rcases hp.w740343 i with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem w269403.w079933 (hp : w269403 β b p) {i : Fin s} (h : p i ≠ i) : p i < i :=
  lt_of_le_of_ne (hp.w498814 i) h

theorem w269403.v540313 (hp : w269403 β b p) {i l : Fin s} (h : β (b l - b i) < β (b i - b (p i))) :
    i ≤ l := by
  by_contra w382661
  have hli := not_le.1 w382661
  have h1 := hp.w305471 i l hli
  rw [β.map_sub_swap (b l) (b i)] at h
  exact absurd h1 (not_le.2 h)

theorem w269403.w105734 (hp : w269403 β b p) {i q : Fin s}
    (h : β (b i - b q) ≤ β (b i - b (p i))) : p i ≤ q := by
  rcases lt_or_ge q i with hq | hq
  · exact hp.w562150 i q hq (le_antisymm h (hp.w305471 i q hq))
  · exact (hp.w498814 i).trans hq

theorem w269403.v674953 (hp : w269403 β b p) {i l : Fin s} (w425870 : i ≠ l) (hl : p l < l) :
    β (b l - b i) < β (b i - b (p i)) ↔ β (b (p l) - b i) < β (b i - b (p i)) := by
  constructor
  · intro h
    have hi : i < l := lt_of_le_of_ne (hp.v540313 h) w425870
    have h1 : β (b (p l) - b l) < β (b i - b (p i)) := by
      rw [β.map_sub_swap]
      exact (hp.w305471 l i hi).trans_lt h
    exact (w817094 β _ (b l) _).trans_lt (max_lt h1 h)
  · intro h
    by_contra hn'
    have hn := not_lt.1 hn'
    have hi : i < l := (hp.v540313 h).trans_lt hl
    have he : β (b l - b (p l)) = β (b l - b i) := by
      refine w135200 β ?_
      rw [β.map_sub_swap]
      exact h.trans_le hn
    have w214820 : i = p l := le_antisymm (hp.v540313 h) (hp.w562150 l i hi he.symm)
    subst w214820
    have hpp : p (p l) ≠ p l := by
      intro e
      rw [e, sub_self, Valuation.map_zero] at h
      exact lt_irrefl _ h
    have hq : p (p l) < p l := hp.w079933 hpp
    have w329053 : p (p l) < l := hq.trans hl
    have hle : β (b l - b (p (p l))) ≤ β (b l - b (p l)) :=
      (w817094 β _ (b (p l)) _).trans (max_le le_rfl hn)
    have h3 := hp.w562150 l _ w329053 (le_antisymm hle (hp.w305471 l _ w329053))
    exact absurd h3 (not_le.2 hq)

theorem w269403.w791560 (hp : w269403 β b p) (hb : Function.Injective b) (u : Fin s → k)
    (z : Fin s) (hz : ∀ j, z ≤ j) (l : Fin s) :
    ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) = u l - u z := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  rcases hp.w740343 l with hl | ⟨hl, w159613⟩
  · have w181343 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) =
        insert l (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases w425870 : i = l
      · subst w425870
        refine iff_of_true ?_ (Or.inl rfl)
        rw [sub_self, Valuation.map_zero]
        exact w531614 β b hb hl.ne
      · rw [hp.v674953 w425870 hl]
        simp [w425870]
    have hnot : l ∉ (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => absurd (hp.v540313 h) (not_le.2 hl)
    rw [w181343, Finset.sum_insert hnot, ih (p l) hl]
    ring
  · have hz' : z = l := le_antisymm (hz l) (not_lt.1 (w159613 z))
    have h0 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases (hp.v540313 h).lt_or_eq with h' | h'
      · exact w159613 i h'
      · subst h'
        rw [hl, sub_self, Valuation.map_zero] at h
        exact lt_irrefl _ h
    rw [h0, Finset.sum_empty, hz', sub_self]

theorem w269403.v017624 (hp : w269403 β b p) (hb : Function.Injective b) (u r : Fin s → k)
    (hr : ∑ i, r i = 0) :
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp
  have hz : ∀ j : Fin s, (⟨0, hs⟩ : Fin s) ≤ j := fun j => Fin.mk_le_of_le_val (Nat.zero_le _)
  calc ∑ i, u i * r i = ∑ l, r l * (u l - u ⟨0, hs⟩) := by
        have h1 : (∑ l, r l * (u l - u ⟨0, hs⟩)) = ∑ l, u l * r l - u ⟨0, hs⟩ * ∑ l, r l := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [h1, hr, mul_zero, sub_zero]
    _ = ∑ l, r l * ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) := by
        exact Finset.sum_congr rfl fun l _ => by rw [hp.w791560 hb u _ hz l]
    _ = _ := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

theorem w269403.v881810 (hp : w269403 β b p) (hb : Function.Injective b) {i l : Fin s} (hi : p i ≠ i)
    (hl : β (b l - b (p i)) = β (b i - b (p i))) :
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j := by
  have w579870 : 0 < β (b i - b (p i)) := w531614 β b hb hi
  have w604852 : l ∈ Finset.univ.filter fun j => β (b l - b j) < β (b i - b (p i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self, Valuation.map_zero]
    exact w579870
  obtain ⟨j, w702251, w210225⟩ : ∃ j ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))),
      ∀ j' ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))), j ≤ j' :=
    ⟨_, Finset.min'_mem _ ⟨l, w604852⟩, fun j' h => Finset.min'_le _ j' h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at w702251 w210225
  have hjl : β (b j - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hjm : β (b j - b (p i)) = β (b i - b (p i)) :=
    (w686573 β (hjl.trans_eq hl.symm)).trans hl
  have w759487 : β (b i - b j) ≤ β (b i - b (p i)) :=
    (w817094 β _ (b (p i)) _).trans (max_le le_rfl (by rw [β.map_sub_swap, hjm]))
  have w717114 : j ≠ p i := by
    intro e
    rw [e, hl] at w702251
    exact lt_irrefl _ w702251
  have w242643 : p i < j := lt_of_le_of_ne (hp.w105734 w759487) (Ne.symm w717114)
  have w965006 : ∀ j' < j, β (b i - b (p i)) ≤ β (b j - b j') := by
    intro j' hj'
    have h1 : β (b i - b (p i)) ≤ β (b l - b j') :=
      not_lt.1 fun h => absurd (w210225 j' h) (not_le.2 hj')
    rw [w686573 β (hjl.trans_le h1)]
    exact h1
  have hpj : p j < j := by
    rcases hp.w740343 j with h | ⟨_, h⟩
    · exact h
    · exact absurd w242643 (h _)
  have hdj : β (b j - b (p j)) = β (b i - b (p i)) :=
    le_antisymm (hjm ▸ hp.w305471 j _ w242643) (w965006 _ hpj)
  have w447950 : p j = p i := by
    refine le_antisymm (hp.w562150 j _ w242643 (hjm.trans hdj.symm)) (hp.w105734 ?_)
    exact (w817094 β _ (b j) _).trans (max_le w759487 hdj.le)
  refine ⟨j, w447950, hjm, w702251, fun j' w694171 hj' => ?_⟩
  have w533948 : β (b j' - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have w695430 : β (b j' - b (p i)) = β (b i - b (p i)) :=
    (w686573 β (w533948.trans_eq hl.symm)).trans hl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have h1 := hp.w305471 j' j h
    rw [w694171, w695430] at h1
    have h2 : β (b j' - b j) < β (b i - b (p i)) :=
      (w817094 β _ (b l) _).trans_lt (max_lt w533948 w702251)
    exact absurd h1 (not_le.2 h2)
  · exact h.symm
  · exact absurd (w210225 j' hj') (not_le.2 h)

end w439130.w893729.Val.w162856

namespace w439130.w893729.Val

theorem w069099 : w466282 := by
  unfold w466282 w703013
  intro k _ β s b hb
  choose p hA hB hC using w162856.w650134 β b
  have hp : w162856.w269403 β b p := ⟨hA, hB, hC⟩
  exact ⟨p, fun u r hr => hp.v017624 hb u r hr, fun i hi l hl => hp.v881810 hb hi hl⟩

end w439130.w893729.Val
