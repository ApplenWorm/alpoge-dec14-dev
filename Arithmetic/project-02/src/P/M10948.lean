import P.M58765

noncomputable section

namespace w439130.w618655.w201844

open V.w052580 w824234 Encodable

variable {α : Type} [Primcodable α]

@[reducible] def w767388 (E : α → List v107705) (a : α) (c : v692232) : Prop :=
  (∀ p ∈ c.1, ∀ z, ¬w839332 E (a, p) z) ∧ (∀ o ∈ c.2, ∀ x, ¬(w231743 o x ∧ v922859 (E a) x)) ∧
    ∀ x, ¬((∀ p ∈ c.1, ¬w231743 (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ c.2, ¬w231743 o x)

@[reducible] def v233583 : w293591 ⊕ v426013 → v426013 := Sum.elim (fun p => (p.1, p.2.2.2.1)) id

@[reducible] def v225906 (E : α → List v107705) (a : α) : w293591 ⊕ v426013 → Prop :=
  Sum.elim (fun p => ∀ z, ¬w839332 E (a, p) z) fun o => ∀ x, ¬(w231743 o x ∧ v922859 (E a) x)

theorem w607992 (T : v483322) {E : α → List v107705} (hE : Computable E) :
    REPred fun b : α × v692232 => w767388 E b.1 b.2 := by
  have hB := (T.empty _ _ (w057398 T hE)).1
  have w965514 : v750849 fun (a : α) x => v922859 (E a) x := ⟨E, hE, fun a x => Iff.rfl⟩
  have w699123 : v750849 fun (q : α × v426013) x => w231743 q.2 x ∧ v922859 (E q.1) x :=
    T.w773799.and (T.w773799.comp (w273251 T).1 Computable.snd Computable.snd)
      (T.w773799.comp w965514 Computable.fst Computable.snd)
  have hO := (T.empty _ _ w699123).1
  have w280082 : v750849 fun (q : (α × v692232) × w293591) x => ¬w231743 (q.2.1, q.2.2.2.2.1) x :=
    T.w773799.comp (w273251 T).2 ((w868460.comp Computable.snd).pair (w587610.comp Computable.snd))
      Computable.snd
  have hNO : v750849 fun (q : (α × v692232) × v426013) x => ¬w231743 q.2 x :=
    T.w773799.comp (w273251 T).2 Computable.snd Computable.snd
  have w146159 : v750849 fun (b : α × v692232) x =>
      (∀ p ∈ b.2.1, ¬w231743 (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ b.2.2, ¬w231743 o x :=
    T.w773799.and (T.w773799.all w280082 (Computable.fst.comp Computable.snd))
      (T.w773799.all hNO (Computable.snd.comp Computable.snd))
  have hC := (T.empty _ _ w146159).1
  refine (T.enum.and
    (T.enum.all (P := fun bp : (α × v692232) × w293591 => ∀ z, ¬w839332 E (bp.1.1, bp.2) z)
      (T.enum.comp hB ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.fst.comp Computable.snd))
    (T.enum.and
      (T.enum.all (P := fun w517334 : (α × v692232) × v426013 => ∀ x, ¬(w231743 w517334.2 x ∧ v922859 (E w517334.1.1) x))
        (T.enum.comp hO ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.snd.comp Computable.snd)) hC)).of_eq fun b => Iff.rfl

omit [Primcodable α] in
theorem w480504 (T : v483322) (hK : v706319) (w106401 : w707785) (w385405 : w333016) (E : α → List v107705)
    (a : α) : ∃ c, w767388 E a c := by
  classical
  obtain ⟨G, -, hG⟩ := (w273251 T).2
  have hcov : ∀ x, ∃ s, v225906 E a s ∧ w231743 (v233583 s) x := by
    intro x
    by_cases hx : v922859 (E a) x
    · obtain ⟨A, w', r, d, n, hA, hd, w114966⟩ := w385405 (E a) x hx
      refine ⟨Sum.inl (A, w', r, d, n), ?_, And.intro hA hd⟩
      rintro z ⟨⟨hA', hd'⟩, w432456, c, hc, w713276⟩
      apply w713276
      have := w114966 (fun i => z (i + 1)) hA' hd' (z 0) w432456 c hc
      rwa [w158991] at this
    · obtain ⟨A, d, hA, hd, hout⟩ := w106401 (E a) x hx
      exact ⟨Sum.inr (A, d), fun x' h => hout x' h.1.1 h.1.2 h.2, And.intro hA hd⟩
  let E' : ℕ → List v107705 := fun i =>
    (decode (α := w293591 ⊕ v426013) i).elim [] fun s => if v225906 E a s then G (v233583 s) else []
  have triv : ∀ x, v922859 [] x := fun x => ⟨x, by simp⟩
  have w798969 : ∀ s, v225906 E a s → E' (encode s) = G (v233583 s) := fun s hs => by
    show Option.elim (decode (α := w293591 ⊕ v426013) (encode s)) [] _ = _
    rw [encodek]
    exact ite_eq_left hs
  have w203645 : ∀ i x, ¬v922859 (E' i) x →
      ∃ s, decode (α := w293591 ⊕ v426013) i = some s ∧ v225906 E a s ∧ w231743 (v233583 s) x := by
    intro i x h
    cases hd : decode (α := w293591 ⊕ v426013) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := w293591 ⊕ v426013) i) [] _ = _
        rw [hd]
        rfl
      exact (h (e ▸ triv x)).elim
    | some s =>
      by_cases hs : v225906 E a s
      · refine ⟨s, rfl, hs, ?_⟩
        have e : E' i = G (v233583 s) := by
          show Option.elim (decode (α := w293591 ⊕ v426013) i) [] _ = _
          rw [hd]
          exact ite_eq_left hs
        by_contra hn
        exact h (e ▸ (hG _ x).1 hn)
      · have e : E' i = [] := by
          show Option.elim (decode (α := w293591 ⊕ v426013) i) [] _ = _
          rw [hd]
          exact ite_eq_right hs
        exact (h (e ▸ triv x)).elim
  have hfin : ∃ N, ∀ x, ∃ i ≤ N, ¬v922859 (E' i) x := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK E' h
    obtain ⟨s, hs, hxs⟩ := hcov x
    have := hx (encode s)
    rw [w798969 s hs] at this
    exact (hG _ x).2 this hxs
  obtain ⟨N, hN⟩ := hfin
  let L : List (w293591 ⊕ v426013) :=
    ((List.range (N + 1)).filterMap fun i => decode (α := w293591 ⊕ v426013) i).filter fun s => decide (v225906 E a s)
  have hL : ∀ s ∈ L, v225906 E a s := fun s hs => of_decide_eq_true (List.mem_filter.1 hs).2
  refine ⟨(L.filterMap Sum.getLeft?, L.filterMap Sum.getRight?), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 hp
    cases s with
    | inl p' => cases hs; exact hL _ hsL
    | inr o => cases hs
  · intro o ho
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 ho
    cases s with
    | inl p => cases hs
    | inr o' => cases hs; exact hL _ hsL
  · rintro x ⟨h1, h2⟩
    obtain ⟨i, hi, w800729⟩ := hN x
    obtain ⟨s, hd, hs, w660186⟩ := w203645 i x w800729
    have hsL : s ∈ L := List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), hd⟩, decide_eq_true hs⟩
    cases s with
    | inl p => exact h1 p (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) w660186
    | inr o => exact h2 o (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) w660186

end w439130.w618655.w201844
