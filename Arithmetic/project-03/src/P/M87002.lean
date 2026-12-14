module
public import P.M07842

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w046419

variable {L K : Type} [CommRing L] [CommRing K] [Algebra L K]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem w270427 {g : ℕ} (α : Fin (g + 1) →₀ ℕ) : α.degree = α 0 + α.tail.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp [Finsupp.tail_apply]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem w610816 {g : ℕ} {t : Fin g →₀ ℕ} (ht : t.degree = 1) :
    ∃ j, t = Finsupp.single j 1 := by
  have w846707 : t ≠ 0 := by
    rintro rfl
    simp at ht
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
    by_contra! h
    exact w846707 (Finsupp.ext h)
  have hle : t j ≤ 1 := by
    rw [← ht, Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have w240005 : Finsupp.single j 1 ≤ t := by
    intro i
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · exact Nat.zero_le _
  have w795580 : (t - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree (add_tsub_cancel_of_le w240005)
    rw [map_add, Finsupp.degree_single, ht] at this
    omega
  refine ⟨j, ?_⟩
  rw [← add_tsub_cancel_of_le w240005, (Finsupp.degree_eq_zero_iff _).1 w795580, add_zero]

theorem w860315 {g : ℕ} (D : Fin g → Derivation L K K) : w811338 D 0 = 1 := by
  simp [w811338]

theorem w878338 (R : Subring K) (D : Derivation L K K) (hD : ∀ r ∈ R, D r ∈ R) (n : ℕ) :
    ∀ r ∈ R, ((D : K →ₗ[L] K) ^ n) r ∈ R := by
  induction n with
  | zero => intro r hr; simpa using hr
  | succ n ih =>
    intro r hr
    rw [pow_succ', Module.End.mul_apply]
    exact hD _ (ih r hr)

theorem w297423 (R : Subring K) {g : ℕ} (D : Fin g → Derivation L K K)
    (hD : ∀ j, ∀ r ∈ R, D j r ∈ R) (α : Fin g →₀ ℕ) : ∀ r ∈ R, w811338 D α r ∈ R := by
  induction g with
  | zero =>
    intro r hr
    have : α = 0 := Subsingleton.elim _ _
    rw [this, w860315]
    exact hr
  | succ g ih =>
    intro r hr
    rw [w807927, Module.End.mul_apply]
    exact w878338 R (D 0) (hD 0) _ _ (ih (fun i => D i.succ) (fun j => hD j.succ) α.tail r hr)

theorem w611518 (D : Derivation L K K) {x : K} (hx : D x = 0) {n : ℕ} (hn : n ≠ 0) :
    ((D : K →ₗ[L] K) ^ n) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, Module.End.mul_apply, Derivation.coeFn_coe, hx, map_zero]

theorem w872556 {g : ℕ} (D : Fin g → Derivation L K K) {x : K} (hx : ∀ j, D j x = 0)
    {α : Fin g →₀ ℕ} (hα : α ≠ 0) : w811338 D α x = 0 := by
  induction g with
  | zero => exact absurd (Subsingleton.elim α 0) hα
  | succ g ih =>
    rw [w807927, Module.End.mul_apply]
    by_cases ht : α.tail = 0
    · rw [ht, w860315, Module.End.one_apply]
      refine w611518 _ (hx 0) fun h0 => hα ?_
      rw [← Finsupp.cons_tail α, h0, ht, Finsupp.cons_zero_zero]
    · rw [ih (fun i => D i.succ) (fun j => hx j.succ) ht, map_zero]

theorem w767926 {g : ℕ} (D : Fin g → Derivation L K K) (x : K) (j : Fin g) :
    w811338 D (Finsupp.single j 1) x = D j x := by
  induction g with
  | zero => exact j.elim0
  | succ g ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [← Finsupp.cons_zero_eq_single_zero, w807927, Finsupp.cons_zero, Finsupp.tail_cons,
        w860315, Module.End.mul_apply, Module.End.one_apply, pow_one, Derivation.coeFn_coe]
    · rw [← Finsupp.cons_zero_single_eq_single_succ, w807927, Finsupp.cons_zero, Finsupp.tail_cons,
        pow_zero, one_mul, ih (fun i => D i.succ) j']

theorem w821419 {g : ℕ} (D : Fin g → Derivation L K K) {x : K}
    (hx : ∀ j k, D k (D j x) = 0) {α : Fin g →₀ ℕ} (hα : 2 ≤ α.degree) : w811338 D α x = 0 := by
  induction g with
  | zero =>
    rw [Subsingleton.elim α 0] at hα
    simp at hα
  | succ g ih =>
    rw [w807927, Module.End.mul_apply]
    rw [w270427] at hα
    rcases Nat.lt_or_ge α.tail.degree 2 with h | h
    · interval_cases htd : α.tail.degree
      · rw [(Finsupp.degree_eq_zero_iff _).1 htd, w860315, Module.End.one_apply]
        obtain ⟨m, hm⟩ : ∃ m, α 0 = m + 1 := ⟨α 0 - 1, by omega⟩
        rw [hm, pow_succ, Module.End.mul_apply]
        exact w611518 _ (hx 0 0) (by omega)
      · obtain ⟨j, hj⟩ := w610816 htd
        rw [hj, w767926]
        exact w611518 _ (hx j.succ 0) (by omega)
    · rw [ih (fun i => D i.succ) (fun j k => hx j.succ k.succ) h, map_zero]

end w439130.w611278.w681870.w046419
