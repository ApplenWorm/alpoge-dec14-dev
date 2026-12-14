import P.M94889

namespace w439130.w705092.w494574.w459383
open w439130.w705092.Order w439130.w705092.v256363

section
variable {d : ℕ}

private def v517075 (p q : Fin d) (k : ℕ) : List (Fin d) := (List.replicate k [p, q]).flatten

private lemma w944248 {p q : Fin d} (h : p ≠ q) (k : ℕ) :
    v035323 (v517075 p q k) ∧ v035323 (q :: v517075 p q k) := by
  induction k with
  | zero => exact ⟨List.IsChain.nil, List.IsChain.singleton _⟩
  | succ k ih =>
    have hs : v517075 p q (k + 1) = p :: q :: v517075 p q k := by
      simp [v517075, List.replicate_succ]
    have h1 : v035323 (p :: q :: v517075 p q k) := List.IsChain.cons_cons h ih.2
    rw [hs]
    exact ⟨h1, List.IsChain.cons_cons (Ne.symm h) h1⟩

private lemma w281519 (p q : Fin d) (k : ℕ) :
    v333374 (v517075 p q k) = (gen p * gen q) ^ k := by
  induction k with
  | zero => simp [v517075, v333374]
  | succ k ih =>
    rw [pow_succ', ← ih]
    simp [v517075, v333374, List.replicate_succ, mul_assoc]

private lemma w849064 (w581550 : v092584) {p q : Fin d} (h : p ≠ q) :
    ¬IsOfFinOrder (gen p * gen q) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, w578897⟩
  have hl := (w581550 d 1).unique ⟨(w944248 h k).1, (w281519 p q k).trans w578897⟩
    ⟨List.IsChain.nil, by simp [v333374]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [v517075, List.replicate_succ] at hl

end

theorem w169618 : w948259 := by
  intro w395860 d V _ _ ε S v p hp q hq hpq hεp w354415 w005232
  have W := w395860.w631696 d V ε v
  have hgen : ∀ i, ε i = s(v, v) → v380217 ε v (gen i) = v ∧ v809484 ε v (gen i) = gen i := by
    intro i hi
    rw [(W.2.2.2.1 i).1, (W.2.2.2.1 i).2, hi]
    simp [v256363.v388146]
  set x : Order.v895175 (d + 2) := gen p * gen q with hx
  have hxv : v380217 ε v x = v ∧ v809484 ε v x = x := by
    rw [hx, ((W.2.2.2.2 (gen p)).1 (gen q)).1, ((W.2.2.2.2 (gen p)).1 (gen q)).2, (hgen p hεp).1,
      (hgen p hεp).2, (hgen q w354415).1, (hgen q w354415).2]
    exact ⟨rfl, rfl⟩
  have w462571 : ∀ k : ℕ, v380217 ε v (x ^ k) = v ∧ v809484 ε v (x ^ k) = x ^ k := by
    intro k
    induction k with
    | zero => simp [W.2.1, W.2.2.1]
    | succ k ih =>
      rw [pow_succ, ((W.2.2.2.2 (x ^ k)).1 x).1, ((W.2.2.2.2 (x ^ k)).1 x).2, ih.1, ih.2, hxv.1, hxv.2]
      exact ⟨rfl, rfl⟩
  have hxS : x ∈ v121055 S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, hp, rfl⟩) (Subgroup.subset_closure ⟨q, hq, rfl⟩)
  obtain ⟨N, hN, hN1⟩ := w005232
  have w606045 : v380217 ε v (v394181 S ^ N) = v := by
    rw [← (W.2.2.2.2 (v394181 S ^ N)).2.1, hN1, W.2.1]
  set f : ℤ → Order.v895175 (d + 2) := fun n => v809484 ε v (v394181 S ^ n) with hf
  have hper : Function.Periodic f N := by
    intro n
    simp only [hf]
    rw [add_comm n, zpow_add, zpow_natCast, ((W.2.2.2.2 (v394181 S ^ N)).1 _).2, hN1, w606045, one_mul]
  have hsub : Set.range (fun k : ℕ => x ^ k) ⊆ f '' Set.Ico 0 N := by
    rintro _ ⟨k, rfl⟩
    have hoff : ¬w932892 ε S v (x ^ k) := fun hoff =>
      ((w395860.chain d V ε S v).2 (x ^ k) (Subgroup.pow_mem _ hxS k) hoff).1 ⟨N, hN, hN1⟩
    simp only [w932892, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    obtain ⟨m, hm, hfm⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hN) n
    exact ⟨m, hm, by rw [← hfm, hf]; simp only; rw [← hn, (w462571 k).2]⟩
  have hinj : Function.Injective fun k : ℕ => x ^ k :=
    injective_pow_iff_not_isOfFinOrder.2 (w849064 w395860.normalForm hpq)
  exact Set.infinite_range_of_injective hinj (((Set.finite_Ico 0 (N : ℤ)).image f).subset hsub)

end w439130.w705092.w494574.w459383
