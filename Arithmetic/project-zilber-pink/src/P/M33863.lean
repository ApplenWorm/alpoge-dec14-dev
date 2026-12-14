module
public import P.M04735
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

private theorem w434228 {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private theorem w646080 (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have w728137 : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) w728137
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by
    exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem w301520 (ω : v052466) {N : Finset ℤ} {s : ℤ} {Hn : ℝ} (w691000 : 1 ≤ Hn)
    (hN : ∀ v ∈ N, |(v : ℝ)| ≤ Hn) (hs : s ∉ N) (w944985 : |(s : ℝ)| ≤ Hn) :
    ω.w953472 (((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ) fun P =>
      Set.InjOn (fun v : ℤ => (v : ZMod (P : ℕ))) (insert s N : Finset ℤ) := by
  classical
  set M : Finset ℤ := insert s N with hM
  have hMb : ∀ v ∈ M, |(v : ℝ)| ≤ Hn := by
    intro v w573381
    rw [hM, Finset.mem_insert] at w573381
    rcases w573381 with rfl | w573381
    exacts [w944985, hN v w573381]
  have w154768 : (M.card : ℝ) = N.card + 1 := by
    rw [hM, Finset.card_insert_of_notMem hs]
    push_cast
    ring
  let w757149 : ℤ × ℤ → Finset Nat.Primes := fun p => ω.S.filter fun P => (P : ℕ) ∣ (p.1 - p.2).natAbs
  have w286148 : ∀ p ∈ M.offDiag, ∑ P ∈ w757149 p, ω.w P ≤ Real.log (2 * Hn) / ω.Λ := by
    intro p hp
    obtain ⟨h1, h2, w713276⟩ := Finset.mem_offDiag.1 hp
    have hm : (p.1 - p.2).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact sub_ne_zero.2 w713276
    have w944736 : (((p.1 - p.2).natAbs : ℕ) : ℝ) ≤ 2 * Hn := by
      rw [Nat.cast_natAbs]
      push_cast
      have := abs_sub (p.1 : ℝ) (p.2 : ℝ)
      have := hMb _ h1
      have := hMb _ h2
      linarith
    have w463900 := w646080 (w757149 p) hm fun P hP => (Finset.mem_filter.1 hP).2
    calc ∑ P ∈ w757149 p, ω.w P ≤ ∑ P ∈ w757149 p, Real.log (P : ℕ) / ω.Λ :=
          Finset.sum_le_sum fun P hP => ω.w719171 P (Finset.mem_filter.1 hP).1
      _ = (∑ P ∈ w757149 p, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
      _ ≤ Real.log (2 * Hn) / ω.Λ := by
          apply div_le_div_of_nonneg_right _ ω.w077387.le
          refine w463900.trans (Real.log_le_log ?_ w944736)
          exact_mod_cast Nat.pos_of_ne_zero hm
  have hcard : (M.offDiag.card : ℝ) ≤ ((N.card : ℝ) + 1) ^ 2 := by
    rw [← w154768, sq]
    exact_mod_cast (Finset.offDiag_card M).le.trans (Nat.sub_le _ _)
  have hL : 0 ≤ Real.log (2 * Hn) / ω.Λ :=
    div_nonneg (Real.log_nonneg (by linarith)) ω.w077387.le
  unfold v052466.w953472
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := M.offDiag.biUnion w757149) ?_
    fun P _ _ => ω.nonneg P) ?_
  · intro P hP
    simp only [Finset.mem_filter, Set.InjOn, not_forall] at hP
    obtain ⟨w572634, a, ha, b, hb, hab, w713276⟩ := hP
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, w713276⟩, Finset.mem_filter.2 ⟨w572634, ?_⟩⟩
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub b a (P : ℕ)).1 hab.symm
    exact Int.natCast_dvd.1 h
  · calc ∑ P ∈ M.offDiag.biUnion w757149, ω.w P ≤ ∑ p ∈ M.offDiag, ∑ P ∈ w757149 p, ω.w P :=
          w434228 _ _ _ ω.nonneg
      _ ≤ ∑ p ∈ M.offDiag, Real.log (2 * Hn) / ω.Λ := Finset.sum_le_sum w286148
      _ = (M.offDiag.card : ℝ) * (Real.log (2 * Hn) / ω.Λ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N.card : ℝ) + 1) ^ 2 * (Real.log (2 * Hn) / ω.Λ) := mul_le_mul_of_nonneg_right hcard hL
      _ = ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ := by ring

end w883580
