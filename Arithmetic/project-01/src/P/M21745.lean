import P.M43795
set_option autoImplicit false

namespace w456828.B.w472507
open MvPolynomial w901613 w439130.V.w618655
open Fintype (card)

theorem v081207 : w250134 := fun G _ l F ι _ _ _ c k₀ w456038 => by
  classical
  have w097175 : Monotone fun n => G^[n] k₀ := monotone_nat_of_le_succ fun n => (l _).trans_eq (Function.iterate_succ_apply' ..).symm
  obtain ⟨S, s, m⟩ := (Finset.univ.filter fun S : Finset ι => ¬ w536890 (G^[card ι + 1 - S.card] k₀) fun t : S => c t).exists_max_image
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun ⟨H, a, _, z⟩ => a (by
      rw [eq_C_of_isEmpty H] at z ⊢
      simpa using z)⟩⟩
  have n := (Finset.mem_filter.1 s).2
  rw [Nat.succ_sub S.card_le_univ, Function.iterate_succ_apply'] at n
  refine ⟨_, S, w097175 (Nat.zero_le _), w097175 (Nat.sub_le ..), n, fun i => ?_⟩
  by_cases h : i ∈ S
  · refine ⟨X none - X (some ⟨i, h⟩), sub_ne_zero.2 (X_injective.ne nofun), (w283160 _ Unit 1 _ _ 0).1 (w456038.trans (w097175 (Nat.zero_le _)))
      ⟨(totalDegree_sub _ _).trans (by simp), (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans ?_⟩, by simp⟩
    · simp only [coeff_sub, X, coeff_monomial]
      split_ifs <;> simp
    · simpa using (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (by simp [support_X]) : _ ≤ 2)
  have := not_not.1 fun z => (m (insert i S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)).not_gt (by simp [h])
  rw [Finset.card_insert_of_notMem h, Nat.add_sub_add_right] at this
  have e : ∀ x : (insert i S : Finset ι), (if h : x.1 ∈ S then some (⟨x, h⟩ : S) else none).elim i Subtype.val = x := fun x => by
    split_ifs with o
    exacts [rfl, ((Finset.mem_insert.1 x.2).resolve_right o).symm]
  refine w876644 (σ := (insert i S : Finset ι)) (fun x => if h : x.1 ∈ S then some ⟨x, h⟩ else none) (fun x y q => Subtype.ext ((e x).symm.trans
    ((congrArg (fun o : Option S => o.elim i Subtype.val) q).trans (e y)))) (fun x => ?_) this
  split_ifs with o
  exacts [rfl, congrArg c ((Finset.mem_insert.1 x.2).resolve_right o).symm]

end w456828.B.w472507
