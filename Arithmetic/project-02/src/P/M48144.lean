import P.M72197
import P.M34835
import P.M06300

open Equiv Equiv.Perm Function

namespace w439130.w705092.v256363
open _root_.w439130.w705092.Order w439130.w705092.v256363.w438592.w031371.w512073
  w439130.w705092.v256363.w438592.w031371.w032952

section Walk
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : w014962) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem w784523 (v : V) (g h : Order.v895175 (d + 2)) : v380217 ε v (g * h) = v380217 ε (v380217 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem w033457 (v : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε v (g * h) = v809484 ε v g * v809484 ε (v380217 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem w413248 (v : V) : v380217 ε v 1 = v := (hW d V ε v).2.1

private theorem w240869 (v : V) : v809484 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem w788426 (v : V) (i : Fin (d + 2)) : v380217 ε v (gen i) = v388146 (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem w800310 (v : V) (i : Fin (d + 2)) : v809484 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private noncomputable def w075462 (g : Order.v895175 (d + 2)) : Perm V where
  toFun v := v380217 ε v g
  invFun v := v380217 ε v g⁻¹
  left_inv v := by
    change v380217 ε (v380217 ε v g) g⁻¹ = v
    rw [← w784523 hW, mul_inv_cancel, w413248 hW]
  right_inv v := by
    change v380217 ε (v380217 ε v g⁻¹) g = v
    rw [← w784523 hW, inv_mul_cancel, w413248 hW]

private theorem w476385 (g : Order.v895175 (d + 2)) (v : V) : w075462 hW ε g v = v380217 ε v g := rfl

private theorem w463862 (S : Finset (Fin (d + 2))) (ρ : V → Order.v895175 (d + 2))
    (hρ : ∀ i ∈ S, ∀ v, v809484 ε v (gen i) = (ρ v)⁻¹ * ρ (v380217 ε v (gen i))) :
    ∀ g ∈ v121055 S, ∀ v, v809484 ε v g = (ρ v)⁻¹ * ρ (v380217 ε v g) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hρ i hi
  | one => intro v; rw [w240869 hW, w413248 hW, inv_mul_cancel]
  | mul x y _ _ hx hy => intro v; rw [w033457 hW, w784523 hW, hx, hy]; group
  | inv x _ hx =>
    intro v
    have h1 : v380217 ε (v380217 ε v x⁻¹) x = v := by rw [← w784523 hW, inv_mul_cancel, w413248 hW]
    have h2 := w033457 hW ε v x⁻¹ x
    rw [inv_mul_cancel, w240869 hW, hx, h1] at h2
    rw [eq_inv_of_mul_eq_one_left h2.symm]
    group

end Walk

private theorem w196855 {n : ℕ} (i : Fin n) : (gen i : Order.v895175 n) * gen i = 1 :=
  PresentedGroup.one_of_mem (x := FreeGroup.of i * FreeGroup.of i) ⟨i, rfl⟩

private theorem w420163 {n : ℕ} (i : Fin n) : (gen i : Order.v895175 n)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (w196855 i)

private theorem w383201 {V : Type} [DecidableEq V] (x y : V) : v388146 s(x, y) = swap x y := rfl

private theorem w881777 {n : ℕ} (S : Finset (Fin n)) : v394181 S ∈ v121055 S := by
  unfold v394181 v333374 v121055
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

private theorem w302452 {n : ℕ} : v394181 (∅ : Finset (Fin n)) = 1 := by
  simp [v394181, v333374]

private theorem w716962 {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (h : ∀ x ∈ S, x < a) :
    v394181 (insert a S) = v394181 S * gen a := by
  have hs : ∀ P : Finset (Fin n), ((List.finRange n).filter (· ∈ P)).Pairwise (· < ·) :=
    fun P => (List.pairwise_lt_finRange n).filter _
  have hl : (List.finRange n).filter (· ∈ insert a S) = (List.finRange n).filter (· ∈ S) ++ [a] := by
    symm
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
      ?_ (hs _) ?_
    · rw [List.pairwise_append]
      refine ⟨hs S, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      simp only [List.mem_singleton] at hy
      exact hy ▸ h x hx
    · rw [List.perm_ext_iff_of_nodup _ ((hs _).imp ne_of_lt)]
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          List.mem_append, List.mem_singleton]
        tauto
      · refine List.Pairwise.imp ne_of_lt ?_
        rw [List.pairwise_append]
        refine ⟨hs S, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        simp only [List.mem_singleton] at hy
        exact hy ▸ h x hx
  simp only [v394181, hl, v333374, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

section Induction
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : w014962) (ε : Fin (d + 2) → Sym2 V)

private def w767388 (S : Finset (Fin (d + 2))) : Prop :=
  (∃ ρ : V → Order.v895175 (d + 2), ∀ i ∈ S, ∀ v, v809484 ε v (gen i) = (ρ v)⁻¹ * ρ (v380217 ε v (gen i))) ∧
    ∀ i ∈ S, ∀ v, (w075462 hW ε (v394181 S)).SameCycle v (v380217 ε v (gen i))

private theorem w938402 (S : Finset (Fin (d + 2))) : w639045 ε S = w837181 (w075462 hW ε (v394181 S)) := by
  unfold w639045
  exact w416935 (w075462 hW ε (v394181 S))

private theorem w711820 (a : Fin (d + 2)) (S : Finset (Fin (d + 2))) (h : ∀ x ∈ S, x < a) (x y : V)
    (hxy : ε a = s(x, y)) : w075462 hW ε (v394181 (insert a S)) = swap x y * w075462 hW ε (v394181 S) := by
  ext v
  rw [Perm.mul_apply, w476385, w476385, w716962 a S h, w784523 hW, w788426 hW, hxy,
    w383201]

private theorem w462295 (S : Finset (Fin (d + 2))) (hG : w767388 hW ε S) (v : V) : v556251 ε S v := by
  obtain ⟨ρ, hρ⟩ := hG.1
  refine ⟨(Fintype.card V).factorial, Nat.factorial_pos _, ?_⟩
  have hc : v394181 S ^ (Fintype.card V).factorial ∈ v121055 S := Subgroup.pow_mem _ (w881777 S) _
  rw [w463862 hW ε S ρ hρ _ hc v, ((hW d V ε v).2.2.2.2 (v394181 S)).2.2.2.2.1, inv_mul_cancel]

private theorem w381735 (hε : ∀ i, ¬(ε i).IsDiag) (S : Finset (Fin (d + 2))) :
    Fintype.card V ≤ S.card + w639045 ε S ∧ (S.card + w639045 ε S = Fintype.card V → w767388 hW ε S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h1 : w075462 hW ε (v394181 ∅) = 1 := by
      ext v
      rw [w476385, w302452, w413248 hW, Perm.one_apply]
    rw [w938402 hW, h1, w604893]
    exact ⟨by simp, fun _ => ⟨⟨1, by simp⟩, by simp⟩⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ε a)
    have hxy' : ε a = s(x, y) := hxy.symm
    have w713276 : x ≠ y := by
      have := hε a
      rw [hxy', Sym2.mk_isDiag_iff] at this
      exact this
    have hP := w711820 hW ε a S ha x y hxy'
    rw [Finset.card_insert_of_notMem haS, w938402 hW, hP]
    rw [w938402 hW] at ih
    set τ := w075462 hW ε (v394181 S) with hτ
    by_cases h : τ.SameCycle x y
    · have h2 := w451050 (w460313 w713276 h)
      rw [swap_mul_self_mul] at h2
      refine ⟨by omega, fun h3 => ?_⟩
      omega
    · have h2 := w451050 h
      refine ⟨by omega, fun h3 => ?_⟩
      obtain ⟨⟨ρ, hρ⟩, hcomp⟩ := ih.2 (by omega)
      have hyx : ¬τ.SameCycle y x := fun h' => h h'.symm
      have hgen : ∀ v, v380217 ε v (gen a) = swap x y v := fun v => by rw [w788426 hW, hxy', w383201]
      refine ⟨⟨fun w => if τ.SameCycle y w then ρ x * gen a * (ρ y)⁻¹ * ρ w else ρ w, ?_⟩, ?_⟩
      · intro i hi v
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [w800310 hW, hgen, hxy']
          beta_reduce
          by_cases hvx : v = x
          · subst hvx
            simp [swap_apply_left, hyx, SameCycle.refl]
          by_cases hvy : v = y
          · subst hvy
            simp [swap_apply_right, hyx, SameCycle.refl, w420163]
          · have w573381 : v ∉ s(x, y) := by simp [hvx, hvy]
            rw [swap_apply_of_ne_of_ne hvx    hvy, ite_eq_right w573381, inv_mul_cancel]
        · have hc := hcomp i hi v
          have hiff : τ.SameCycle y v ↔ τ.SameCycle y (v380217 ε v (gen i)) :=
            ⟨fun h' => h'.trans hc, fun h' => h'.trans hc.symm⟩
          rw [hρ i hi v]
          beta_reduce
          by_cases hyv : τ.SameCycle y v
          · rw [ite_eq_left hyv, ite_eq_left (hiff.1 hyv)]
            group
          · rw [ite_eq_right hyv, ite_eq_right (fun h' => hyv (hiff.2 h'))]
      · intro i hi v
        rw [hP]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hgen]
          by_cases hvx : v = x
          · subst hvx
            rw [swap_apply_left]
            exact w166938 h
          by_cases hvy : v = y
          · subst hvy
            rw [swap_apply_right]
            exact (w166938 h).symm
          · rw [swap_apply_of_ne_of_ne hvx hvy]
        · exact w098765 h (hcomp i hi v)

end Induction

theorem w917815 : w053595 := by
  intro hN hB hW _ hC d V _ _ ε S hε
  constructor
  · intro h
    exact w462295 hW ε S ((w381735 hW ε hε S).2 h)
  · intro w005232
    set σ := w075462 hW ε (v394181 S) with hσ
    have key := w051730 σ
      (fun v => ((w086941 (v809484 ε v (v394181 S))).length : ℤ) - 2) (-2) (fun v => by
        rw [Finset.sum_sub_distrib]
        have := w444542 hN hB hW hC ε hε S v (w005232 v)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (⇑σ) = fun w => v380217 ε w (v394181 S) from rfl, this]
        ring)
    have hsum := (hC d V ε S).2 hε Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hS : ({i ∈ S | ∃ v ∈ (Finset.univ : Finset V), v ∈ ε i} : Finset _) = S := by
      apply Finset.filter_true_of_mem
      intro i _
      induction ε i using Sym2.ind with
      | h p q => exact ⟨p, Finset.mem_univ _, Sym2.mem_mk_left p q⟩
    rw [hS] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    rw [w938402 hW, ← hσ]
    have hsum' : ∑ v : V, ((w086941 (v809484 ε v (v394181 S))).length : ℤ) = 2 * S.card := by exact_mod_cast hsum
    rw [hsum'] at key
    omega

end w439130.w705092.v256363
