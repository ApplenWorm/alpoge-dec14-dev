import P.M72197

open Equiv

namespace w439130.w705092.v256363.w438592.w031371.w802297
open w439130.w705092.v256363 w439130.w705092.Order

private theorem w394143 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.v895175 d) := by
  show (QuotientGroup.mk (FreeGroup.of i * FreeGroup.of i) : Order.v895175 d) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨i, rfl⟩

private theorem w778200 {d : ℕ} (l l' : List (Fin d)) : v333374 (l ++ l') = v333374 l * v333374 l' := by
  simp [v333374]

private theorem w493148 {d : ℕ} (l : List (Fin d)) : v333374 l.reverse = (v333374 l)⁻¹ := by
  induction l with
  | nil => simp [v333374]
  | cons a l ih =>
    rw [List.reverse_cons, w778200, ih]
    have h : v333374 [a] = gen a := by simp [v333374]
    have h' : v333374 (a :: l) = gen a * v333374 l := by simp [v333374]
    rw [h, h', mul_inv_rev, inv_eq_of_mul_eq_one_right (w394143 a)]

private theorem w069372 {d : ℕ} :
    ∀ (n : ℕ) (l : List (Fin d)), l.length = n → l ≠ [] → v035323 l → l.reverse = l →
      ∃ u a, l = u ++ a :: u.reverse := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn w713276 hr hp
    obtain ⟨b, w433116, rfl⟩ := List.exists_cons_of_ne_nil w713276
    rcases List.eq_nil_or_concat w433116 with rfl | ⟨k, c, rfl⟩
    · exact ⟨[], b, rfl⟩
    simp only [List.concat_eq_append] at *
    have h1 : (b :: (k ++ [c])).reverse = c :: (k.reverse ++ [b]) := by simp
    rw [h1, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hk : k.reverse = k := List.append_cancel_right hp
    rcases k with _ | ⟨e, k⟩
    · exact absurd hr (by simp [v035323])
    · have hrk : v035323 (e :: k) := by
        unfold v035323 at hr ⊢
        exact hr.infix ⟨[c], [c], by simp⟩
      obtain ⟨u, a, hu⟩ := ih (e :: k).length (by simp at hn ⊢; omega) (e :: k) rfl (by simp) hrk hk
      refine ⟨c :: u, a, ?_⟩
      rw [hu]
      simp

theorem w647110 (hN : v092584) (hW : w014962) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag) (v : V) (g : Order.v895175 (d + 2))
    (w450383 : v809484 ε v g = g) (w519863 : v380217 ε v g = v) (hg : g ≠ 1) : g * g ≠ 1 := by
  intro hgg
  have hL := fun z => hW d V ε z
  have hmul : ∀ z (g h : Order.v895175 (d + 2)),
      v380217 ε z (g * h) = v380217 ε (v380217 ε z g) h ∧ v809484 ε z (g * h) = v809484 ε z g * v809484 ε (v380217 ε z g) h :=
    fun z g h => ((hL z).2.2.2.2 g).1 h
  obtain ⟨l, ⟨hr, hw⟩, huniq⟩ := hN (d + 2) g
  have w501435 : l.reverse = l := by
    apply huniq
    refine ⟨?_, ?_⟩
    · unfold v035323 at hr ⊢
      rw [List.isChain_reverse]
      exact hr.imp fun a b h => Ne.symm h
    · rw [w493148, hw]
      exact inv_eq_of_mul_eq_one_right hgg
  have w713276 : l ≠ [] := by
    rintro rfl
    exact hg (by rw [← hw]; simp [v333374])
  obtain ⟨u, a, hu⟩ := w069372 l.length l rfl w713276 hr w501435
  have hg' : g = v333374 u * gen a * (v333374 u)⁻¹ := by
    rw [← hw, hu, w778200, ← w493148]
    simp [v333374, mul_assoc]
  set h := v333374 u
  set w := v380217 ε v h
  have hinj : ∀ z z', v380217 ε z h⁻¹ = v380217 ε z' h⁻¹ → z = z' := by
    intro z z' hz
    have e1 : v380217 ε (v380217 ε z h⁻¹) h = z := by
      rw [← (hmul z _ _).1, inv_mul_cancel, (hL z).2.1]
    have e2 : v380217 ε (v380217 ε z' h⁻¹) h = z' := by
      rw [← (hmul z' _ _).1, inv_mul_cancel, (hL z').2.1]
    rw [← e1, ← e2, hz]
  have hgen := ((hL w).2.2.2.1 a)
  have w110546 : v380217 ε v g = v380217 ε (v388146 (ε a) w) h⁻¹ := by
    rw [hg', (hmul _ _ _).1, (hmul _ _ _).1, hgen.1]
  have w469865 : v380217 ε w h⁻¹ = v := by
    rw [← (hmul v _ _).1, mul_inv_cancel, (hL v).2.1]
  have hfix : v388146 (ε a) w = w := hinj _ _ (by rw [← w110546, w519863, w469865])
  by_cases hwa : w ∈ ε a
  · apply hε a
    obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (ε a)
    have hpq' : ε a = s(p, q) := hpq.symm
    rw [hpq'] at hwa hfix ⊢
    simp only [v388146, Sym2.lift_mk] at hfix
    rcases Sym2.mem_iff.1 hwa with rfl | rfl
    · rw [swap_apply_left] at hfix; simp [hfix]
    · rw [swap_apply_right] at hfix; simp [hfix]
  · apply hg
    have w959680 : v809484 ε w (gen a) = 1 := by rw [hgen.2]; simp [hwa]
    rw [← w450383, hg', (hmul _ _ _).2, (hmul _ _ _).2, (hmul _ _ _).1, hgen.1, hfix, w959680, mul_one, ← (hmul v _ _).2, mul_inv_cancel, (hL v).2.2.1]

end w439130.w705092.v256363.w438592.w031371.w802297
