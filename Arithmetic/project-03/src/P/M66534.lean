module

public import P.M57404

@[expose] public section

namespace w357961.v810778.v900361.w162142
open Finset w933934 Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.v509967
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma w142594 (S : J → Prop) (h i : ℕ) : h * o097893 (fun j => S j ∧ v857391 S j % h = i) ≤ o097893 S + h := by
  have count : #{j | S j ∧ v857391 S j % h = i} ≤ #(range (o097893 S / h + 1)) := by
    refine card_le_card_of_injOn (v857391 S · / h) (fun j hj => ?_) fun a ha b hb e => ?_
    · have hS : S j := (mem_filter.1 hj).2.1
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (w860225 hS).le))
    · obtain ⟨w753068, w425014⟩ := (mem_filter.1 ha).2
      obtain ⟨w508236, w744003⟩ := (mem_filter.1 hb).2
      exact w165958 w753068 w508236 (Nat.ext_div_mod e (w425014.trans w744003.symm))
  rw [card_range, ← w831099] at count
  exact (Nat.mul_le_mul_left _ count).trans (Nat.add_le_add_right (Nat.mul_div_le ..) _)

lemma w144143 (S : J → Prop) (b : J → H) : o097893 S = ∑ v, o097893 fun j => S j ∧ b j = v := by
  simp only [w088442]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases S j <;> simp [*]

lemma w067579 (p : J × Bool → Prop) : o097893 p = o097893 (fun j => p (j, true)) + o097893 fun j => p (j, false) := by
  simp only [w088442, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma w708279 (a b : J → H) (u : H) (i : ℕ) :
    card H * o097893 (fun j => a j = u ∧ v857391 (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      o097893 (a · = u) + card H * card H := by
  rw [w144143 _ b, w144143 (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (o097893 (fun j => a j = u ∧ b j = v) + card H) := by
        refine sum_le_sum fun v _ => (Nat.mul_le_mul_left _ (w623061 ?_)).trans (w142594 _ _ i)
        rintro j ⟨⟨rfl, h⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
    _ = _ := by simp [sum_add_distrib]

lemma w732303 [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * o097893 (fun e => p e = u ∧ c e.1 = w) ≤ o097893 (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨v857391 (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have first := w708279 (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have second := w708279 (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (a := p (_, false) = p (_, false))] at second
  simp only [w067579, Equiv.symm_apply_eq, Fin.ext_iff, mul_add]
  omega

lemma v135461 [AddCommGroup H] {r β : ℕ} {p c : E → H} (h : ∀ u w, o097893 (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β, (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  let σ : E → Fin r × Fin β := fun e => finProdFinEquiv.symm
    ⟨v857391 (fun i => p i = p e ∧ c i = c e) e, (w860225 ⟨rfl, rfl⟩).trans_le (h ..)⟩
  refine ⟨fun e => (((σ e).1, c e - p e), (σ e).2), fun i j hij => ?_, fun e => add_sub_cancel ..⟩
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := hij
  have hc : c i = c j := by rwa [hp, sub_left_inj] at hc
  have hr := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2 : σ i = σ j))
  simp only [hp, hc] at hr
  exact w165958 ⟨hp, hc⟩ ⟨rfl, rfl⟩ hr

lemma w063026 (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  refine ⟨M / (h * β) + 1, ?_, ?_⟩ <;> rw [mul_comm _ β, ← mul_assoc h]
  · exact (Nat.lt_mul_div_succ _ (by positivity)).le
  · rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _

lemma w958128 {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) :=
  calc _ = h * (r * h * (ld * d)) ^ 2 := by ring
    _ ≤ h * (r * h * (C * β)) ^ 2 := by gcongr
    _ = C ^ 2 * (h * (h * (r * β)) ^ 2) := by ring
    _ ≤ C ^ 2 * (h * (2 * (M ^ 2 + t ^ 2))) := by
        gcongr
        exact (Nat.pow_le_pow_left hr 2).trans add_sq_le
    _ = _ := by ring

lemma w161869 (a b : J → H) : ∑ u, o097893 (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [w067579]
  exact add_sq_le

end
end w357961.v810778.v900361.w162142
