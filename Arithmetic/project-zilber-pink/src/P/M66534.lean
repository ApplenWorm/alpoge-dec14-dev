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

lemma w142594 (S : J → Prop) (h i : ℕ) :
    h * o097893 (fun j => S j ∧ v857391 S j % h = i) ≤ o097893 S + h := by
  have k : o097893 (fun j => S j ∧ v857391 S j % h = i) ≤ o097893 S / h + 1 := by
    refine (card_le_card_of_injOn (fun j => v857391 S j / h) (t := range (o097893 S / h + 1))
      (fun j hj => ?_) fun a ha b hb e => ?_).trans_eq (card_range _)
    · simp at hj ⊢
      exact Nat.div_le_div_right (w860225 (S := S) hj.1).le
    · simp at ha hb
      refine w165958 ha.1 hb.1 ?_
      rw [← Nat.div_add_mod (v857391 S a) h, ← Nat.div_add_mod (v857391 S b) h, ha.2, hb.2]
      exact congrArg (h * · + i) e
  nlinarith [Nat.mul_div_le (o097893 S) h]

lemma w144143 (S : J → Prop) (b : J → H) : o097893 S = ∑ v, o097893 fun j => S j ∧ b j = v := by
  simp only [w088442]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases hs : S j <;> simp [hs]

lemma w067579 (p : J × Bool → Prop) :
    o097893 p = o097893 (fun j => p (j, true)) + o097893 fun j => p (j, false) := by
  simp only [w088442, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma w708279 (a b : J → H) (u : H) (i : ℕ) :
    card H * o097893 (fun j => a j = u ∧ v857391 (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      o097893 (a · = u) + card H * card H := by
  rw [w144143 _ b, w144143 (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (o097893 (fun j => a j = u ∧ b j = v) + card H) := sum_le_sum fun v _ =>
        (Nat.mul_le_mul_left _ (w623061 fun j ⟨⟨h1, h2⟩, h3⟩ =>
          ⟨⟨h1, h3⟩, by simpa [h1, h3] using h2⟩)).trans (w142594 (fun j => a j = u ∧ b j = v) _ i)
    _ = _ := by simp [sum_add_distrib]

lemma w732303 [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * o097893 (fun e => p e = u ∧ c e.1 = w) ≤ o097893 (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨v857391 (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have := w708279 (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have := w708279 (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (b := p (_, true) = p (_, true))] at this
  simp only [w067579, Equiv.symm_apply_eq, Fin.ext_iff] at *
  nlinarith

lemma v135461 [AddCommGroup H] {r β : ℕ} {p c : E → H}
    (h : ∀ u w, o097893 (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β,
      (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  have hσ : ∀ e, v857391 (fun i => p i = p e ∧ c i = c e) e < r * β := fun e =>
    (w860225 ⟨rfl, rfl⟩).trans_le (h _ _)
  refine ⟨fun e => let σ := finProdFinEquiv.symm ⟨_, hσ e⟩; ((σ.1, c e - p e), σ.2),
    fun e e' he => ?_, fun e => by simp⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := he
  rw [hp, sub_left_inj] at hc
  have k := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
  simp only [hp, hc] at k
  exact w165958 ⟨hp, hc⟩ ⟨rfl, rfl⟩ k

lemma w063026 (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  have := Nat.lt_mul_div_succ M (Nat.mul_pos hh hβ)
  exact ⟨M / (h * β) + 1, by nlinarith, by nlinarith [Nat.mul_div_le M (h * β)]⟩

lemma w958128 {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) := by
  calc _ = h * (r * h) ^ 2 * (ld * d) ^ 2 := by ring
    _ ≤ h * (r * h) ^ 2 * (C * β) ^ 2 := by gcongr
    _ = C ^ 2 * h * (h * (r * β)) ^ 2 := by ring
    _ ≤ C ^ 2 * h * (2 * (M ^ 2 + t ^ 2)) := by
      gcongr; exact (pow_le_pow_left₀ (Nat.zero_le _) hr 2).trans add_sq_le
    _ = _ := by ring

lemma w161869 (a b : J → H) : ∑ u, o097893 (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2) := by
  simp only [w067579, cond_true, cond_false]
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun u _ => add_sq_le

end
end w357961.v810778.v900361.w162142
