module

public import P.M81766

@[expose] public section

noncomputable section
namespace w883580
namespace w196986
open w357961 w357961.w080701 MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def w706863 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (w881407 P c.1 c.2, c.2)
  invFun c := (c.1 + ((P * c.2.val : ℕ) : ZMod q), c.2)
  left_inv c := by simp [w881407]
  right_inv c := by simp [w881407]

def w286933 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, w328316 P Ω c.1 c.2)
  invFun c := (c.1, c.2 + ((w127347 P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp [w328316]
  right_inv c := by simp [w328316]

def w745083 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, c.2 + ((w127347 P Ω c.1 : ℕ) : ZMod D))
  invFun c := (c.1, c.2 - ((w127347 P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp
  right_inv c := by simp

theorem w792215 (w976298 : 0 < Ω) (a : ZMod q) : w127347 P Ω a < Ω :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ w976298)

theorem w297925 [NeZero q] [NeZero D] (hP : 1 ≤ P) (w976298 : 1 ≤ Ω) {X'' : w131897 → ZMod q} {Y₀ : w131897 → ZMod D}
    (hU : w369767 (v908891 X'' Y₀)) :
    v780494 (fun ω => ¬ w767388 P Ω (X'' ω) (Y₀ ω)) ≤ 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω) := by
  have hPp : 0 < P := hP
  have w765874 : 0 < Ω := w976298
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hqp : (0 : ℝ) < q := lt_of_le_of_ne (Nat.cast_nonneg _) hq.symm
  have w238492 : (0 : ℝ) < D := lt_of_le_of_ne (Nat.cast_nonneg _) hD.symm
  have w761847 : (0 : ℝ) < Ω := by exact_mod_cast w765874
  have w225238 : (1 : ℝ) ≤ Ω := by exact_mod_cast w976298
  have w814094 : ((Fintype.card (ZMod q × ZMod D) : ℕ) : ℝ) = (q : ℝ) * D := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; ring
  have hX : w369767 (v908891 (fun ω => w881407 P (X'' ω) (Y₀ ω)) Y₀) := hU.comp (w546029 (w706863 P))
  have w706453 : w369767 (fun ω => w328316 P Ω (X'' ω) (Y₀ ω)) :=
    w063112.w949131 (E := X'') (E' := fun ω => w328316 P Ω (X'' ω) (Y₀ ω))
      (hU.comp (w546029 (w286933 P Ω)))
  have hA : v780494 (fun ω => (X'' ω).val < P * (Y₀ ω).val) ≤ (P : ℝ) * D / q := by
    refine le_trans (w645179 hU (fun c : ZMod q × ZMod D => c.1.val < P * c.2.val) (P * D * D) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.1.val < P * c.2.val).card
          ≤ (Finset.range (P * D) ×ˢ (Finset.univ : Finset (ZMod D))).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1.val, c.2))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, and_true, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_of_lt_of_le hc (Nat.mul_le_mul_left P (ZMod.val_lt _).le)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext (ZMod.val_injective _ h1) h2
        _ = P * D * D := by simp [Finset.card_product, ZMod.card]
    · rw [w814094, div_le_div_iff₀ (mul_pos hqp w238492) hqp]; push_cast; nlinarith [hqp, w238492]
  have hB : v780494 (fun ω => (Y₀ ω).val < w127347 P Ω (X'' ω)) ≤ (Ω : ℝ) / D := by
    refine le_trans (w645179 hU (fun c : ZMod q × ZMod D => c.2.val < w127347 P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.2.val < w127347 P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_trans hc (w792215 P Ω w765874 c.1)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext h1 (ZMod.val_injective _ h2)
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [w814094, div_le_div_iff₀ (mul_pos hqp w238492) w238492]; push_cast; nlinarith [hqp, w238492]
  have hC : v780494 (fun ω => P * (w328316 P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ≤ (P : ℝ) / Ω + (Ω : ℝ) / D := by
    refine le_trans (w645179 w706453 (fun c : ZMod D => P * c.val % Ω < P) (P * D / Ω + 1) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod D => P * c.val % Ω < P).card
          ≤ (Finset.range (P * D / Ω + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun c => P * c.val / Ω)
            · intro c _
              simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
              exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left P (ZMod.val_lt c).le))
            · intro c hc c' hc' h
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc hc'
              have h' : P * c.val / Ω = P * c'.val / Ω := h
              have K := Nat.div_add_mod (P * c.val) Ω
              have K' := Nat.div_add_mod (P * c'.val) Ω
              rw [h'] at K
              apply ZMod.val_injective
              rcases lt_trichotomy c.val c'.val with hl | he | hg
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hl)
                rw [Nat.mul_succ] at this
                omega
              · exact he
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hg)
                rw [Nat.mul_succ] at this
                omega
        _ = P * D / Ω + 1 := Finset.card_range _
    · rw [ZMod.card, div_le_iff₀ w238492]
      have h1 : ((P * D / Ω : ℕ) : ℝ) ≤ (P : ℝ) * D / Ω := by
        have := Nat.cast_div_le (α := ℝ) (m := P * D) (n := Ω)
        push_cast at this
        exact this
      have h2 : ((P : ℝ) / Ω + Ω / D) * D = P * D / Ω + Ω := by
        rw [add_mul, div_mul_cancel₀ (Ω : ℝ) hD, div_mul_eq_mul_div]
      push_cast
      rw [h2]
      linarith
  have hE : v780494 (fun ω => D ≤ (Y₀ ω).val + w127347 P Ω (w881407 P (X'' ω) (Y₀ ω))) ≤ (Ω : ℝ) / D := by
    refine le_trans (w645179 hX (fun c : ZMod q × ZMod D => D ≤ c.2.val + w127347 P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => D ≤ c.2.val + w127347 P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, D - 1 - c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              have := w792215 P Ω w765874 c.1
              omega
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              have hb := ZMod.val_lt c.2
              have hb' := ZMod.val_lt c'.2
              exact Prod.ext h1 (ZMod.val_injective _ (by omega))
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [w814094, div_le_div_iff₀ (mul_pos hqp w238492) w238492]; push_cast; nlinarith [hqp, w238492]
  have hsub : ∀ ω, ¬ w767388 P Ω (X'' ω) (Y₀ ω) →
      ((((X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < w127347 P Ω (X'' ω)) ∨
        P * (w328316 P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ∨
        D ≤ (Y₀ ω).val + w127347 P Ω (w881407 P (X'' ω) (Y₀ ω))) := by
    intro ω h
    simp only [w767388, not_and_or, not_le, not_lt] at h
    tauto
  have w531711 := le_trans (w775159 hsub) (w278166 _ _)
  have w015004 := w278166 (fun ω => (X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < w127347 P Ω (X'' ω))
    (fun ω => P * (w328316 P Ω (X'' ω) (Y₀ ω)).val % Ω < P)
  have w315701 := w278166 (fun ω => (X'' ω).val < P * (Y₀ ω).val) (fun ω => (Y₀ ω).val < w127347 P Ω (X'' ω))
  have h0 : (0 : ℝ) ≤ (P : ℝ) * D / q := by positivity
  have w918091 : (0 : ℝ) ≤ (Ω : ℝ) / D := by positivity
  have w737427 : (0 : ℝ) ≤ (P : ℝ) / Ω := by positivity
  linarith

end w196986
end w883580
