module
public import P.M49943
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

private def w615066 (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

private def w152302 (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem w622487 (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem w159974 (c : ZMod m × Fin (q / m)) : (w152302 c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold w152302
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((w622487 c).trans_le (Nat.div_mul_le_self q m))]

private theorem w969994 {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = w152302 c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [w159974, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have w573381 := w159974 (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [w573381, ZMod.val_natCast, e1]
    · simp only [w573381, e2]

omit [NeZero m] in
private theorem w291280 : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem w405664 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [w291280, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem w597778 (c : ZMod m × Fin (q / m)) : Fintype.card {p // w615066 p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if w615066 (x, u) = c then 1 else 0) =
      (if x = w152302 c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), w615066 (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [w615066, h]
      simp only [hx, w969994 h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have w713276 : x ≠ w152302 c := by
        rintro rfl; exact h (by rw [w159974]; exact w622487 c)
      have hx : ∀ u : ZMod m × Fin (q / m), w615066 (x, u) = u := fun u => by simp [w615066, h]
      simp [hx, w713276, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, w405664, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

private def w489542 {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => w615066 (p.1 α, p.2 α)

private theorem w490092 {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    v527728 (w489542 (q := q) (m := m)) := by
  intro c
  let e : {p // w489542 (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // w615066 r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, w597778, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


theorem w327327 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → w131897 → ZMod (q α)}
    (hX : w369767 fun o α => X α o) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → w131897 → ZMod m) (Q : (α : σ) → w131897 → Fin (q α / m)),
      w369767 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, v780494 (fun o => w136914 (X α) o ≠ w136914 (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨w673151, hIX⟩ := hX.1
  obtain ⟨w809988, w094024⟩ := w512847
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, w513829, hU, w171588⟩ := w945056 ((α : σ) → ZMod m × Fin (q α / m)) (w673151 ∪ w809988)
  have w563258 := w063112.w963161 w171588
  have w651203 : Indep (fun o α => X α o) U :=
    w188743 hIX w563258 (Finset.disjoint_of_subset_left Finset.subset_union_left w513829)
  have w873781 : Indep U (v908891 (fun o α => X α o) Z) :=
    w188743 w563258 (w063112.w020749 hIX w094024) w513829.symm
  have w650097 : Indep (v908891 U (fun o α => X α o)) Z := (Indep.v084743 w873781 hXZ).1
  have hF : w369767 (w489542 ∘ v908891 (fun o α => X α o) U) := (w250976.2 ⟨hX, hU, w651203⟩).comp w490092
  refine ⟨fun α o => (w489542 ((fun α => X α o), U o) α).1, fun α o => (w489542 ((fun α => X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine w650097.mono ?_ (w063112.w656511 Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    have hsub : {o | w136914 (X α) o ≠ w136914 (fun o => (w489542 ((fun α => X α o), U o) α).1) o +
        (m : ℤ) * (((w489542 ((fun α => X α o), U o) α).2 : ℕ) : ℤ)} ⊆ {o | ¬ (X α o).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : w489542 ((fun α => X α o), U o) α =
          (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [w489542, w615066, hlt]
      simp only [w136914, he, ZMod.val_natCast]
      exact_mod_cast (Nat.mod_add_div (X α o).val m).symm
    have w093696 : w369767 (X α) := ((w834876.1 hX).1 α)
    calc v780494 (fun o => w136914 (X α) o ≠ w136914 (fun o => (w489542 ((fun α => X α o), U o) α).1) o +
          (m : ℤ) * (((w489542 ((fun α => X α o), U o) α).2 : ℕ) : ℤ))
        ≤ v780494 (fun o => ¬ (X α o).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [w063112.w134808 w093696 (fun x => ¬ x.val < q α / m * m)]
        unfold w932335.v780494
        rw [ZMod.card]
        congr 2
        convert w405664 (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

theorem w990789 {ω : v052466} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w323743 ω S n q) {X : (α : σ) → w131897 → ZMod (q α)}
    (hX : w369767 fun o α => X α o) : w733139 ω S n a fun α => w136914 (X α) := by
  obtain ⟨hA, hcard, w463900⟩ := hst
  obtain ⟨w673151, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.w966344 (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [w136914, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, w463900 P hP, ?_⟩⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have w125084 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have w773064 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨E, Q, w089491, -, hpr⟩ := w327327 hX (Z := fun _ : w131897 => ()) ⟨∅, fun _ _ _ => rfl⟩
    (w188743 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) w125084
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : w369767 (v908891 (fun o α => E α o) (fun o α => Q α o)) := w063112.w523873 w089491 e
  refine ⟨E, w063112.w812984 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w398963 ((P : ℕ) ^ n) (w136914 (X α)) o} ⊆
      {o | w136914 (X α) o ≠ w136914 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [w398963]
    rw [heq]
    simp only [w136914, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have w190203 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have w604799 := (hq α).2 P hP
  calc v780494 (fun o => E α o ≠ w398963 ((P : ℕ) ^ n) (w136914 (X α)) o)
      ≤ v780494 (fun o => w136914 (X α) o ≠ w136914 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ v918804 S := by
      rw [div_le_iff₀ w190203, v918804, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have w773064 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end w883580
