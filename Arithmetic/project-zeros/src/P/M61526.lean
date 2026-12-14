module

public import P.M59447
public import P.M17797
public import P.M74183
public import P.M42796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616.w205903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

theorem w025435 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

theorem w814597 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i ∈ (Finset.univ : Finset ι), A i o) ≤ ∑ i ∈ (Finset.univ : Finset ι), v780494 (A i) := by
  have e : {o | ∃ i ∈ (Finset.univ : Finset ι), A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by
    ext; simp
  unfold v780494
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem w691925 {q : ℕ} [NeZero q] {Y : w131897 → ZMod q} (hY : w369767 Y) (M : ℕ) :
    v780494 (fun o => q ≤ (Y o).val + M) ≤ (M : ℝ) / q := by
  classical
  rw [w063112.w134808 hY (fun x : ZMod q => q ≤ x.val + M)]
  unfold w932335.v780494
  rw [ZMod.card]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply div_le_div_of_nonneg_right _ hq.le
  have hc : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ (Finset.Ico (q - M) q).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod q => x.val)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at hc
  have hc' : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ M := hc.trans (by omega)
  convert (Nat.cast_le (α := ℝ)).2 hc'

theorem w295191 (F : E.w168529) {k : ℕ} (hk : k < F.r) (c : E.w.D) :
    w369767 (fun o => F.X.X k o c) := by
  have hk' : k ≤ F.S.r := by rw [F.r_eq]; exact hk.le
  have h := F.X.w536483 k hk'
  have h2 := w063112.w812984 (w063112.w949131 h)
  have h3 := ((w834876 (E := fun (i : Fin (F.S.r + 1 - k)) (o : w131897) => F.X.X (k + i) o)).1 h2).1
    ⟨0, by omega⟩
  have h5 : w369767 (F.X.X k) := h3
  exact ((w834876 (E := fun (j : E.w.D) (o : w131897) => F.X.X k o j)).1 h5).1 c

theorem v068534 (F : E.w168529) {k : ℕ} (hk : k < F.r)
    (h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.w809109 ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k) :
    v780494 (fun o => E.w.w623945 1 (F.X.X' k) o ≠ E.w.w623945 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.w623945 1 (F.X.X (k + 1)) o) ≤
      E.sc.τ / 4 := by
  classical
  set M : ℕ := F.S.P * F.S.N (k + 1) with w357003
  have hsub : ∀ o, E.w.w623945 1 (F.X.X' k) o ≠
      E.w.w623945 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.w623945 1 (F.X.X (k + 1)) o →
      ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M := by
    intro o ho
    by_contra hc
    push Not at hc
    apply ho
    have w107972 : ∀ c, ((F.X.X' k o c).val : ℤ) =
        ((F.X.X k o c).val : ℤ) + (F.S.P : ℤ) * ((F.X.X (k + 1) o c).val : ℤ) := by
      intro c
      have h1 := hc c (Finset.mem_univ c)
      have h2 : (F.X.X (k + 1) o c).val < F.S.N (k + 1) := ZMod.val_lt _
      have h3 : (F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val < F.S.N k := by
        have : F.S.P * (F.X.X (k + 1) o c).val ≤ M := Nat.mul_le_mul_left _ h2.le
        omega
      have e : F.X.X' k o c =
          (((F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val : ℕ) : ZMod (F.S.N k)) := by
        simp only [v349236.w785909.w673210.X']
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
      push_cast
      ring
    simp only [w883580.Field.v690086.w178017.w623945, w883580.Field.w136914, w107972, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hN : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  calc v780494 _ ≤ v780494 (fun o => ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M) :=
        w025435 hsub
    _ ≤ ∑ c ∈ (Finset.univ : Finset E.w.D), v780494 (fun o => F.S.N k ≤ (F.X.X k o c).val + M) :=
        w814597 _
    _ ≤ ∑ _c ∈ (Finset.univ : Finset E.w.D), ((M : ℝ) / F.S.N k) :=
        Finset.sum_le_sum fun c _ => w691925 (w295191 F hk c) M
    _ = Fintype.card E.w.D * (M : ℝ) / F.S.N k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    _ ≤ E.sc.τ / 4 := by
        rw [div_le_div_iff₀ hN (by norm_num)]
        have hM : (M : ℝ) = (F.S.P : ℝ) * F.S.N (k + 1) := by rw [w357003]; push_cast; ring
        rw [hM]
        have hPN : 0 ≤ (F.S.P : ℝ) * F.S.N (k + 1) := by positivity
        rcases Nat.eq_zero_or_pos (Fintype.card E.w.D) with h0 | h0
        · rw [h0] at h4 ⊢
          push_cast at h4 ⊢
          nlinarith
        · have hd : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast h0
          have hc : 1 ≤ E.w.w809109 := hd.trans E.w.w284840
          have hc3 : 1 ≤ E.w.w809109 ^ 3 := one_le_pow₀ hc
          nlinarith [mul_le_mul_of_nonneg_left hc3
            (by positivity : (0 : ℝ) ≤ Fintype.card E.w.D * ((F.S.P : ℝ) * F.S.N (k + 1)))]

end w920300.w541013.w346616.w205903

end
