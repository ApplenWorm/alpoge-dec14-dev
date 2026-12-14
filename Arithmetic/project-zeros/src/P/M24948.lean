module

public import P.M34854
import P.M74183
import P.M01722

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.w785909.Quot

open w357961 w357961.w080701 w883580.Field w920300.v349236.w785909

namespace v743419

theorem w683093 {P M N : ℕ} [NeZero N] (hP : 0 < P) (hN : N = P * M) {Y q : ℤ} (hY : Y / P = q) :
    ((((Y : ZMod N).val / P : ℕ)) : ZMod M) = (q : ZMod M) := by
  subst hN
  have w144009 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have w573381 : (((Y : ZMod (P * M)).val : ℕ) : ℤ) = Y % ((P * M : ℕ) : ℤ) := ZMod.val_intCast Y
  rw [← Int.cast_natCast, Int.natCast_div, w573381, ← hY, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 : Y / (P : ℤ) = Y % ((P * M : ℕ) : ℤ) / P + M * (Y / ((P * M : ℕ) : ℤ)) := by
    have e : Y = Y % ((P * M : ℕ) : ℤ) + (P : ℤ) * (M * (Y / ((P * M : ℕ) : ℤ))) := by
      rw [Int.emod_def]
      push_cast
      ring
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ w144009
  rw [h1]
  exact ⟨Y / ((P * M : ℕ) : ℤ), by ring⟩

theorem w833922 {n : ℕ} [NeZero n] {z : ℤ} (h0 : 0 ≤ z) (h1 : z < n) :
    (((z : ZMod n).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem w521121 {ι : Type} (s : Finset ι) (B : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ i ∈ s, B i ω) ≤ ∑ i ∈ s, v780494 (B i) := by
  have h : {ω | ∃ i ∈ s, B i ω} = ⋃ i ∈ s, {ω | B i ω} := by
    ext ω
    simp
  unfold v780494
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

variable {S : w923560} {D : Type} [Fintype D] [DecidableEq D] (L : w673210 S D)

theorem w817276 (j : ℕ) (ω : w131897) (c : D) : 0 ≤ L.w627666 j ω c := by
  unfold w673210.w627666
  split_ifs <;> positivity

theorem w309227 (j : ℕ) (hj : j < S.r) (ω : w131897) (c : D) :
    L.w627666 (j + 1) ω c = ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by
  rw [w673210.w627666, dif_neg (Nat.succ_ne_zero j), dif_pos (by omega)]
  rfl

theorem w324133 (j : ℕ) (ω : w131897) (c : D) (h0 : 0 ≤ L.w627666 (j + 1) ω c + w524161 (j + 1) * L.T (j + 1) ω c)
    (h1 : L.w627666 (j + 1) ω c + w524161 (j + 1) * L.T (j + 1) ω c < S.N (j + 1)) :
    w967518 S.P (S.w997774 j) (L.X' j ω) c = L.H j ω c := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast v776857.w086207 S
  obtain ⟨t, ht⟩ : ∃ t, t = v219170 S.P j (L.w627666 j ω c) (L.T j ω c) := ⟨_, rfl⟩
  have hdvd : (S.P : ℤ) ∣ L.T j ω c - t := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [ht, Int.sub_emod, v776857.w136500, sub_self, Int.zero_emod]
  have hT' : L.T (j + 1) ω c = (L.T j ω c - t) / S.P := by
    rw [ht]
    rfl
  have w421401 : L.T j ω c = t + S.P * L.T (j + 1) ω c := by
    rw [hT', Int.mul_ediv_cancel' hdvd]
    ring
  have hsg : w524161 (j + 1) = - w524161 j := by simp [w524161, pow_succ]
  have hcell : (L.w627666 j ω c + w524161 j * t) / S.P = L.w627666 j ω c / S.P := by
    rw [ht]
    exact v776857.w275311 S j _ _
  have w573381 : (((L.X (j + 1) ω c).val : ℕ) : ℤ) = L.w627666 (j + 1) ω c + w524161 (j + 1) * L.T (j + 1) ω c :=
    w833922 (n := S.N (j + 1)) h0 h1
  have hv' : (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) =
      ((L.w627666 (j + 1) ω c + w524161 (j + 1) * L.T (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [← Int.cast_natCast, w573381]
  have hY : L.w627666 j ω c + w524161 j * L.T j ω c + (S.P : ℤ) * (L.w627666 (j + 1) ω c + w524161 (j + 1) * L.T (j + 1) ω c) =
      L.w627666 j ω c + w524161 j * t + S.P * L.w627666 (j + 1) ω c := by
    rw [w421401, hsg]
    ring
  have hX' : L.X' j ω c = ((L.w627666 j ω c + w524161 j * t + S.P * L.w627666 (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [show L.X' j ω c = L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) from rfl,
      hv', ← hY]
    show ((L.w627666 j ω c + w524161 j * L.T j ω c : ℤ) : ZMod (S.N j)) + _ = _
    push_cast
    ring
  have hq : (L.w627666 j ω c + w524161 j * t + S.P * L.w627666 (j + 1) ω c) / S.P = L.w627666 j ω c / S.P + L.w627666 (j + 1) ω c := by
    rw [Int.add_mul_ediv_left _ _ hP.ne', hcell]
  show ((((L.X' j ω c).val / S.P : ℕ)) : ZMod (S.w997774 j)) =
    ((L.w627666 j ω c / S.P + L.w627666 (j + 1) ω c : ℤ) : ZMod (S.w997774 j))
  rw [hX']
  exact w683093 (v776857.w086207 S) (v776857.w287948 S j) hq

theorem w750216 (j : ℕ) (hj : j < S.r) (c : D) : w369767 fun ω => L.A ω ⟨j, hj⟩ c := by
  let f : (w778835 D S.Ω × w778835 D S.w211167 × ((i : Fin S.r) → w778835 D (S.N (i + 1))) × (Fin S.r → w778835 D S.w245590)) →+
      ZMod (S.N (j + 1)) :=
    { toFun := fun x => x.2.2.1 ⟨j, hj⟩ c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨(0, 0, Pi.single (M := fun i : Fin S.r => w778835 D (S.N (i + 1))) ⟨j, hj⟩ (Pi.single c y), 0), by simp [f]⟩
  exact w369767.comp L.w405995 (w904530 f hf)

theorem w923253 (j : ℕ) (hj : j < S.r) (c : D) :
    v780494 (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) ≤
      2 * (S.Ω : ℝ) / S.N (j + 1) := by
  rw [w063112.w134808 (w750216 L j hj c)
    (fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω)]
  unfold w932335.v780494
  rw [ZMod.card]
  have hN : (0 : ℝ) < S.N (j + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [div_le_div_iff_of_pos_right hN]
  have hcard : (Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card ≤
      2 * S.Ω := by
    calc _ ≤ (Finset.range S.Ω ∪ Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := by
          apply Finset.card_le_card_of_injOn ZMod.val
          · intro y hy
            have := ZMod.val_lt y
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
              Set.mem_Ico, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          · intro y _ y' _ h
            exact ZMod.val_injective _ h
      _ ≤ (Finset.range S.Ω).card + (Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := Finset.card_union_le _ _
      _ ≤ 2 * S.Ω := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have w559366 : ((Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card : ℝ) ≤
      2 * S.Ω := by exact_mod_cast hcard
  convert w559366

end v743419

open v743419

variable {S : w923560} {D : Type} [Fintype D] [DecidableEq D] (L : w673210 S D)

theorem w090796 (j : ℕ) (hj : j < S.r) :
    v780494 (fun ω => w967518 S.P (S.w997774 j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
  have hsub : ∀ ω, w967518 S.P (S.w997774 j) (L.X' j ω) ≠ L.H j ω → ∃ c ∈ (Finset.univ : Finset D),
      (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω := by
    intro ω w713276
    by_contra hno
    simp only [Finset.mem_univ, true_and, not_exists, not_or, not_lt, not_le] at hno
    apply w713276
    funext c
    obtain ⟨hA1, hA2⟩ := hno c
    have w888057 : (S.Ω : ℤ) ≤ ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by exact_mod_cast hA1
    have w451314 : ((L.A ω ⟨j, hj⟩ c).val : ℤ) + S.Ω < S.N (j + 1) := by exact_mod_cast hA2
    have hs : |w524161 (j + 1) * L.T (j + 1) ω c| ≤ S.Ω := by
      rw [abs_mul, show |w524161 (j + 1)| = 1 by simp [w524161], one_mul]
      exact v776857.w852530 L (j + 1) ω c
    obtain ⟨hs1, w344415⟩ := abs_le.mp hs
    apply w324133 L j ω c <;> rw [w309227 L j hj ω c] <;> linarith
  calc v780494 (fun ω => w967518 S.P (S.w997774 j) (L.X' j ω) ≠ L.H j ω)
      ≤ v780494 (fun ω => ∃ c ∈ (Finset.univ : Finset D),
          (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) := v724198.w344807 hsub
    _ ≤ ∑ c : D, v780494 (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) :=
        w521121 _ (fun c ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω)
    _ ≤ ∑ _c : D, 2 * (S.Ω : ℝ) / S.N (j + 1) := Finset.sum_le_sum fun c _ => w923253 L j hj c
    _ = 2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end w920300.v349236.w785909.Quot
