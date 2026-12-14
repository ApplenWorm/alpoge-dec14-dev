module
public import P.M09698
public import P.M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w798474

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w775159 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun o ho => h o ho)

theorem w278166 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B := by
  unfold v780494
  rw [show {o | A o ∨ B o} = {o | A o} ∪ {o | B o} from Set.ofPred_or]
  exact measureReal_union_le _ _

theorem w521121 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  unfold v780494
  rw [show {o | ∃ i, A i o} = ⋃ i, {o | A i o} by ext; simp]
  exact measureReal_iUnion_fintype_le _

theorem w857180 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : w932335.v780494 P ≤ (s.card : ℝ) / n := by
  classical
  unfold w932335.v780494
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem w834046 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) {D : ℝ} (hD : 0 ≤ D) :
    v780494 (fun o => ((X o).val : ℝ) < D ∨ (q : ℝ) - D ≤ (X o).val) ≤ 2 * (D + 1) / q := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℕ := ⌈D⌉₊ with hc
  have w643909 : (c : ℝ) < D + 1 := Nat.ceil_lt_add_one hD
  have w058356 : D ≤ c := Nat.le_ceil D
  rw [w063112.w134808 hX (fun y => (y.val : ℝ) < D ∨ (q : ℝ) - D ≤ y.val)]
  refine le_trans (w857180 (Finset.range c ∪ Finset.Ico (q - c) q) ?_) ?_
  · intro y hy
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by exact_mod_cast hy.trans_le w058356))
    · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt y⟩)
      have : (q : ℝ) ≤ y.val + c := by linarith
      have : q ≤ y.val + c := by exact_mod_cast this
      omega
  · have hcard : ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) ≤ 2 * c := by
      have h1 := Finset.card_union_le (Finset.range c) (Finset.Ico (q - c) q)
      rw [Finset.card_range, Nat.card_Ico] at h1
      have h2 : c + (q - (q - c)) ≤ 2 * c := by omega
      exact_mod_cast h1.trans h2
    calc ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) / q ≤ 2 * c / q :=
          div_le_div_of_nonneg_right hcard hq.le
      _ ≤ 2 * (D + 1) / q := by gcongr

def w458986 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (b : ℤ) (X : w231710 (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l), ((l : ℕ).choose i : ℤ) * b ^ ((l : ℕ) - i) *
    ((X (k, l)).val : ℤ)

theorem w174723 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 ≤ K)
    (hF : w518834 K Q) {b : ℤ} (hb : |b| ≤ 2) (X : w231710 (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) :
    K * |((w458986 b X k i : ℤ) : ℝ)| ≤ Q i := by
  have hb' : |(b : ℝ)| ≤ 3 := by
    have : ((|b| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hb
    rw [← Int.cast_abs]; linarith
  have habs : |((w458986 b X k i : ℤ) : ℝ)| ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by
    unfold w458986
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have w573381 : (((X (k, l)).val : ℕ) : ℝ) ≤ Q l := by exact_mod_cast (ZMod.val_lt (X (k, l))).le
    have hp : |(b : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) := pow_le_pow_left₀ (abs_nonneg _) hb' _
    gcongr
  calc K * |((w458986 b X k i : ℤ) : ℝ)|
      ≤ K * ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := mul_le_mul_of_nonneg_left habs hK
    _ = ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ Q i := hF i

theorem w706434 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : w231710 (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) :
    v516095 b X (k, i) = ((((X (k, i)).val : ℤ) + w458986 b X k i : ℤ) : ZMod (Q i)) := by
  simp only [v516095, w458986]
  push_cast
  simp

theorem w443842 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : w231710 (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) (h0 : 0 ≤ ((X (k, i)).val : ℤ) + w458986 b X k i)
    (h1 : ((X (k, i)).val : ℤ) + w458986 b X k i < Q i) :
    ((v516095 b X (k, i)).val : ℤ) = ((X (k, i)).val : ℤ) + w458986 b X k i := by
  rw [w706434, ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem w090263 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : w518834 K Q) {b : ℤ} (hb : |b| ≤ 2) {B : w131897 → w231710 (κ := κ) Q} (hB : w369767 B) (k : Fin κ)
    (i : Fin (m + 1)) :
    v780494 (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + w458986 b (B o) k i ∧
      ((B o (k, i)).val : ℤ) + w458986 b (B o) k i < Q i)) ≤ 2 / K + 2 / Q i := by
  have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hBc : w369767 fun o => B o (k, i) := (w834876.1 hB).1 (k, i)
  have hD : 0 ≤ (Q i : ℝ) / K := div_nonneg hQ.le hK.le
  calc _ ≤ v780494 (fun o => (((B o (k, i)).val : ℕ) : ℝ) < (Q i : ℝ) / K ∨
        (Q i : ℝ) - (Q i : ℝ) / K ≤ (((B o (k, i)).val : ℕ) : ℝ)) := by
        refine w775159 fun o ho => ?_
        have hs := w174723 hK.le hF hb (B o) k i
        have hs' : |((w458986 b (B o) k i : ℤ) : ℝ)| ≤ (Q i : ℝ) / K := by
          rw [le_div_iff₀ hK]; linarith
        have hab := abs_le.mp hs'
        by_contra hc
        push Not at hc
        apply ho
        constructor
        · have : (0 : ℝ) ≤ (((B o (k, i)).val : ℕ) : ℝ) + ((w458986 b (B o) k i : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        · have : (((B o (k, i)).val : ℕ) : ℝ) + ((w458986 b (B o) k i : ℤ) : ℝ) < Q i := by linarith
          exact_mod_cast this
    _ ≤ 2 * ((Q i : ℝ) / K + 1) / Q i := w834046 hBc hD
    _ = 2 / K + 2 / Q i := by field_simp

theorem w973653 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : w518834 K Q) {b : ℤ} (hb : |b| ≤ 2) {B : w131897 → w231710 (κ := κ) Q} (hB : w369767 B) {M : ℕ} [NeZero M]
    {τ : ℝ} {E : w536022 κ m → w131897 → ZMod M} (hE : w098394 τ E (fun α o => ((B o α).val : ℤ))) (k : Fin κ)
    (i : Fin (m + 1)) :
    v780494 (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) (k, i) ≠
             w398963 M (w136914 fun o => v516095 b (B o) (k, i)) o) ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
  classical
  calc _ ≤ v780494 (fun o => (∃ l : Fin (m + 1), E (k, l) o ≠ w398963 M (fun o => ((B o (k, l)).val : ℤ)) o) ∨
        ¬ (0 ≤ ((B o (k, i)).val : ℤ) + w458986 b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + w458986 b (B o) k i < Q i)) := by
        refine w775159 fun o ho => ?_
        by_contra hc
        push Not at hc
        obtain ⟨hl, h0, h1⟩ := hc
        apply ho
        simp only [w398963] at hl
        simp only [w398963, w136914]
        rw [w443842 b (B o) k i h0 h1, w706434 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) k i]
        simp only [w458986]
        push_cast
        simp [hl]
    _ ≤ v780494 (fun o => ∃ l : Fin (m + 1), E (k, l) o ≠ w398963 M (fun o => ((B o (k, l)).val : ℤ)) o) +
        v780494 (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + w458986 b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + w458986 b (B o) k i < Q i)) := w278166 _ _
    _ ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
        gcongr
        · refine (w521121 _).trans ?_
          calc ∑ l : Fin (m + 1), v780494 (fun o => E (k, l) o ≠ w398963 M (fun o => ((B o (k, l)).val : ℤ)) o)
              ≤ ∑ _l : Fin (m + 1), τ := Finset.sum_le_sum fun l _ => hE.2 (k, l)
            _ = (m + 1) * τ := by simp
        · exact w090263 hK hF hb hB k i

end w920300.w798474
