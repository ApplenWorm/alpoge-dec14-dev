module
public import P.M02642
public import P.M30674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w098394

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {κ m N : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]

omit [∀ i, NeZero (Q i)] in
private theorem w023871 {ρ : ℝ} (hρ : 1 ≤ ρ) (hF : w518834 ρ Q) (j : Fin (m + 1)) :
    (Q (Fin.last m) : ℝ) ≤ Q j := by
  by_cases hj : j = Fin.last m
  · rw [hj]
  · have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
    have h := hF j
    have hmem : Fin.last m ∈ Finset.univ.filter (fun l : Fin (m + 1) => j < l) := by simp [hlt]
    have w240005 := Finset.single_le_sum (f := fun l : Fin (m + 1) =>
      ((l : ℕ).choose j : ℝ) * 3 ^ ((l : ℕ) - j) * Q l * ρ)
      (fun l _ => by positivity) hmem
    have h1 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by exact_mod_cast hlt.le)
    have h2 : (1 : ℝ) ≤ 3 ^ ((Fin.last m : ℕ) - j) := one_le_pow₀ (by norm_num)
    have w307765 : (0 : ℝ) ≤ Q (Fin.last m) := by positivity
    have : (Q (Fin.last m) : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) *
        Q (Fin.last m) * ρ := by
      have h12 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) := by nlinarith
      have h3 := le_mul_of_one_le_left w307765 h12
      have h4 : ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) ≤
          ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) * ρ :=
        le_mul_of_one_le_right (by positivity) hρ
      linarith
    linarith

private theorem w524310 (a : ℤ) (Z : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    w786356 a Z i = Z i + ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℤ) * a ^ ((l : ℕ) - i) * Z l := by
  classical
  simp only [w786356, w846005, Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
  congr 1
  refine (Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl'
    have w713276 := (Finset.mem_erase.1 hl).1
    have hlt : (l : ℕ) < i := lt_of_le_of_ne (by exact_mod_cast hl') (fun h => w713276 (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

omit [∀ i, NeZero (Q i)] in
private theorem w657676 {ρ w223642 : ℝ} (hρ : 1 ≤ ρ) (hF : w518834 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (Z : Fin (m + 1) → ℤ) (w512847 : ∀ l, |(Z l : ℝ)| ≤ w223642) (hb : |(b : ℝ)| * w223642 * ρ ≤ Q (Fin.last m))
    (i : Fin (m + 1)) : |((b * w786356 a Z i : ℤ) : ℝ)| ≤ 2 * Q i / ρ := by
  have w401770 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have w221876 : 0 ≤ w223642 := le_trans (abs_nonneg _) (w512847 0)
  have w457901 : ∀ l, |(b : ℝ)| * w223642 ≤ Q l / ρ := fun l => by
    rw [le_div_iff₀ w401770]; exact hb.trans (w023871 hρ hF l)
  have w213960 : 0 ≤ |(b : ℝ)| * w223642 := mul_nonneg (abs_nonneg _) w221876
  set s := Finset.univ.filter (fun l : Fin (m + 1) => i < l) with hs
  have hsum := hF i
  rw [w524310]
  push_cast
  rw [abs_mul]
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast ha
  have w220495 : ∀ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by
    intro l _
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |(a : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) :=
      pow_le_pow_left₀ (abs_nonneg _) (ha'.trans (by norm_num)) _
    have h2 : |(b : ℝ)| * |(Z l : ℝ)| ≤ Q l / ρ :=
      (mul_le_mul_of_nonneg_left (w512847 l) (abs_nonneg _)).trans (w457901 l)
    have hc0 : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) := by positivity
    calc |(b : ℝ)| * (((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * |(Z l : ℝ)|)
        = ((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * (|(b : ℝ)| * |(Z l : ℝ)|) := by ring
      _ ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (Q l / ρ) := by
        gcongr
      _ = ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by ring
  have hS : |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      Q i / ρ := by
    calc |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
        ≤ |(b : ℝ)| * ∑ l ∈ s, |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := Finset.sum_le_sum w220495
      _ = (∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * ρ) / ρ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      _ ≤ Q i / ρ ^ 2 := by gcongr
      _ ≤ Q i / ρ := by
          gcongr
          · exact le_self_pow₀ hρ (by norm_num)
  have hI : |(b : ℝ)| * |(Z i : ℝ)| ≤ Q i / ρ := (mul_le_mul_of_nonneg_left (w512847 i) (abs_nonneg _)).trans (w457901 i)
  calc |(b : ℝ)| * |(Z i : ℝ) + ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
      ≤ |(b : ℝ)| * (|(Z i : ℝ)| + |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ Q i / ρ + Q i / ρ := by rw [mul_add]; exact add_le_add hI hS
    _ = 2 * Q i / ρ := by ring

theorem w229310 [NeZero N] {ρ w223642 : ℝ} (hρ : 1 ≤ ρ) (hF : w518834 ρ Q) (b : ℤ)
    (hT : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (hb : |(b : ℝ)| * w223642 * ρ ≤ Q (Fin.last m))
    (A : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N) (w611673 : w369767 (v908891 A X)) (α : w536022 κ m) :
    v780494 (fun o => w136914 (fun o => w907778 (A o) α +
             ((b * w877402 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ZMod (Q (Fin.rev α.2)))) o ≠
      b * w877402 𝓔 N (X o) (α.1, Fin.rev α.2) + w136914 (fun o => w907778 (A o) α) o) ≤ 1 / ρ := by
  obtain ⟨hA, -, w333160⟩ := w250976.1 w611673
  have w401770 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hY : w369767 (fun o => A o (α.1, Fin.rev α.2)) :=
    ((w834876 (E := fun β o => A o β)).1 hA).1 (α.1, Fin.rev α.2)
  have hI : Indep (fun o => A o (α.1, Fin.rev α.2)) (fun o => b * w877402 𝓔 N (X o) (α.1, Fin.rev α.2)) :=
    w333160.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * w877402 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ |(b : ℝ)| * w223642 := by
    intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
  have hw := w401992 hY hI hV
  have w332728 : (0 : ℝ) < Q (Fin.rev α.2) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ := w023871 hρ hF (Fin.rev α.2)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [w136914, v156606, w907778, add_comm]
  · rw [div_le_div_iff₀ w332728 w401770, one_mul]
    linarith

theorem w362567 [NeZero N] {ρ w223642 : ℝ} (hρ : 1 ≤ ρ) (hF : w518834 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (hb : |(b : ℝ)| * w223642 * ρ ≤ Q (Fin.last m))
    (A : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N) (w611673 : w369767 (v908891 A X)) (α : w536022 κ m) :
    v780494 (fun o => w136914 (fun o => v516095 a (A o) α +
             ((b * w786356 a (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o ≠
      b * w786356 a (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 + w136914 (fun o => v516095 a (A o) α) o) ≤ 2 / ρ := by
  obtain ⟨hA, -, w333160⟩ := w250976.1 w611673
  have w401770 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hC : w369767 (fun o => v516095 a (A o)) :=
    v477383.w723595 (v477383.w546029 (Equiv.ofBijective _ (w958524 (κ := κ) (Q := Q) a))) A hA
  have hY : w369767 (fun o => v516095 a (A o) α) :=
    ((w834876 (E := fun β o => v516095 a (A o) β)).1 hC).1 α
  have hI : Indep (fun o => v516095 a (A o) α) (fun o => b * w786356 a (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2) :=
    w333160.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * w786356 a (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ℝ)| ≤ 2 * Q α.2 / ρ :=
    fun o => w657676 hρ hF a b ha _ (fun l => hT _ _) hb α.2
  have hw := w401992 hY hI hV
  have w332728 : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [w136914, v156606, add_comm]
  · rw [div_div, mul_comm ρ, ← div_div, mul_div_assoc, div_self w332728.ne', mul_one]

theorem w238702 [NeZero N] {ρ w223642 : ℝ} (hρ : 1 ≤ ρ) (hF : w518834 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (hb : |(b : ℝ)| * w223642 * ρ ≤ Q (Fin.last m))
    (A : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N) (w611673 : w369767 (v908891 A X)) (α : w536022 κ m) :
    v780494 (fun o => w136914 (fun o => v516095 a (w345773 b (A o) (X o)) α) o ≠
      w136914 (fun o => v516095 a (A o) α +
        ((b * w786356 a (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o) ≤ m / ρ := by
  classical
  obtain ⟨hA, -, w333160⟩ := w250976.1 w611673
  have w401770 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  set s := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l) with hs
  let W : Fin (m + 1) → w131897 → Prop := fun l o =>
    (((A o (α.1, l) + ((b * w877402 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ) ≠
      (((A o (α.1, l)).val : ℕ) : ℤ) + b * w877402 𝓔 N (X o) (α.1, l)
  have w062250 : ∀ o, (∀ l ∈ s, ¬ W l o) → v516095 a (w345773 b (A o) (X o)) α =
      v516095 a (A o) α + ((b * w786356 a (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2)) := by
    intro o h
    have hsum : (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) *
        (((A o (α.1, l) + ((b * w877402 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ)) =
        (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * (((A o (α.1, l)).val : ℕ) : ℤ)) +
        b * ∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * w877402 𝓔 N (X o) (α.1, l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := not_not.1 (h l hl)
      rw [hl']
      ring
    simp only [v516095, w345773]
    rw [hsum, w524310]
    push_cast
    ring
  have hW : ∀ l ∈ s, v780494 (W l) ≤ 1 / ρ := by
    intro l _
    have hY : w369767 (fun o => A o (α.1, l)) := ((w834876 (E := fun β o => A o β)).1 hA).1 (α.1, l)
    have hI : Indep (fun o => A o (α.1, l)) (fun o => b * w877402 𝓔 N (X o) (α.1, l)) :=
      w333160.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have hV : ∀ o, |((b * w877402 𝓔 N (X o) (α.1, l) : ℤ) : ℝ)| ≤ |(b : ℝ)| * w223642 := by
      intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
    have hw := v724198.w401992 hY hI hV
    have w332728 : (0 : ℝ) < Q l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQ := w023871 hρ hF l
    refine hw.trans ?_
    rw [div_le_div_iff₀ w332728 w401770, one_mul]
    linarith
  have hcard : (s.card : ℝ) ≤ m := by
    have h1 : s ⊆ Finset.univ.erase α.2 := fun l hl => by
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact_mod_cast (by omega : s.card ≤ m)
  calc v780494 (fun o => w136914 (fun o => v516095 a (w345773 b (A o) (X o)) α) o ≠
        w136914 (fun o => v516095 a (A o) α +
          ((b * w786356 a (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o)
      ≤ w682678.real (⋃ l ∈ s, {o | W l o}) := by
        unfold v780494
        refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at ho
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        by_contra hno
        push Not at hno
        exact ho (by simp only [w136914]; rw [w062250 o hno])
    _ ≤ ∑ l ∈ s, w682678.real {o | W l o} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ s, (1 / ρ) := Finset.sum_le_sum fun l hl => hW l hl
    _ = s.card / ρ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ m / ρ := by gcongr


omit [∀ i, NeZero (Q i)] in
private theorem w366242 (a : ℤ) {B B' : w231710 (κ := κ) Q} (α : w536022 κ m)
    (hhi : ∀ l : Fin (m + 1), α.2 < l → B (α.1, l) = B' (α.1, l)) (h : v516095 a B α = v516095 a B' α) :
    B α = B' α := by
  unfold v516095 at h
  have hs := Finset.sum_congr (s₁ := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l)) rfl
    (f := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ))
    (g := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B' (α.1, l)).val : ℤ))
    (fun l hl => by simp only [hhi l (Finset.mem_filter.1 hl).2])
  rw [hs] at h
  exact add_right_cancel h

theorem w150209 (a b : ℤ) (S : Finset (w536022 κ m)) (x : w799124 𝓔 N) :
    Function.Injective fun A : w231710 (κ := κ) Q => w332587 (v516095 a) (w345773 (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  have hc : ∀ α, w332587 (v516095 a) (w345773 (𝓔 := 𝓔) (N := N) b) S A x α =
      w332587 (v516095 a) (w345773 (𝓔 := 𝓔) (N := N) b) S A' x α := fun α => congrFun h α
  have key : ∀ d : ℕ, ∀ (φ : Fin κ) (l : Fin (m + 1)), m + 1 - d ≤ (l : ℕ) → A (φ, l) = A' (φ, l) := by
    intro d
    induction d with
    | zero => intro φ l hl; exfalso; have := l.2; omega
    | succ d ih =>
      intro φ l hl
      by_cases hl' : m + 1 - d ≤ (l : ℕ)
      · exact ih φ l hl'
      · have hhi : ∀ l' : Fin (m + 1), l < l' → A (φ, l') = A' (φ, l') := fun l' hll' =>
          ih φ l' (by have : (l : ℕ) < l' := hll'; omega)
        have hα := hc (φ, l)
        unfold w332587 at hα
        split_ifs at hα with hS
        · have h1 := w366242 (B := w345773 (𝓔 := 𝓔) (N := N) b A x)
            (B' := w345773 (𝓔 := 𝓔) (N := N) b A' x) a (φ, l)
            (fun l' hll' => by simp only [w345773, hhi l' hll']) hα
          simp only [w345773] at h1
          exact add_right_cancel h1
        · exact w366242 a (φ, l) hhi hα
  funext α
  exact key (m + 1) α.1 α.2 (by omega)

theorem w978129 (b : ℤ) (S : Finset (w536022 κ m)) (x : w799124 𝓔 N) :
    Function.Injective fun A : w231710 (κ := κ) Q => w332587 w907778 (w345773 (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  funext β
  obtain ⟨φ, i⟩ := β
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.rev j := ⟨Fin.rev i, (Fin.rev_rev i).symm⟩
  have hα := congrFun h (φ, j)
  simp only [w332587, w907778, w345773] at hα
  split_ifs at hα
  · exact add_right_cancel hα
  · exact hα

end w920300.w098394
