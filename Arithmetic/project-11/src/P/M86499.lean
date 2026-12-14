import P.M23956
import P.M63113
import P.M58324

open scoped NNReal BigOperators
noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

def w310819 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w453574 d n)
  (j : Fin n) (z : ℝ), W.w954426 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (w757149 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.w152852 y ∧ w904492.w327685 y ⌊W.w954426 ^ (W.w156421 + 5)⌋₊) ∧
    w381683 d W.w888671 W.w156421 W.w108272 W.scale
      (w927159 W.scale W.w847019) W.w515110 j z (w080701.v339805 z 0) y w757149 err

def w770491 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w453574 d n)
  (j : Fin n) (z : ℝ), W.w954426 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.w152852 y ∧ w904492.w327685 y W.w854715 ∧
    d.D y ≤ (1 + W.w355152) * ((j : ℕ) + 1) * w927159 W.scale W.w847019 * z + W.w192396 ∧
    (B.card : ℝ) ≤ 2 * W.w954426⁻¹ ^ 3 * w473136 W.scale + 2 * W.scale ^ 4 ∧
    ∀ P ∈ w515762 W.scale, P ∉ B →
      ∃ E, w239044 ((P : ℕ) ^ n) (fun _ : Unit => w080701.v339805 z 0) E (W.scale⁻¹ ^ 4) ∧
        dist (A.w420401 P y) (W.w515110 P E (Pi.single ((), j) 1)) ≤ W.w262189

def w446107 : Prop := w310819 → w770491

namespace w453574
variable {A : v746865} {d : v622112 A} {n : ℕ} (W : w453574 d n)

private theorem w730705 : 11 * (n : ℝ) + 20 ≤ Real.log W.scale := W.w865349.w959163.2.1

private theorem w255816 : 20 ≤ Real.log W.scale := by
  linarith [W.w730705, (n.cast_nonneg : (0 : ℝ) ≤ n)]

end w453574

theorem w164016 : w310819 := by
  intro A d n W j z hz hz'
  have ht := W.w255816
  have hC : (W.w108272 : ℝ) * Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.w865349.w959163.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.w647818.w119324 W.w872210 j hC hz'
    (w080701.w355114 (by linarith [W.w865349.w310904])
      (le_trans (sq_nonneg _) hz) 0)

private theorem w408988 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (w513829 : t ^ (10 * (b + 30)) ≤ J)
    (k : ℕ) (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have w306891 : (16 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := by gcongr
    _ = t ^ (k + 4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans w513829

private theorem w379715 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ}
    (hη : 0 < v066965 J ∧ v066965 J < 1 / 4) (hmem : ∀ l ∈ Λ, 0 < l ∧ w080701.v579514 (v066965 J) l ≤ t ^ b)
    (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ w927159 J Λ ∧ w927159 J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨w458178, w387727⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ w080701.lo (v066965 J) l ∧ w080701.lo (v066965 J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold w080701.v579514 at h1
    unfold w080701.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have w721472 : 0 ≤ w080701.v489123 (v066965 J) ∧ w080701.v489123 (v066965 J) ≤ 1 := by
    unfold w080701.v489123
    have hpos : 0 < 1 - v066965 J / 4 := by linarith
    have hr : 0 < (1 + v066965 J / 2) / (1 - v066965 J / 4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2 : (1 + v066965 J / 2) / (1 - v066965 J / 4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) w721472.1, ?_⟩
  calc w927159 J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) w721472.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := by gcongr
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

private theorem w945282 {t J κ z c x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (w513829 : 20 ≤ J)
    (w333658 : 0 ≤ z) (hz : z ≤ 2 * J) (w336326 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x)
    (hx : x + 1 ≤ t) (hc : c ≤ t ^ 2) (hC : t ^ C ≤ J) (hb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3 : ℝ) = √(3 ^ 2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1 : (1 + 3 / √t) * (x + 1) * κ * z ≤ 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) := by
    gcongr
    linarith
  have e2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) := by
    gcongr
  have w456038 := w408988 ht hb (2 * b + 3) (by omega)
  have w475049 := w408988 ht hb (b + 2) (by omega)
  have w303567 := w408988 ht hb (2 * b + 14) (by omega)
  have w674330 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have w399631 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  nlinarith

private theorem w943679 {J z : ℝ} {n p : ℕ} (w513829 : 20 ≤ J)
    (ht : 11 * (n : ℝ) + 20 ≤ Real.log J) (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have w632629 : 0 < J := by linarith
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp' : ((p ^ n : ℕ) : ℝ) ≤ J ^ (11 * n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p : ℝ) ≤ 2 * J ^ 10 := hp
      _ ≤ J * J ^ 10 := by gcongr; linarith
      _ = J ^ 11 := by ring
  have w354342 : J ^ (11 * n + 5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos w632629, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2 * ((p ^ n : ℕ) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by gcongr; linarith
    _ = J ^ (11 * n + 5) := by ring
    _ ≤ Real.exp z := w354342

private theorem w773803 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b)
    (w513829 : t ^ (10 * (b + 30)) ≤ J) (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤
      2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have w957859 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := w408988 ht w513829 (b + 5) (by omega)
  have hJ1 : 1 ≤ J := by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := t) (n := b + 5) (by linarith)]
  have hs : 8 * t ^ (b + 5) * e ≤ 1 :=
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [w957859]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem w358626 (S : Finset Nat.Primes) {f : Nat.Primes → ℝ}
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (h : ∑ P ∈ S, f P * Real.log (P : ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * ε ≤ 2 * T := by
  have w463900 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card : ℝ) * ε
      = 2 * ((S.filter fun P => ε < f P).card • (ε * (1 / 2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log (P : ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (w992336.w380607 P.2) (by norm_num) (hf P)
    _ ≤ 2 * T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (w463900 P)).trans h

private theorem w414771 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ w515762 J) : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem w564563 : w446107 := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, w757149, err, ⟨fin, w501155⟩, sl⟩ := hL W j z hz hz'
  have hl := W.w865349
  have ht := W.w255816
  simp only [w453574.w355152, w453574.w192396, w453574.w262189,
    w453574.w954426] at hz ⊢
  have w632629 : 0 < W.scale := by linarith [hl.w310904]
  have w333658 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ w927159 W.scale W.w847019 ∧ _ :=
    w379715 (w684300 W.w647818.w865349) W.w647818.mem W.w647818.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.scale := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.w730705]
  have hH := w945282 ht hl.w310904 w333658 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.w959163.2.2 hl.w972475 hl.w845750
  have hsum := w358626 (w515762 W.scale) sl.w354834
    (T := W.scale ^ 2) (ε := W.scale⁻¹ ^ 2)
    (by linarith [sl.height (w515762 W.scale), d.w285291 fin])
  have w657095 : (((w515762 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) ≤
      2 * W.scale ^ 4 :=
    calc _ = (((w515762 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) *
          W.scale⁻¹ ^ 2 * W.scale ^ 2 := by field_simp
      _ ≤ 2 * W.scale ^ 2 * W.scale ^ 2 := by gcongr
      _ = 2 * W.scale ^ 4 := by ring
  have w373821 : (((w515762 W.scale).filter fun P : Nat.Primes => P.1 ∈ w757149).card : ℝ) ≤
      w757149.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (w515762 W.scale).filter fun P => P.1 ∈ w757149 ∨ W.scale⁻¹ ^ 2 < err P, fin, w501155,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (w373821.trans sl.w057403) w657095)
  · intro P hP w982678
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at w982678
    obtain ⟨h1, h2⟩ := w414771 hP
    obtain ⟨E, hE, w655835⟩ := w651118 z ((P : ℕ) ^ n)
    have hat := (w655835 w333658).trans (w943679 hl.w310904 W.w730705 hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 w982678.1 E hE hat).trans
      (w773803 ht hl.w376248 hl.w845750 (sl.w354834 P) w982678.2)⟩

end w403962
