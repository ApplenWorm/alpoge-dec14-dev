module
public import P.M23106
public import P.M35967

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

def w935068.erase {g' M : ℕ} (j : Fin (g' + 1)) (a : w935068 (g' + 1) M) : w935068 g' M :=
  (a.1 ∘ j.succAbove, a.2 ∘ j.succAbove)

def w486741 {g' : ℕ} (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) :
    Matrix (Fin g') (Fin g') ℂ :=
  τ.submatrix j.succAbove j.succAbove

def w212434 {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ)
    (a : w935068 (g' + 1) M) : ℂ :=
  if (a.1 j : ℕ) = 0 then w667951 M (w486741 j τ) (a.erase j) else 0

private theorem w465592 {g' : ℕ} (j : Fin (g' + 1))
    (Y : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℝ) (x : Fin g' → ℝ) :
    (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) =
      x ⬝ᵥ Y.submatrix j.succAbove j.succAbove *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_succAbove _ j]

theorem w149763.w486741 {g' : ℕ} {c : ℝ} {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : w149763 c τ) (j : Fin (g' + 1)) : w149763 c (w486741 j τ) := by
  obtain ⟨⟨hsym, hpos⟩, hq, hd, ho⟩ := hτ
  have w428092 : (w439130.w611278.w486741 j τ).map Complex.im =
      (τ.map Complex.im).submatrix j.succAbove j.succAbove := rfl
  refine ⟨⟨hsym.submatrix _, ?_⟩, fun x => ?_, fun i => hd _, fun i k => ho _ _⟩
  · rw [w428092]
    exact hpos.submatrix Fin.succAbove_right_injective
  · have h := hq (Fin.insertNth j 0 x)
    rw [w428092, ← w465592]
    refine le_of_eq_of_le ?_ h
    simp [Fin.sum_univ_succAbove _ j, w439130.w611278.w486741]

private theorem w012759 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a : w935068 g M) :
    w667951 M τ a = ∑' n : Fin g → ℤ, w745677 τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) := by
  rw [w667951, w639509, w970752, w909634]
  refine tsum_congr fun n => ?_
  simp [w223043]

private theorem w640123 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (a : w935068 g M) :
    Summable fun n : Fin g → ℤ => ‖w745677 τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M)‖ := by
  refine (w153136 0 hτ (fun k => ((a.1 k : ℕ) : ℝ) / M)
    (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))).congr fun n => ?_
  simp [w223043]

private theorem w576109 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (b u : Fin g → ℝ) :
    ‖w745677 τ (fun k => (b k : ℂ)) u‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u)) := by
  rw [w632444]
  simp [Complex.ofReal_im]

private theorem w259299 {g' : ℕ} (j : Fin (g' + 1))
    (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) (z : Fin (g' + 1) → ℂ) {u : Fin (g' + 1) → ℝ}
    (hu : u j = 0) : w745677 τ z u = w745677 (w486741 j τ) (z ∘ j.succAbove) (u ∘ j.succAbove) := by
  simp [w745677, dotProduct, mulVec, Fin.sum_univ_succAbove _ j, hu, w486741]

private theorem w698256 {g : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => Real.exp (-δ * ∑ k, ((n k : ℝ) + A k) ^ 2) := by
  refine (w542500 0 hδ one_ne_zero 0 A).congr fun n => ?_
  have h : ∑ k, (A k + 1 * (n k : ℝ)) ^ 2 = ∑ k, ((n k : ℝ) + A k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  simp

private theorem w499478 {g M : ℕ} {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w149763 c τ) (b u : Fin g → ℝ) (j : Fin g) (hj : 1 / (M : ℝ) ≤ |u j|) :
    ‖w745677 τ (fun k => (b k : ℂ)) u‖ ≤
      Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) *
        Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, u k ^ 2) := by
  rw [w576109, ← Real.exp_add, Real.exp_le_exp]
  have hY := hτ.2.1 u
  have hd := hτ.2.2.1
  have hpi := Real.pi_pos
  have w574596 : 0 ≤ (τ j j).im := hc.le.trans (hd j)
  have h1 : (τ j j).im * u j ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 :=
    Finset.single_le_sum (f := fun k => (τ k k).im * u k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (hd k)) (sq_nonneg _)) (Finset.mem_univ j)
  have h2 : c * ∑ k, u k ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _)
  have h3 : 1 / (M : ℝ) ^ 2 ≤ u j ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hj 2
    simpa [div_pow, sq_abs] using this
  have h4 : (τ j j).im / M ^ 2 ≤ (τ j j).im * u j ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h3 w574596
  have hpc : 0 ≤ Real.pi * c / 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hY hpi.le
  have e2 := mul_le_mul_of_nonneg_left (h4.trans h1) hpc
  have w694113 := mul_le_mul_of_nonneg_left h2 hpc
  have hrw : -(Real.pi * c / 2) * (τ j j).im / (M : ℝ) ^ 2 =
      -((Real.pi * c / 2) * ((τ j j).im / M ^ 2)) := by ring
  rw [hrw]
  nlinarith

private theorem w047388 {ι : Type*} {F : ι → ℂ} {G : ι → ℝ} (hG : Summable G) (E : ℝ)
    (hF : ∀ n, ‖F n‖ ≤ E * G n) : ‖∑' n, F n‖ ≤ E * ∑' n, G n := by
  have hs : Summable fun n => ‖F n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hF (hG.mul_left E)
  calc ‖∑' n, F n‖ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, E * G n := hs.tsum_le_tsum hF (hG.mul_left E)
    _ = E * ∑' n, G n := tsum_mul_left

private theorem w605694 {M a : ℕ} (ha0 : a ≠ 0) (haM : a < M) (m : ℤ) :
    1 / (M : ℝ) ≤ |(m : ℝ) + (a : ℝ) / M| := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le a) haM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have w713276 : (M : ℤ) * m + (a : ℤ) ≠ 0 := by
    intro h
    have hlt : (a : ℤ) < M := by exact_mod_cast haM
    have hpos : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · nlinarith
  have h1 : (1 : ℝ) ≤ |(((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs w713276
  have h2 : (m : ℝ) + (a : ℝ) / M = (((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ) / M := by
    push_cast
    field_simp
  rw [h2, abs_div, abs_of_pos hMr]
  exact div_le_div_of_nonneg_right h1 hMr.le

theorem w407247 (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∃ C : ℝ, ∀ τ, w149763 c τ → ∀ (j : Fin (g' + 1))
      (a : w935068 (g' + 1) M),
        ‖w667951 M τ a - w212434 M j τ a‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  classical
  refine ⟨Real.pi * c / 2, by positivity, fun M hM => ?_⟩
  have hδ : 0 < Real.pi * c ^ 2 / 2 := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set S : w935068 (g' + 1) M → ℝ := fun a => ∑' n : Fin (g' + 1) → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2) with w677583
  refine ⟨∑ a, S a, fun τ hτ j a => ?_⟩
  set E := Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) with hE
  have hG := w698256 hδ fun k => ((a.1 k : ℕ) : ℝ) / M
  have hS : S a ≤ ∑ a, S a :=
    Finset.single_le_sum (f := S) (fun a _ => tsum_nonneg fun n => (Real.exp_pos _).le) (Finset.mem_univ a)
  have hfin : ∀ F : (Fin (g' + 1) → ℤ) → ℂ, (∀ n, ‖F n‖ ≤ E *
      Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2)) →
      ‖∑' n, F n‖ ≤ (∑ a, S a) * E := fun F hF =>
    (w047388 hG E hF).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le)
  have hf := w640123 hτ.1 a
  rw [w012759]
  by_cases ha : (a.1 j : ℕ) = 0
  ·
    set f : (Fin (g' + 1) → ℤ) → ℂ := fun n => w745677 τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) with w388461
    have w795580 : w212434 M j τ a = ∑' n, if n j = 0 then f n else 0 := by
      simp only [w212434, ha, ↓reduceIte]
      rw [w012759]
      have hinj : Function.Injective fun m : Fin g' → ℤ => (Fin.insertNth j 0 m : Fin (g' + 1) → ℤ) := by
        intro m m' h
        funext i
        simpa using congrFun h (j.succAbove i)
      rw [← hinj.tsum_eq]
      · refine tsum_congr fun m => ?_
        simp only [Fin.insertNth_apply_same, ↓reduceIte, w388461]
        rw [w259299 j τ _ (by simp [ha])]
        congr 1
        funext i
        simp [w935068.erase]
      · intro n hn
        have h0 : n j = 0 := by
          by_contra h
          exact hn (by simp [h])
        refine ⟨Fin.removeNth j n, ?_⟩
        simp only [Fin.insertNth_removeNth, ← h0, Function.update_eq_self]
    have hs1 : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then f n else 0 :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [w388461])
    have w344415 : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then 0 else f n :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [w388461])
    have hsplit : ∑' n, f n = (∑' n, if n j = 0 then f n else 0) + ∑' n, if n j = 0 then 0 else f n := by
      rw [← hs1.tsum_add w344415]
      exact tsum_congr fun n => by split_ifs <;> simp
    rw [w795580, hsplit, add_sub_cancel_left]
    refine hfin _ fun n => ?_
    split_ifs with hn
    · simp only [norm_zero]
      positivity
    · refine w499478 hc hτ _ _ j ?_
      have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h2 : 1 / (M : ℝ) ≤ 1 := (div_le_one hMr).mpr (by exact_mod_cast hM)
      simpa [ha] using h2.trans h1
  ·
    simp only [w212434, ha, ↓reduceIte, sub_zero]
    exact hfin _ fun n => w499478 hc hτ _ _ j
      (w605694 ha (a.1 j).isLt (n j))

theorem w420733 {g M : ℕ} {c : ℝ} (hM : 2 ≤ M) (hA : w396858 g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → ∃ a : w935068 g M, 1 / 2 ≤ ‖w667951 M τ a‖ := by
  intro τ hτ
  have hδ : 1 / (w586235 g : ℝ) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ w586235 g := by exact_mod_cast w899859 g
    rw [div_le_one (by linarith)]
    linarith
  have w624850 : w168131 g c 1 M := (hA g le_rfl).1.mono hδ
  have w646646 : 0 < M := by omega
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨l, hl, hL⟩ := w490293 w646646 (0 : Fin g → ℤ)
  have hd := w624850 τ hτ 0 (by simp) 0 (by simp)
  have hθ : (w223043 0 fun j => ((0 : Fin g → ℤ) j : ℝ) / M) *
      w745677 τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [w223043, w745677]
  have w425588 : w745677 τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [w745677]
  rw [hθ, w425588, norm_one, mul_one, hL 0 τ hτ.1 0] at hd
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  have hsum : ‖∑ a, l a * w970752 0 M τ 0 a‖ ≤ 1 / 2 := by
    calc ‖∑ a, l a * w970752 0 M τ 0 a‖ ≤ ∑ a, ‖l a‖ * ‖w970752 0 M τ 0 a‖ :=
          (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ∑ a, ‖l a‖ * (1 / 2) := Finset.sum_le_sum fun a _ => by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← w639509]
          exact (hneg a).le
      _ = (∑ a, ‖l a‖) * (1 / 2) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 / 2) := by gcongr
      _ = 1 / 2 := one_mul _
  have w740289 : 1 / (M : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have w631905 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * w970752 0 M τ 0 a)
  rw [norm_sub_rev, norm_one] at w631905
  linarith

theorem w518869 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
      ∃ a : w935068 g M, 1 / 2 ≤ ‖w667951 M τ a‖ := by
  obtain ⟨M₀, w140021⟩ := w624611 g hc
  exact ⟨max M₀ 2, fun M hM =>
    w420733 ((le_max_right M₀ 2).trans hM) (w140021 M ((le_max_left M₀ 2).trans hM))⟩

end w439130.w611278
