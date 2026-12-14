import P.M89658

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

private theorem w763970 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (w168457 x) := by
  unfold w168457
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem w082997 {A : v166225} {C : Type} (ω : C → A.v129527) (h : ∃ b, ω b = 1)
    (P : A.w682678) : w999350 P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold w999350 w012146
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem w940624 {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (w387121 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have w694113 : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have w033666 : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have w574061 : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [w574061, w033666]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem w699163 (w230033 : w246908) (w361885 : w490509) {A : v166225} {n : ℕ}
    (L : w140411 A n) (hU : L.v502187) {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.v129527) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (w619423 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (w513829 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (w302414 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (w641463 : 4 * D ≤ L.U * L.J)
    (h0 : L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (w286084 (fun _ : Unit => w733528 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (w286084 (fun _ : Unit => w733528 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
  have w501697 : w168457 (1 : A.v129527) ≤ L.J := by
    have h1 := (w230033 (1 : A.v129527) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have w560680 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have w697661 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k w482805 =>
    intro hk
    have w942730 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have w762278 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) w697661
      linarith
    have w732115 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) w697661
      linarith
    have h := w361885 L hU hbase (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (w286084 (fun _ : Unit => w733528 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [w560680]; omega, w619423, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg w762278]; linarith, by omega⟩
      (by rw [w560680]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero w501697 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (w482805 (by omega))
    · have w500772 : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
        · simp [Function.update]
      rw [w500772] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [w582376] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [v489398, w286084, Pi.single_apply, w733528]

private theorem w707663 (w832024 : w684710) {A : v166225} {n : ℕ} (L : w140411 A n)
    (hU : L.v502187) {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.v129527) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (w619423 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (w286084 (fun _ : Unit => w733528 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.w564828 (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have w560680 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have w908846 := ((w832024 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((w832024 L hU _ _ _ _ _).2 w908846).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [v489398, Fintype.sum_sum_type, w286084])
    w619423 (by rw [w560680]; omega) (by intro; simp; omega) (by simp; omega)

private theorem w348402 {A : v166225} {n : ℕ} (L : w140411 A n) (hU : L.v502187) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have w011666 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.w883062.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have w911673 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨w011666, by exact_mod_cast hU.w883062.2.1, by exact_mod_cast hU.w883062.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

theorem w741375 : w640704 := by
  intro w230033 w585495 w735582 w952475 w361885 w293191 w832024 A n L hU H T G c₀ w222996 C _ _ ω z w313712
    hω hcard hxz hzJ
  obtain ⟨w011666, hn1, w446949, hUx, hJx, w299055⟩ := w348402 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have w632629 : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have w524057 : 0 ≤ w848556 A.F := (w230033 (1 : A.v129527) 1).2.2.2.2.2.2.2.1
  have w504689 : 4 * H ≤ L.J := w222996.size.1
  have w404670 : 0 ≤ T := w222996.size.2.1
  have w370334 : 4 * ((n : ℝ) ^ 5 * w740804 A.F + w848556 A.F + 2 * T) ≤ L.J :=
    w222996.size.2.2.1
  have w317364 : 0 ≤ (n : ℝ) ^ 5 * w740804 A.F := mul_nonneg (by positivity) w222996.size.2.2.2
  have w143865 : 0 < n := hU.w883062.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := w222996.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have w509288 : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [w222996.count.2]
  have w248974 : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have w824796 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have w560680 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have w349006 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have w663348 : ∀ I : Finset (Fin G.r), L.x ≤ w582376 L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (w349006 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (w349006 I) hx0
    unfold w582376
    nlinarith
  have w619423 : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [w663348 I, hxz]
  have w501697 : w168457 (1 : A.v129527) ≤ L.J := by
    have h1 := (w230033 (1 : A.v129527) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [w248974]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (w832024 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (w082997 ω w313712)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have w627974 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := w293191 L hU G c₀ w222996 (j + 1) hj
    rw [w824796] at hX
    have w493926 : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * w740804 A.F + w848556 A.F + 2 * T with hE
    set w565759 := L.J - z - w848556 A.F - T - (4 * (G.r : ℝ) + 3) * L.x with w290384
    have w609218 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have w066147 : L.U ^ 15 * L.x ≤ w565759 := by linarith
    have w064063 : w565759 ≤ 2 * L.J := by linarith
    have w387121 : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have w975856 := w735582 L hU (w582376 L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => w733528 G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      w565759 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.v129527) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : w168457 ((N : A.v129527) * ω b) ≤ w565759 + w848556 A.F := by
            have h1 := (w230033 (N : A.v129527) (ω b)).2.2.1
            have h2 := (w230033 (1 : A.v129527) 1).2.2.2.2.2.2.1 N w565759 (by linarith [w066147]) hN
            linarith [hω b]
          exact w940624 (hwt I) ((w763970 _).trans (Real.exp_le_exp.mpr hlh)) w290384 w387121
            (by linarith) (w349006 I)
        · have h1 : v489398 (fun _ : Unit => w733528 G.s ∅) α c = (N : A.v129527) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have w273250 := mul_le_mul_of_nonneg_right w446949 w632629
    have w567046 := mul_le_mul_of_nonneg_right hn1 w632629
    have w653611 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * w740804 A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * w740804 A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right w627974 w632629]
    have w332046 : z + E ≤ L.J / 2 := by linarith
    have w213730 : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have w060523 : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) w332046 (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * w740804 A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (w286084 (fun _ : Unit => w733528 G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * w740804 A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((w832024 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, w619423, ?_, ?_, ?_⟩
      · rw [w560680]
        omega
      · refine ((w585495 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have w313145 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.w630835 ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold w140411.w630835
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg w653611 w213730)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have w721042 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold w140411.top
        linarith
      · omega
    have w162100 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * w740804 A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg w653611 w213730
    have w169087 := w952475 L hU (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (w286084 (fun _ : Unit => w733528 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) w565759
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * w740804 A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [w560680]; omega, w619423,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg w162100]; exact hDs, by omega⟩ rfl w975856 w066147 w064063 hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at w169087
    have w319989 : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * w740804 A.F + T) +
        (j : ℝ) * (z + E) - w565759 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [w290384, hE]
      push_cast
      ring
    have w457781 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have w800715 := w699163 w230033 w361885 L hU G w222996.base.1 ω z _ _ j (by omega) w619423 hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [w319989]; exact w457781)
      (by linarith) w169087 j le_rfl
    have w329077 := w707663 w832024 L hU G ω z _ _ j (by omega) w619423 hj (by omega) w800715
    have hsub := ((w832024 L hU _ _ _ _ _).2 w329077).2.1
    refine ((w832024 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have w687945 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at w319989 ⊢
    linarith

end w439130.w906888.w682013.v992012
