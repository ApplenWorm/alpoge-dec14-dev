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
    (hY : Y + z + f + T + (4 * r + 3) * x ≤ J) (w387121 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) ≤
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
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

private theorem w514858 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact w514858 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem w294534 (m r : ℕ) : Fintype.card (w489830 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (w489830 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := w514858 r m

section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ}
  (Φ : w579768 s m ℓ H T)

private theorem w482116 : ∑ I : w399436 Φ, w667055 Φ I ≤ m * (r + 1) ^ m := by
  calc ∑ I : w399436 Φ, w667055 Φ I ≤ ∑ _I : w399436 Φ, m :=
        Finset.sum_le_sum fun I _ => Nat.sub_le _ _
    _ = Fintype.card (w399436 Φ) * m := by simp
    _ ≤ (r + 1) ^ m * m :=
        Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (w294534 m r))
    _ = m * (r + 1) ^ m := mul_comm _ _

private theorem w479397 (z : Finset (Fin r) → ℝ) (hz : ∀ I, 0 ≤ z I) :
    0 ≤ w391368 Φ z :=
  Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hz _)

private theorem w491170 (z : Finset (Fin r) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ I, z I ≤ b) :
    w391368 Φ z ≤ ((m * (r + 1) ^ m : ℕ) : ℝ) * b := by
  calc w391368 Φ z ≤ ∑ I : w399436 Φ, (w667055 Φ I : ℝ) * b :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hz _) (Nat.cast_nonneg _)
    _ = ((∑ I : w399436 Φ, w667055 Φ I : ℕ) : ℝ) * b := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast w482116 Φ) hb

private theorem w785797 (I : w399436 Φ) : w396685 Φ I ∅ = 0 := by
  unfold w396685
  refine Finset.sum_eq_zero fun I' _ => ?_
  have h1 : ¬ I'.1 ⊆ ∅ := by
    intro h
    have h2 := I'.2.1
    rw [Finset.subset_empty.mp h] at h2
    simp at h2
  simp [w733528, h1]

private theorem w280361 (I : w399436 Φ) (c : Finset (Fin r) → ℤ) :
    ∑ J, w396685 Φ I J * (c J : 𝓞 F) = w246914 s Φ.g I.1 c := by
  unfold w396685 w246914
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem w999342 (j : ℕ) :
    (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055 Φ)) fun _ : Unit => j) ∘
      Equiv.swap (Sum.inl (Sum.inl ()) : (Unit ⊕ w399436 Φ) ⊕ Unit) (Sum.inr ()) =
      Sum.elim (Sum.elim (fun _ : Unit => j) (w667055 Φ)) fun _ : Unit => j + 1 := by
  funext β
  rcases β with (⟨⟩ | I) | ⟨⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr]

end Flag

private theorem w699163 (w230033 : w246908) (w361885 : w490509) {A : v166225} {n : ℕ}
    (L : w140411 A n) (hU : L.v502187) {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {m : ℕ} (Φ : w579768 G.s m G.ℓ H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.v129527) (z : C → ℝ) (D : ℝ) (c j : ℕ)
    (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (w619423 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z l)
    (w472461 : ∀ I, w667055 Φ I ≤ n) (hj : j + 1 ≤ n)
    (hsum : j + ∑ I, w667055 Φ I + (j + 1) + 2 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (w513829 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (w302414 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (w641463 : 4 * D ≤ L.U * L.J)
    (h0 : L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z)
      (w286084 (Sum.elim (fun _ : Unit => w733528 G.s ∅) (w396685 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j) (w667055 Φ)) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z)
      (w286084 (Sum.elim (fun _ : Unit => w733528 G.s ∅) (w396685 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (w667055 Φ)) fun _ : Unit => j + 1)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k) := by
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
    have h := w361885 L hU hbase (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z)
      (w286084 (Sum.elim (fun _ : Unit => w733528 G.s ∅) (w396685 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (w667055 Φ)) fun _ : Unit => j + 1)
      (.inl (.inl ())) 1 (L.J - 5 * L.x) (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [w560680]; omega, w619423, by
        rintro ((⟨⟩ | I) | ⟨⟩)
        · simp only [Sum.elim_inl]
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact w472461 I
        · simp only [Sum.elim_inr]
          omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg w762278]; linarith, by omega⟩
      (by rw [w560680]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero w501697 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (w482805 (by omega))
    · have w500772 : Function.update
          (Sum.elim (Sum.elim (fun _ : Unit => j - k) (w667055 Φ)) fun _ : Unit => j + 1)
          (.inl (.inl ()))
          ((Sum.elim (Sum.elim (fun _ : Unit => j - k) (w667055 Φ)) fun _ : Unit => j + 1)
            (.inl (.inl ())) - 1) =
          Sum.elim (Sum.elim (fun _ : Unit => j - (k + 1)) (w667055 Φ)) fun _ : Unit => j + 1
              := by
        funext β
        rcases β with (⟨⟩ | I) | ⟨⟩
        · simp [Function.update] <;> omega
        · simp [Function.update]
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
    · rcases β with (⟨⟩ | I) | ⟨⟩
      · simp [v489398, w286084, Pi.single_apply, w733528]
      · simp [v489398, w286084, Pi.single_apply, w785797]
      · simp [v489398, w286084, Pi.single_apply]

private theorem w306687 (w832024 : w684710) {A : v166225} {n : ℕ} (L : w140411 A n)
    (hU : L.v502187) {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T) {m : ℕ}
    (Φ : w579768 G.s m G.ℓ H T) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.v129527) (z : C → ℝ)
    (D : ℝ) (c j : ℕ)
    (h0 : L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z)
      (w286084 (Sum.elim (fun _ : Unit => w733528 G.s ∅) (w396685 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - j) (w667055 Φ)) fun _ : Unit => j + 1) D c) :
    L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z) (w286084 (w396685 Φ) fun _ : Unit => ω)
      (Sum.elim (w667055 Φ) fun _ : Unit => j + 1) D c := by
  have h := ((w832024 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := w399436 Φ ⊕ Unit)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ?_ ?_
  · convert h using 1
    · funext β l
      rcases β with I | ⟨⟩ <;> rcases l with J | b <;> rfl
    · funext β
      rcases β with I | ⟨⟩ <;> rfl
  · intro a b hab
    rcases a with I | ⟨⟩ <;> rcases b with I' | ⟨⟩ <;> simp_all
  · rintro ((⟨⟩ | I) | ⟨⟩) h
    · simp
    · exact absurd ⟨Sum.inl I, rfl⟩ h
    · exact absurd ⟨Sum.inr (), rfl⟩ h

private theorem w573075 {a b c : ℝ} (h1 : a ≤ c / 25) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    4 * (a - b) ≤ c := by
  linarith

private theorem w731484 {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ c / 25) (h3 : 0 ≤ c) : 4 * |a| ≤ c :=
    by
  rw [abs_of_nonneg h0]
  linarith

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

set_option maxHeartbeats 1000000 in
theorem w741375 : w640704 := by
  intro w332825 w230033 w585495 w735582 w952475 w361885 w293191 w815495 w832024 A n L hU H T G c₀ w222996 C _ _
    ω z z₀ w313712 hω hxz hcard hzJ
  obtain ⟨w011666, hn1, w446949, hUx, hJx, w299055⟩ := w348402 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hx1 : 1 ≤ L.x := by linarith
  have w200594 : 0 ≤ (L.U : ℝ) ^ 15 * L.x := mul_nonneg (by positivity) hx0
  have w302414 : L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hx0
    linarith
  have w632629 : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have w504689 : 4 * H ≤ L.J := w222996.size.1
  have w404670 : 0 ≤ T := w222996.size.2.1
  have w795835 : 8 * T ≤ L.J := w222996.size.2.2
  have w143865 : 0 < n := hU.w883062.2.1
  have w681617 : ∀ b, 0 ≤ w168457 (ω b) := fun b => (w230033 (ω b) 1).1.trans (w230033 (ω b) 1).2.1
  obtain ⟨b₀, hb₀⟩ := w313712
  have hz₀ : L.x ≤ z₀ := by linarith [(hxz b₀).1, (hxz b₀).2, w681617 b₀]
  obtain ⟨P, hP⟩ : ∃ P, (G.r + 1) ^ n = P := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * P = M := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  have w836405 : n * P ≤ M := by
    rw [← hM, mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have w069336 : n ≤ n * P := Nat.le_mul_of_pos_right n hP1
  have w917206 : P ≤ n * P := Nat.le_mul_of_pos_left P w143865
  have w662740 : M ≤ n * M := Nat.le_mul_of_pos_left M w143865
  have hMU : 100 * (n * M) ≤ L.U := by
    calc 100 * (n * M) = 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by rw [← hM, ← hP]; ring
      _ ≤ L.U := w222996.count.2
  have w518737 : G.r + 1 ≤ P := by
    rw [← hP]
    exact Nat.le_self_pow (by omega) _
  have w736609 : 35 * n * (c₀ + 1) * (G.r + 1) ^ n = 35 * M := by rw [← hM, ← hP]; ring
  have w824796 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM, ← hP]; ring
  have w931234 : 10 * n * (G.r + 1) ^ n = 10 * (n * P) := by rw [← hP]; ring
  have w988032 : 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n = 40 * (n * M) := by rw [← hM, ← hP]; ring
  have w995539 : 100 * ((n * P : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 100 * (n * P) ≤ L.U)
  have w669958 : (n : ℝ) ≤ ((n * P : ℕ) : ℝ) := by exact_mod_cast w069336
  have hrx : (4 * (G.r : ℝ) + 3) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 : 4 * (G.r : ℝ) + 3 ≤ L.U := by exact_mod_cast (by omega : 4 * G.r + 3 ≤ L.U)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    linarith
  have w609218 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := mul_nonneg (by positivity) hx0
  have w267994 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast (by omega : 100 * (G.r + 1) ≤ L.U)
  have w560680 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  have w349006 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have w663348 : ∀ I : Finset (Fin G.r), L.x ≤ w582376 L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (w349006 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (w349006 I) hx0
    unfold w582376
    nlinarith
  have w220376 : ∀ I : Finset (Fin G.r), w582376 L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have a1 : 0 ≤ (G.ℓ + 4 * L.x) * I.card := mul_nonneg (by linarith) (by positivity)
    unfold w582376
    linarith
  have w619423 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z l := by
    rintro (I | b)
    exacts [w663348 I, (hxz b).1]
  have w482913 : ∀ b, (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + z b + w168457 (ω b) + T + (4 * (G.r : ℝ)
      + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2]
  have w387121 : ∀ b, H + z b + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2, w681617 b]
  have w066147 : (L.U : ℝ) ^ 15 * L.x ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := by linarith
  have w064063 : (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) ≤ 2 * L.J := by linarith
  rw [w736609]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (w832024 L hU z (fun _ : Unit => ω) 0 0 0).1 (w082997 ω ⟨b₀, hb₀⟩)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    have w627974 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hY := ih (by omega)
    have hX := w293191 L hU G c₀ w222996 j hj'
    rw [w824796] at hX
    have w833021 : j * (35 * M) + 35 * M ≤ 35 * (n * M) := by
      calc j * (35 * M) + 35 * M = (j + 1) * (35 * M) := by ring
        _ ≤ n * (35 * M) := Nat.mul_le_mul_right _ hj
        _ = 35 * (n * M) := by ring
    have w683070 : ∑ I : w399436 (G.flag j hj'), w667055 (G.flag j hj') I ≤ n * P := by
      refine (w482116 (G.flag j hj')).trans ?_
      rw [← hP]
      exact Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have w486298 : ∀ I, w667055 (G.flag j hj') I ≤ n := fun I => (Nat.sub_le _ _).trans hj
    have w067671 : 0 ≤ w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x)) := w479397
        _ _ fun I => hx0.trans (w663348 I)
    have w237889 : w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x)) ≤ ((n * P : ℕ) : ℝ) * L.J
        := by
      refine (w491170 _ _ w632629 w220376).trans (mul_le_mul_of_nonneg_right ?_ w632629)
      rw [← hP]
      exact_mod_cast Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have w000638 : 0 ≤ (((j : ℝ) + 1) * L.J + w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) w632629) w067671) (mul_nonneg hj0 (by linarith))
    have w750152 : (((j : ℝ) + 1) * L.J + w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) ≤ L.U * L.J / 25 := by
      have a1 := mul_le_mul_of_nonneg_right w627974 w632629
      have a2 : (j : ℝ) * (z₀ + T) ≤ n * L.J := by
        have h1 := mul_le_mul_of_nonneg_left (show z₀ + T ≤ L.J by linarith) hj0
        have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by linarith) w632629
        linarith
      have a3 := mul_le_mul_of_nonneg_right w669958 w632629
      have w560602 := mul_le_mul_of_nonneg_right w995539 w632629
      linarith
    have hsum : L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z) (w286084 (Sum.elim (fun _ :
        Unit => w733528 G.s ∅) (w396685 (G.flag j hj'))) fun _ : Unit => ω)
        (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055 (G.flag j hj'))) fun _ : Unit => j)
        (((j : ℝ) + 1) * L.J + w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) *
            (z₀ + T)) (12 * M + j * (35 * M) + 2) := by
      refine ((w832024 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨by rw [w560680]; omega, w619423, ?_, ?_, by omega⟩
      · refine ((w585495 L.S (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055 (G.flag j hj')))
          fun _ : Unit => j) ?_).2.1).trans ?_
        · rintro ((⟨⟩ | I) | ⟨⟩)
          · simp only [Sum.elim_inl]
            omega
          · simp only [Sum.elim_inl, Sum.elim_inr]
            exact w486298 I
          · simp only [Sum.elim_inr]
            omega
        · have h1 : (∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055 (G.flag j hj')))
              (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
            simp [Fintype.sum_sum_type]
            omega
          exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hcR : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) ≤ L.U := by
          exact_mod_cast (by omega : 12 * M + j * (35 * M) + 1 ≤ L.U)
        have w313145 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) * L.w630835 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
          unfold w140411.w630835
          calc _ ≤ (L.U : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hcR (div_nonneg hΛ w313145.le)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ w000638
        have hk' := mul_le_mul_of_nonneg_left w750152 (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have w721042 := mul_le_mul_of_nonneg_right w011666 hΛ
        unfold w140411.top
        linarith
    have w052936 : ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ n * L.J := by
      have a1 := mul_le_mul w627974 (show z₀ + T ≤ L.J / 2 by linarith) (by linarith) (by linarith)
      have a2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ L.J / 2 := by
        have h1 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
          have : 100 * ((G.r : ℝ) + 1) ≤ L.U := w267994
          linarith
        have := mul_le_mul_of_nonneg_right h1 hx0
        linarith
      have a3 := mul_le_mul_of_nonneg_right hn1 w632629
      linarith
    have w338024 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j ≤ 40 * (n * M) := by omega
    have w032804 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 * (n * P) + 1 ≤
        j * (35 * M) + 35 * M := by omega
    have w229152 : (((j : ℝ) + 1) * L.J + w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x) =
        w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x)) + (((j : ℝ) + 1) * (z₀ + T) + (4 *
            (G.r : ℝ) + 3 + 5 * j) * L.x) := by ring
    have w076856 : 0 ≤ ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hs1 : j + ∑ I, w667055 (G.flag j hj') I + (j + 1) + 2 * n ≤ L.U := by omega
    have w344415 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 ≤ L.U := by omega
    have w493113 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J := by linarith
    have w830977 : 0 ≤ (((j : ℝ) + 1) * L.J + w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x)
        := by
      rw [w229152]
      exact add_nonneg w067671 w076856
    have w447018 : 4 * ((((j : ℝ) + 1) * L.J + w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 *
        L.x)) + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ≤ L.U * L.J :=
      w573075 w750152 (w200594.trans w066147) (mul_nonneg (by positivity) w632629)
    have hR1 : Fintype.card (Finset (Fin G.r) ⊕ C) + 1 ≤ L.N := by rw [w560680]; omega
    have w870891 : ∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055 (G.flag j hj')))
        (fun _ : Unit => j) α) + n ≤ L.U := by
      simp [Fintype.sum_sum_type]
      omega
    have w840424 : 4 * |(((j : ℝ) + 1) * L.J + w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T))| ≤ L.U * L.J :=
      w731484 w000638 w750152 (mul_nonneg (by positivity) w632629)
    have w804568 : 12 * M + j * (35 * M) + 2 - 5 + 10 ≤ L.U := by omega
    have w981542 : ∀ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055 (G.flag j hj')))
        (fun _ : Unit => j) α) ≤ n := by
      rintro ((⟨⟩ | I) | ⟨⟩)
      · simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact w486298 I
      · simp only [Sum.elim_inr]
        omega
    have w154768 : Fintype.card (Finset (Fin G.r)) + Fintype.card C ≤ L.N := by
      simp only [Fintype.card_finset, Fintype.card_fin]
      omega
    have w975856 := w735582 L hU (w582376 L.J (G.ℓ + 4 * L.x)) z (Sum.elim (fun _ : Unit => w733528 G.s
        ∅) (w396685 (G.flag j hj')))
      (fun _ : Unit => ω) (fun _ : Unit => (Sum.inl () : Unit ⊕ w399436 (G.flag j hj'))) (fun _ :
          Unit => ())
      (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) w154768 (by
        intro N hN b
        have hfl : w780992 (j + 1) ((N : A.v129527) * ω b) :=
          (w332825 A.v129527 n).2.2 (j + 1) _ hj ((w332825 A.v129527 n).2.1 _ _ ((w332825 A.v129527 n).1 N) (hω b)).2.2
        obtain ⟨c, w107972, w974735, hwt⟩ := (G.flag j hj').flat _ hfl
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : w168457 ((N : A.v129527) * ω b) ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + w168457 (ω b)
            := by
            have h1 := (w230033 (N : A.v129527) (ω b)).2.2.1
            have h2 := (w230033 (1 : A.v129527) 1).2.2.2.2.2.2.1 N _ (w200594.trans w066147) hN
            exact h1.trans (add_le_add h2 le_rfl)
          exact w940624 (hwt I) ((w763970 _).trans (Real.exp_le_exp.mpr hlh)) (w482913 b)
            (w387121 b) hx1 (w349006 I)
        · rcases α with ⟨⟩ | I
          · have h1 : v489398 (Sum.elim (fun _ : Unit => w733528 G.s ∅) (w396685 (G.flag j hj')))
              (.inl ()) c =
                (N : A.v129527) * ω b := by
              rw [← w107972]
              exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            rw [h1]
            simp
          · have h1 : v489398 (Sum.elim (fun _ : Unit => w733528 G.s ∅) (w396685 (G.flag j hj')))
              (.inr I) c = 0 := by
              rw [← w974735 I.1 I.2]
              exact w280361 _ I c
            rw [h1]
            simp)
    have w730512 : (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055 (G.flag j hj'))) fun _ :
        Unit => j) (Sum.inr ()) + 1 = (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055
        (G.flag j hj'))) fun _ : Unit => j) (Sum.inl (Sum.inl ())) := rfl
    have w228968 : L.w492574 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z) (w286084 (Sum.elim (fun _ :
        Unit => w733528 G.s ∅) (w396685 (G.flag j hj'))) fun _ : Unit => ω)
        (fun _ : Unit => (Sum.inl (Sum.inl ()) : (Unit ⊕ w399436 (G.flag j hj')) ⊕ Unit))
        (fun _ : Unit => (Sum.inr () : (Unit ⊕ w399436 (G.flag j hj')) ⊕ Unit))
        (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := w975856
    have w169087 := w952475 L hU (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z) (w286084 (Sum.elim (fun _
        : Unit => w733528 G.s ∅) (w396685 (G.flag j hj'))) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (w667055 (G.flag j hj'))) fun _ : Unit => j)
      (.inl (.inl ())) (.inr ()) (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) (((j : ℝ) + 1) * L.J +
          w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M +
          j * (35 * M) + 2)
      ⟨hR1, w619423, w981542, w870891, w840424, w804568⟩
      w730512 w228968 w066147 w064063 hsum
    rw [w999342 (G.flag j hj') j] at w169087
    have w800715 := w699163 w230033 w361885 L hU G w222996.base.1 (G.flag j hj') ω z ((((j : ℝ) + 1) *
        L.J + w391368 (G.flag j hj') (w582376 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) - (L.J
        - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ((12 * M + j * (35 * M) + 2) + 1) j
      hcard w619423 w486298 hj hs1 w344415 w493113 hx0 w302414 w830977 w447018 w169087 j le_rfl
    have w551031 := w306687 w832024 L hU G (G.flag j hj') ω z _ _ j w800715
    have w698157 := w815495 L hU G c₀ w222996 j hj' ω z (j + 1) (12 * M + j * (35 * M) + 2 + 1 + 7 * j)
      (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) hcard (fun b => (hxz b).1) hj
      (by rw [abs_of_nonneg w076856]; exact w052936) (by rw [w988032]; exact w338024) (by
        convert w551031 using 2
        rw [w229152]
        ring)
    clear w551031 w800715 w169087 hsum w975856 w228968 hX hY
    rw [w931234] at w698157
    have w687945 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    have hsub := ((w832024 L hU _ _ _ _ _).2 w698157).2.1
    refine ((w832024 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ ?_
    · push_cast
      linarith
    · rw [show (j + 1) * (35 * M) = j * (35 * M) + 35 * M by ring]
      exact w032804

end w439130.w906888.w682013.v992012
