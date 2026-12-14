import P.M89658

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open NumberField v896959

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

private theorem v870139 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem w088658 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem w082843 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜) : w286084 w w' (.inl α) (.inl l) = w α l := rfl

private theorem w475243 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜') : w286084 w w' (.inl α) (.inr l) = 0 := rfl

private theorem w463517 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜) : w286084 w w' (.inr α) (.inl l) = 0 := rfl

private theorem w216182 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜') : w286084 w w' (.inr α) (.inr l) = w' α l := rfl

private theorem w890658 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {ℓ H T : ℝ} (Φ : w579768 s m ℓ H T) (I : w399436 Φ) (N : ℤ) (c : Finset (Fin r) → ℤ) :
    ∑ J, w396685 Φ I J * ((N * c J : ℤ) : 𝓞 F) = N * w246914 s Φ.g I.1 c := by
  simp only [w396685, w246914, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1000000 in
theorem w318917 : w845482 := by
  intro w361885 w832024 A n L hL H T G c₀ hF j hj C iC w680921 ω z o c D w415848 hz ho hD hc hS
  have w011666 : 100 ≤ L.U := hL.w883062.1
  have hn : 0 < n := hL.w883062.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have w226872 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have w073787 : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have w983587 : 4 * H ≤ L.J := hF.size.1
  have w122429 : 0 ≤ G.ℓ := G.weight.1
  have w302672 : G.ℓ * G.r ≤ H := G.weight.2
  have w810971 : 100 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) ≤ L.U :=
    le_trans (le_of_eq (by ring)) hF.count.2
  have hc' : c ≤ 40 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) := le_trans hc (le_of_eq (by ring))
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast w011666
  have w721042 : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have w152520 : 0 ≤ H := le_trans (mul_nonneg w122429 (Nat.cast_nonneg _)) w302672
  have hP0 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have w518737 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have w683593 : (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ hn
  have w441417 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by omega)
  have hQ : n * (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by
    have h1 : n * (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n * (n * (c₀ + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (le_of_eq (by ring))
  have w754179 : 10 * n * (G.r + 1) ^ n = 10 * (n * (G.r + 1) ^ n) := by ring
  have hK : Fintype.card (w489830 (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (w294534 (j + 1) G.r).trans (Nat.pow_le_pow_right (by omega) hj)
  have w522360 : G.r + 1 ≤ L.U := by omega
  have w204459 : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast w522360
  have w299055 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ w721042 (by norm_num)
  have w376111 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ w721042 (by norm_num)
  have w020552 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ w721042 (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hx1 : L.x ≤ L.U * L.x := by nlinarith
  have w302414 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right w299055 hx0; linarith
  have w340616 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right w376111 hx0; linarith
  have w133845 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right w020552 hx0; linarith
  have w632629 : 0 ≤ L.J := by linarith
  set Φ := G.flag j hj with hΦ
  set w779923 : Finset (Fin G.r) → ℝ := w582376 L.J (G.ℓ + 4 * L.x) with w651120
  have hgr : ∀ I : Finset (Fin G.r), 5 * L.x + (L.U : ℝ) ^ 15 * L.x ≤ w779923 I ∧ w779923 I ≤ L.J := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI w122429) w302672
    have h2 : L.x * I.card ≤ L.x * L.U :=
      mul_le_mul_of_nonneg_left (by linarith) hx0
    have h3 : 0 ≤ G.ℓ * I.card := mul_nonneg w122429 (Nat.cast_nonneg _)
    have h4 : 0 ≤ L.x * I.card := mul_nonneg hx0 (Nat.cast_nonneg _)
    have he : w779923 I = L.J - G.ℓ * I.card - 4 * (L.x * I.card) := by
      simp only [w651120, w582376]; ring
    rw [he]
    constructor <;> nlinarith
  have w349894 : 5 * L.x ≤ L.J := by
    have := (hgr ∅).1; have := (hgr ∅).2; nlinarith
  set W : w399436 Φ ⊕ Unit → Finset (Fin G.r) ⊕ C → A.v129527 := w286084 (w396685 Φ) fun _ : Unit => ω
    with hW
  set w476996 : Finset (Fin G.r) ⊕ C → ℝ := Sum.elim w779923 z with w808970
  have w619423 : ∀ l, L.x ≤ w476996 l := by
    rintro (I | b)
    · have := (hgr I).1
      have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
      show L.x ≤ w779923 I
      linarith
    · exact hz b
  have w846230 : Fintype.card (Finset (Fin G.r) ⊕ C) + 2 ≤ L.N := by
    rw [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]; omega
  let M : ℕ := Finset.univ.sup (fun I : w399436 Φ => Φ.rank I.1) + 1
  have hM : ∀ I : w399436 Φ, Φ.rank I.1 < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun I : w399436 Φ => Φ.rank I.1) (Finset.mem_univ I))
  let rk : w399436 Φ ⊕ Unit → ℕ := Sum.elim (fun I => Φ.rank I.1) fun _ => M
  let ord : (w399436 Φ → ℕ) → w399436 Φ ⊕ Unit → ℕ := fun p => Sum.elim p fun _ => o
  let S₀ : ℕ := ∑ I : w399436 Φ, w667055 Φ I
  have w209012 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : w399436 Φ, n := Finset.sum_le_sum fun I _ =>
          (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj)
      _ = Fintype.card (w399436 Φ) * n := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hK) le_rfl
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  let w404598 : (w399436 Φ → ℕ) → ℝ := fun p =>
    D + ∑ I, (p I : ℝ) * (w779923 I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ)
  let w352117 : (w399436 Φ → ℕ) → ℕ := fun p => c + 7 * (S₀ - ∑ I, p I)
  have w030415 : ∀ (a : ℕ) (p : w399436 Φ → ℕ), ∑ I, p I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord p β.1 ≤ S₀ + o := by
    intro a p hp
    refine (w088658 (fun β => a ≤ rk β) (ord p)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have w482797 : ∀ p : w399436 Φ → ℕ, ∑ I, p I ≤ S₀ → 4 * |w404598 p| ≤ L.U * L.J := by
    intro p hp
    have w404670 : 0 ≤ ∑ I, (p I : ℝ) * (w779923 I.1.1 - 5 * L.x) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        have := (hgr I.1.1).1
        have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
        linarith)
    have w857782 : ∑ I, (p I : ℝ) * (w779923 I.1.1 - 5 * L.x) ≤ (S₀ : ℝ) * L.J := by
      calc ∑ I, (p I : ℝ) * (w779923 I.1.1 - 5 * L.x) ≤ ∑ I, (p I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(hgr I.1.1).2]) (Nat.cast_nonneg _)
        _ = ((∑ I, p I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ (S₀ : ℝ) * L.J := by gcongr
    have w944431 : 5 * L.x * (S₀ : ℝ) ≤ L.J * S₀ := mul_le_mul_of_nonneg_right w349894 (Nat.cast_nonneg _)
    have hnum : ((4 * n + 8 * S₀ : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * n + 8 * S₀ ≤ L.U)) w632629
    push_cast at hnum
    have w838079 := abs_le.1 hD
    have w974735 : w404598 p ≤ L.U * L.J / 4 := by simp only [w404598]; nlinarith
    have hlo : -(L.U * L.J / 4) ≤ w404598 p := by simp only [w404598]; nlinarith
    have := abs_le.2 ⟨hlo, w974735⟩
    linarith
  have w080981 : ∀ (a : ℕ) (p : w399436 Φ → ℕ), (∀ I, p I ≤ n) → ∑ I, p I ≤ S₀ →
      L.w111917 w476996 (fun β : {β // a ≤ rk β} => ord p β.1) (w404598 p) (w352117 p) := by
    intro a p hle hp
    refine ⟨by omega, w619423, ?_, ?_, w482797 p hp, ?_⟩
    · rintro ⟨I | ⟨⟩, _⟩
      · exact hle I
      · exact ho
    · have := w030415 a p hp
      omega
    · have : w352117 p ≤ c + 7 * S₀ := by simp only [w352117]; omega
      omega
  have w313712 : w168457 (1 : A.v129527) ≤ L.J := by
    have h : w168457 (1 : 𝓞 A.F) = 0 := by
      unfold v896959.w168457
      have h1 : ((1 : 𝓞 A.F) : A.F) = ((1 : ℤ) : A.F) := by simp
      rw [h1, house_intCast]
      simp
    rw [h]; exact w632629
  have w424931 : ∀ (a : ℕ) (I : w399436 Φ) (p : w399436 Φ → ℕ), Φ.rank I.1 = a → p I ≠ 0 →
      (∀ I', Φ.rank I'.1 < a → p I' = 0) → (∀ I', p I' ≤ n) → ∑ I', p I' ≤ S₀ →
      L.w564828 w476996 (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (w404598 p) (w352117 p) →
      L.w564828 w476996 (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update p I (p I - 1)) β.1)
        (w404598 (Function.update p I (p I - 1))) (w352117 (Function.update p I (p I - 1))) := by
    intro a I p w754444 hI0 w800715 hle hsum hSp
    let α : {β // a ≤ rk β} := ⟨Sum.inl I, show a ≤ Φ.rank I.1 by omega⟩
    have w722820 : (L.U : ℝ) ^ 15 * L.x ≤ w779923 I.1.1 - 5 * L.x := by linarith [(hgr I.1.1).1]
    have w594193 : w779923 I.1.1 - 5 * L.x ≤ 2 * L.J := by linarith [(hgr I.1.1).2]
    have w155384 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (w779923 I.1.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) ⊕ C → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (w476996 l)) ∧
          ∀ β : {β // a ≤ rk β}, v489398 (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.v129527) * 1 else 0 := by
      intro N hN
      obtain ⟨w321856, -, w817876, w539582, w144612⟩ := Φ.shift I.1
      refine ⟨Sum.elim (fun J => N * w321856 J) fun _ => 0, ?_, ?_⟩
      · rintro (J | b)
        · show |((N * w321856 J : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (w779923 J)
          have w476867 := w144612 J
          push_cast
          rw [abs_mul]
          by_cases w513829 : J.card = I.1.1.card
          · rw [if_pos w513829] at w476867
            have h1 : |(w321856 J : ℝ)| ≤ 1 := by exact_mod_cast w476867
            have w214396 : w779923 J = w779923 I.1.1 := by simp only [w651120, w582376, w513829]
            calc |(N : ℝ)| * |(w321856 J : ℝ)| * Real.exp (5 * L.x)
                ≤ Real.exp (w779923 I.1.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
              _ = Real.exp (w779923 J) := by
                rw [w214396, mul_one, ← Real.exp_add]
                congr 1
                ring
          · rw [if_neg w513829] at w476867
            have h0 : w321856 J = 0 := abs_nonpos_iff.1 w476867
            simp only [h0, Int.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
        · show |((0 : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z b)
          simp only [Int.cast_zero, abs_zero, zero_mul]
          positivity
      · have w908846 : ∀ I' : w399436 Φ, v489398 W (Sum.inl I') (Sum.elim (fun J => N * w321856 J) fun _ => 0) =
            N * w246914 G.s Φ.g I'.1 w321856 := by
          intro I'
          simp only [v489398, Fintype.sum_sum_type, hW, w082843, w475243,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact w890658 Φ I' N w321856
        rintro ⟨I' | ⟨⟩, hβ⟩
        · change v489398 W (Sum.inl I') _ = _
          rw [w908846]
          by_cases w743437 : I' = I
          · subst w743437
            rw [if_pos rfl, w817876]
          · have w713276 : α ≠ ⟨Sum.inl I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inl.injEq] at this
              exact w743437 this.symm
            rw [if_neg w713276]
            have hlt : Φ.rank I.1 < Φ.rank I'.1 := by
              have h1 : a ≤ Φ.rank I'.1 := hβ
              have h2 : Φ.rank I'.1 ≠ Φ.rank I.1 := fun h =>
                w743437 (Subtype.ext (Φ.rank_inj h))
              omega
            rw [w539582 I'.1 hlt, mul_zero]
        · have w713276 : α ≠ ⟨Sum.inr (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          rw [if_neg w713276]
          change v489398 W (Sum.inr ()) _ = 0
          simp only [v489398, Fintype.sum_sum_type, hW, w463517, w216182,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
    have w823851 := w361885 L hL hF.base.1 w476996 (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord p β.1) α 1 (w779923 I.1.1 - 5 * L.x) (w404598 p) (w352117 p)
      (w080981 a p hle hsum) w846230 (by have := w030415 a p hsum; omega) hI0 one_ne_zero w313712 w722820 w594193
      w155384 hSp
    have w472461 : Function.update (fun β : {β // a ≤ rk β} => ord p β.1) α
        ((fun β : {β // a ≤ rk β} => ord p β.1) α - 1) =
        fun β => ord (Function.update p I (p I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with I' | ⟨⟩
      · by_cases w743437 : I' = I
        · subst w743437
          simp [α, ord]
        · have w713276 : (⟨Sum.inl I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inl.injEq] at this
            exact w743437 this
          rw [Function.update_of_ne w713276]
          simp [ord, Function.update_of_ne w743437]
      · have w713276 : (⟨Sum.inr (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne w713276]
        rfl
    rw [w472461] at w823851
    have hs1 := v870139 p I (p I - 1) (fun k _ => k)
    have w344415 := v870139 p I (p I - 1) (fun k I' => (k : ℝ) * (w779923 I'.1.1 - 5 * L.x))
    have hcast : ((p I - 1 : ℕ) : ℝ) = (p I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at w344415
    refine ((w832024 L hL _ _ _ _ _).2 w823851).1 _ _ ?_ ?_
    · simp only [w404598]
      linarith
    · simp only [w352117]
      omega
  let Inv : ℕ → (w399436 Φ → ℕ) → Prop := fun a p =>
    (∀ I', Φ.rank I'.1 < a → p I' = 0) ∧ (∀ I', p I' ≤ n) ∧ ∑ I', p I' ≤ S₀ ∧
      L.w564828 w476996 (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (w404598 p) (w352117 p)
  have w469895 : ∀ a I p, Φ.rank I.1 = a → p I ≠ 0 → Inv a p →
      Inv a (Function.update p I (p I - 1)) := by
    rintro a I p w754444 hI0 ⟨w800715, hle, hsum, hSp⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, w424931 a I p w754444 hI0 w800715 hle hsum hSp⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact w800715 I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := v870139 p I (p I - 1) (fun k _ => k)
      omega
  have w453135 : ∀ a I (k : ℕ) p, Φ.rank I.1 = a → p I = k → Inv a p →
      Inv a (Function.update p I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro p _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro p w754444 hk h
      have h1 := w469895 a I p w754444 (by omega) h
      have h2 := ih _ w754444 (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  have init : Inv 0 (w667055 Φ) := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I =>
      (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj), le_rfl, ?_⟩
    have h0 := ((w832024 L hL _ _ _ _ _).2 hS).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hD0 : D + w391368 Φ w779923 ≤ w404598 (w667055 Φ) := by
      have h1 : ∑ I : w399436 Φ, (w667055 Φ I : ℝ) * w779923 I.1.1 =
          ∑ I : w399436 Φ, (w667055 Φ I : ℝ) * (w779923 I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ) := by
        simp only [S₀]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [w404598, w391368]
      linarith
    exact ((w832024 L hL _ _ _ _ _).2 h0).1 _ _ hD0 (Nat.le_add_right _ _)
  have hout : ∀ a, a ≤ M → ∃ p, Inv a p := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨w667055 Φ, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨p', hp', hzero'⟩ : ∃ p', Inv a p' ∧ ∀ I, Φ.rank I.1 = a → p' I = 0 := by
        by_cases hex : ∃ I : w399436 Φ, Φ.rank I.1 = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, w453135 a I _ p hI rfl hp, fun I' hI' => ?_⟩
          have : I' = I := Subtype.ext (Φ.rank_inj (hI'.trans hI.symm))
          subst this
          simp
        · exact ⟨p, hp, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨w800715, hle, hsum, hSp⟩ := hp'
      refine ⟨p', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact w800715 I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((w832024 L hL _ _ _ _ _).2 hSp).2.2.2.1 f hf ?_
        rintro ⟨I | ⟨⟩, hβ⟩ hnr
        · by_cases h : a + 1 ≤ Φ.rank I.1
          · exact absurd ⟨⟨Sum.inl I, h⟩, rfl⟩ hnr
          · have : a ≤ Φ.rank I.1 := hβ
            exact hzero' I (by omega)
        · exact absurd ⟨⟨Sum.inr (), show a + 1 ≤ M by omega⟩, rfl⟩ hnr
  obtain ⟨p, w800715, hle, hsum, hSp⟩ := hout M le_rfl
  have hp0 : ∀ I, p I = 0 := fun I => w800715 I (hM I)
  let w864189 : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inr (), le_rfl⟩
  have hfin := ((w832024 L hL _ _ _ _ _).2 hSp).2.2.2.1 w864189 (fun _ _ _ => rfl) (by
    rintro ⟨I | ⟨⟩, hβ⟩ hnr
    · exact hp0 I
    · exact absurd ⟨(), rfl⟩ hnr)
  have w169087 := ((w832024 L hL _ _ _ _ _).2 hfin).2.1
  have w965338 : ∑ _α : Unit, o ≤ L.U := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    omega
  have w329077 := ((w832024 L hL _ _ _ _ _).2 w169087).2.2.2.2.1 (Sum.inr : C → Finset (Fin G.r) ⊕ C)
    (fun _ : Unit => ω) Sum.inr_injective (fun _ v => by
      simp only [Function.comp, w864189, v489398, Fintype.sum_sum_type, hW, w463517,
        w216182, zero_mul, Finset.sum_const_zero, zero_add])
    w619423 (by omega) (fun _ => ho) w965338
  refine ((w832024 L hL _ _ _ _ _).2 w329077).1 _ _ ?_ ?_
  · have w383785 : ((5 * S₀ : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 5 * S₀ ≤ L.U)
    push_cast at w383785
    have h1 : 5 * L.x * (S₀ : ℝ) ≤ L.U * L.x :=    by nlinarith
    simp only [w404598, hp0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · have h1 : w352117 p ≤ c + 7 * S₀ := by simp only [w352117]; omega
    omega

end w439130.w906888.w682013.v992012
