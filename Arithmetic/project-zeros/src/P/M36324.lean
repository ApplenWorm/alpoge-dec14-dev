module

public import P.M36830
public import P.M36205
public import P.M29162
public import P.M18135

@[expose] public section

noncomputable section

namespace w920300
open w883580 w883580.Field.v690086 Filter
variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem w168850 (hw : w883580.Field.v690086.w135404 L) (hh : w883580.Field.v690086.w416668 L) (hc : w507207 L)
    (hl : w636186 L) : w285283 (w883580.w761053 L) := by
  classical
  intro β w814361 w195375
  obtain ⟨w₀, -⟩ := hw 0
  set β₁ : ℝ := min β (1 / 100) / 2 with w265703
  have w534593 : 0 < min β (1 / 100) := lt_min w814361 (by norm_num)
  have w830110 : 0 < β₁ := by positivity
  have w187423 : β₁ ≤ 1 / 100 := by have := min_le_right β (1 / 100); rw [w265703]; linarith
  have w247408 : β₁ ≤ β / 2 := by have := min_le_left β (1 / 100); rw [w265703]; linarith
  obtain ⟨c₁, w225870, hc₁, hcol⟩ := hc w₀ β₁ w830110 w187423
  obtain ⟨K₀, w657946, A, w202375⟩ := v850939.w803454 L hl w₀ w814361 w195375
  set w189078 : ℝ := max w225870 0 with w869670
  set w914366 : ℝ := max w657946 0 with w901901
  have w190810 : 0 ≤ w189078 := le_max_right _ _
  have w332534 : 0 ≤ w914366 := le_max_right _ _
  refine ⟨c₁ / 2, by positivity, w189078 + 1, K₀, ?_⟩
  intro ε hε w921095 δ hδ w744651
  obtain ⟨h₀, hh₀, hcol⟩ := hcol ε (δ / 2) hε (by positivity) (A + 2)
  obtain ⟨a', c₂, hcol⟩ := hcol (h₀ + 1)
  set w967804 : ℝ := 3 * |a'| + h₀ + 8 with w247437
  obtain ⟨c₃, w202375⟩ := w202375 w967804
  set c : ℕ := max c₂ c₃ + ⌈|A|⌉₊ + ⌈3 * |a'|⌉₊ + ⌈h₀⌉₊ + 45 with w839225
  obtain ⟨c', w242643⟩ := v850939.w068338 L hh c
  obtain ⟨B, w000881⟩ := v850939.w938210 L w₀ c c' (by omega)
  obtain ⟨x₁, hcol⟩ := hcol B
  obtain ⟨x₂, w202375⟩ := w202375 B
  set d : ℝ := ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) with w257869
  set w577489 : ℝ := ((Fintype.card w₀.D : ℕ) : ℝ) with w812659
  have w579870 : 0 ≤ d := Nat.cast_nonneg _
  have w556597 : 0 ≤ w577489 := Nat.cast_nonneg _
  have hcR : (3 : ℝ) * |a'| + 45 ≤ c := by
    have h1 := Nat.le_ceil (3 * |a'|)
    have h2 : ⌈3 * |a'|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈3 * |a'|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have w970366 : |A| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |A|
    have h2 : ⌈|A|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈|A|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have w427754 : 45 ≤ c := by omega
  have w601701 : h₀ + 1 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil h₀
    have h2 : ⌈h₀⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈h₀⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have w571228 : max c₂ c₃ ≤ c := by omega
  have e1 := v850939.w713584 hh₀ (show (0 : ℝ) < min (β₁ / 2) (1 / 50) by positivity)
  have e2 := v850939.w755427 (d := d) (a' := a') (h₀ := h₀) (c := (c : ℝ)) w814361 w579870 w190810
    (by linarith [abs_nonneg a']) hh₀
  have w694113 := v850939.w662859 (A := A) (ε := ε) (δ := δ) (w189078 := w189078)
    (K := (1 + w189078) * (w914366 + d ^ 2)) (d := d) (c := (c : ℝ)) hε w921095 hδ w970366
  have w033666 := v850939.w032269 (B := B) (c := c) (c' := c') (d := w577489) (by omega) w556597
  obtain ⟨x, ⟨⟨⟨⟨hsx, w424931⟩, w725415⟩, w740289⟩, w245098⟩, w622675⟩ :=
    ((((w000881.and e1).and e2).and w694113).and w033666).and
      (eventually_ge_atTop (max (max x₁ x₂) (Real.exp w744651))) |>.exists
  obtain ⟨w, sc, h, w066165, w318454, hex, w040810, w420040, w659220, w181343, w494155⟩ := hsx
  obtain ⟨hx1, w157076, w408739, w540727, hK1, hKx⟩ := w424931
  obtain ⟨w032394, w938125, w938553, w383267, hceil, w502370⟩ := w740289
  obtain ⟨w094685, w423175, w679150, w353008⟩ := w245098
  have hx0 : 0 < x := by linarith
  have w629704 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w622675
  have w460868 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w622675
  have w211062 : Real.exp w744651 ≤ x := le_trans (le_max_right _ _) w622675
  have w792959 : 0 < Real.log x := Real.log_pos hx1
  set K : ℕ := ⌈x ^ h₀ * Real.log x⌉₊ with w423438
  set η : ℝ := v850939.w870789 h₀ x with w978582
  have w184215 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have w491383 : (K : ℝ) * η = Real.log x := by
    rw [w978582, v850939.w870789, ← w423438]
    field_simp
  have w458178 : 0 < η := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [w978582, v850939.w870789, ← w423438]
    positivity
  have w704886 : η ≤ β₁ / 2 := w540727.trans (min_le_left _ _)
  have w103363 : η ≤ 1 / 50 := w540727.trans (min_le_right _ _)
  obtain ⟨m, hm0, hm1, w304552⟩ := v850939.w385730 ⌈2 * x ^ (|a'| + 1)⌉₊
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have w318921 : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  set NF : ℝ := ((2 ^ m : ℕ) : ℝ) with w768851
  have w676467 : 2 * x ^ (|a'| + 1) ≤ NF := (Nat.le_ceil _).trans (by rw [w768851]; exact_mod_cast hm1)
  have w712724 : NF ≤ 4 * x ^ (|a'| + 1) + 4 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * x ^ (|a'| + 1) by positivity)
    have h2 : NF ≤ 2 * (⌈2 * x ^ (|a'| + 1)⌉₊ : ℝ) + 2 := by
      rw [w768851]
      exact_mod_cast w304552
    linarith
  obtain ⟨w006910, w269173, w810971, w251034, hsq⟩ := w725415 NF w676467 w712724
  have w767044 : 0 < h := by linarith
  let g : w566519 := ⟨h, η, K, w767044, w458178, w103363⟩
  set q : ℕ := ⌈Real.exp (x ^ 2)⌉₊ with w072005
  haveI : NeZero q := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let w343938 : ℕ → Prop := fun n => x ^ ε ≤ n ∧ (n : ℝ) ≤ x ^ (0.9 : ℝ)
  let nR : ℕ → ℕ := fun n => if w343938 n then n else ⌈x ^ ε⌉₊
  have hnR : ∀ n, w343938 (nR n) := by
    intro n
    by_cases hn : w343938 n
    · simp only [nR, if_pos hn]
      exact hn
    · simp only [nR, if_neg hn]
      exact ⟨Nat.le_ceil _, hceil⟩
  have hC := fun n => hcol x w629704 η w157076 w408739 (nR n) (hnR n).1 (hnR n).2
  choose w176945 w708367 w320304 w209661 hP using hC
  set Q : ℕ → ℕ := fun n => 2 ^ m / w176945 n with w880091
  have hy : ∀ n, Nonempty (Fin (w176945 n) × Fin (Q n) ↪ GaloisField 2 m) := by
    intro n
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, w318921]
    exact Nat.mul_div_le (2 ^ m) (w176945 n)
  let w684781 : ∀ n, Fin (w176945 n) → ℤ → ℕ := fun n t k => if w343938 n then w320304 n t k else 0
  let w089736 : ∀ n, Fin (w708367 n) → Bool → ℤ → ℕ := fun n t b k => if w343938 n then w209661 n t b k else 0
  let D : v850939.w939313 (GaloisField 2 m) :=
    ⟨w176945, w708367, Q, w684781, w089736, fun n => (hy n).some, fun n => (hy n).some.injective⟩
  set w162143 : ℕ := v850939.w234562 β₁ η with w508779
  have w191634 : ∀ n, w343938 n → nR n = n := fun n hn => if_pos hn
  have w890221 : (w162143 : ℝ) * η < β₁ + η :=
    (v850939.w530642 w830110 w458178 ((hP 0).2.2.2.1 ⟨0, (hP 0).1⟩)).2
  have w733795 : (w162143 : ℝ) * η + η ≤ β := by linarith
  have w053551 : ∀ n t k, D.g n t k ≤ n := by
    intro n t k
    show (if w343938 n then w320304 n t k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.1 t).1 k
      rwa [w191634 n hn] at this
    · exact Nat.zero_le _
  have w822153 : ∀ n t b k, D.g' n t b k ≤ n := by
    intro n t b k
    show (if w343938 n then w209661 n t b k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.2.1 t b).1 k
      rwa [w191634 n hn] at this
    · exact Nat.zero_le _
  have w375161 : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w162143 := by
    intro n t k hk
    have hk' : w320304 n t k ≠ 0 ∧ w343938 n := by
      by_cases hn : w343938 n
      · exact ⟨by simpa [D, w684781, hn] using hk, hn⟩
      · exact absurd (by simp [D, w684781, hn]) hk
    exact (v850939.w530642 w830110 w458178 ((hP n).2.2.2.1 t)).1 k hk'.1
  have w430401 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < w162143 := by
    intro n t b k hk
    have hk' : w209661 n t b k ≠ 0 ∧ w343938 n := by
      by_cases hn : w343938 n
      · exact ⟨by simpa [D, w089736, hn] using hk, hn⟩
      · exact absurd (by simp [D, w089736, hn]) hk
    exact (v850939.w530642 w830110 w458178 ((hP n).2.2.2.2.1 t b)).1 k hk'.1
  have hxa : x ^ a' ≤ x ^ (|a'| + 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [le_abs_self a'])
  have w167108 : ∀ n, 2 * w176945 n ≤ 2 ^ m := by
    intro n
    have h1 := (hP n).2.2.1
    have h2 : (w176945 n : ℝ) ≤ x ^ a' := by
      have : ((w176945 n + w708367 n : ℕ) : ℝ) = w176945 n + w708367 n := by push_cast; ring
      have h3 : (0 : ℝ) ≤ w708367 n := Nat.cast_nonneg _
      linarith
    have h4 : ((2 * w176945 n : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have := w676467
      rw [w768851] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast h4
  have w203211 : β ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have w112801 : v850939.w929261 D w162143 K₀ η β :=
    ⟨w458178, w053551, w822153, w375161, w430401, by linarith, w203211, by linarith⟩
  let φ : (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℕ → ℝ := fun τ b n j =>
    if w343938 n then v850939.w056662 (fun n => Fin (D.w176945 n)) (v850939.w067000 D w162143) D.ρ τ b n j
    else 0
  have w404670 : w744651 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos w744651) w211062; rwa [Real.log_exp] at this
  refine ⟨Real.log x, w404670, η, w458178, by linarith, φ, ?_, ?_, ?_, ?_⟩
  · intro τ b n k
    show 0 ≤ (if w343938 n then _ else 0) ∧ (if w343938 n then _ else 0) ≤ (n : ℝ)
    split_ifs with hn
    · exact v850939.w103755 D w162143 w053551 τ b n k
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro τ b n k hk
    show (if w343938 n then _ else 0) = 0
    split_ifs with hn
    · refine v850939.w463877 D w162143 (fun n t k h => (w375161 n t k h).1) τ b n k ?_
      have h1 : ((w162143 : ℝ) + 1) * η < ((k : ℝ) + 1) * η := by linarith
      have h2 : (w162143 : ℝ) < k := by
        have := lt_of_mul_lt_mul_right h1 w458178.le
        linarith
      exact_mod_cast h2.le
    · rfl
  · intro τ b n hn1 hn2
    have hn : w343938 n := by
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at hn1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at hn2
        exact hn2
    have hsum : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k =
        ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
          v850939.w056662 (fun n => Fin (D.w176945 n)) (v850939.w067000 D w162143) D.ρ τ b n k :=
      Finset.sum_congr rfl fun k _ => if_pos hn
    have w513829 : w162143 ≤ ⌊β / η⌋₊ + 1 := by
      have h1 : (w162143 : ℝ) ≤ β / η := by
        rw [le_div_iff₀ w458178]
        linarith
      have h2 := Nat.le_floor h1
      omega
    rw [hsum, v850939.w916275 D w458178 n (fun t k h => w375161 n t k h) (hP n).1 _ w513829 τ b]
    have w749115 : c₁ * n ≤ w428658 β₁ η (D.g n) := by
      have h1 := (hP n).2.2.2.2.2.1
      have h2 : D.g n = w320304 n := by funext t k; exact if_pos hn
      rw [h2]
      rwa [w191634 n hn] at h1
    have w375737 : 2 ^ m ≤ 2 * (Q n * w176945 n) := by
      have h1 : 2 ^ m < 2 ^ m / w176945 n * w176945 n + w176945 n := Nat.lt_div_mul_add (by have := (hP n).1; omega)
      show 2 ^ m ≤ 2 * (2 ^ m / w176945 n * w176945 n)
      have h2 := w167108 n
      generalize 2 ^ m / w176945 n * w176945 n = P at h1 ⊢
      omega
    have hF : (Fintype.card (GaloisField 2 m) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [w318921]
    have hF0 : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have w177228 : ((2 ^ m : ℕ) : ℝ) ≤ 2 * ((D.Q n * D.w176945 n : ℕ) : ℝ) := by exact_mod_cast w375737
    rw [hF]
    have w117673 : (1 : ℝ) / 2 ≤ ((D.Q n * D.w176945 n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hF0]
      linarith
    calc c₁ / 2 * (n : ℝ) = 1 / 2 * (c₁ * n) := by ring
      _ ≤ ((D.Q n * D.w176945 n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) * w428658 β₁ η (D.g n) :=
        mul_le_mul w117673 w749115 (by positivity) (by positivity)
  · intro ι _ w501155 num start hnum w054873 hdisj
    have w160013 : ∀ i, w343938 (num i) := fun i => by
      obtain ⟨h1, h2⟩ := hnum i
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at h1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at h2
        exact h2
    have hcs : w577524 η φ w501155 num start = w577524 η
        (v850939.w056662 (fun n => Fin (D.w176945 n)) (v850939.w067000 D w162143) D.ρ) w501155 num start := by
      funext τ u
      unfold w577524
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext j
      exact if_pos (w160013 i)
    rw [hcs]
    have hhx : h ≤ h * x := le_mul_of_one_le_right w767044.le hx1.le
    have hs0 := w181343 h le_rfl hhx
    have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
    have w236722 : sc.T = x ^ (c : ℝ) := by rw [w318454, Real.rpow_natCast]
    have hxc : x ≤ x ^ c := le_self_pow₀ hx1.le (by omega)
    have w701380 : Real.log x ≤ x ^ c := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hD : ((Fintype.card w.D : ℕ) : ℝ) = w577489 := by
      rw [w812659]
      exact congrArg (fun H : w883580.Field.v166225 L => ((Fintype.card H.D : ℕ) : ℝ)) w066165
    have w394062 : sc.τ = (sc.T ^ (4 * c + 4))⁻¹ := by
      have : ((sc.T ^ c)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * c + 4))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
        ring_nf
      rw [w040810, hex, this]
    have w239805 : sc.τ ≤ (sc.T ^ (4 * c + 4))⁻¹ := le_of_eq w394062
    have w967614 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal, (∀ τ, w849085 sc.n (a τ)) →
        (∀ τ, g.w616240 (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.w464112 sc q a) := by
      intro a ha hon hle
      have w040200 : (g.K : ℝ) ≤ sc.T := by
        show (K : ℝ) ≤ sc.T
        rw [w236722]
        exact hKx.trans (Real.rpow_le_rpow_of_exponent_le hx1.le w601701)
      have w541193 : Real.exp (g.K * g.η) ≤ sc.T := by
        show Real.exp (K * η) ≤ sc.T
        rw [w491383, Real.exp_log hx0, w318454]
        exact hxc
      obtain ⟨hW, hG, w665466⟩ := w494155 g le_rfl hhx w040200 w541193
      have hq := (w353008 sc.Y h hs0.w771002 w767044 w659220)
      refine w242643 w sc g (le_of_eq hex.symm) hW hG w239805 w665466 a q ha hon hle ?_ ?_ ?_
      · rw [hs0.n_eq, w318454]
        exact_mod_cast hq.1
      · rw [hs0.n_eq, hD, w394062, w318454]
        exact_mod_cast hq.2
      · rw [hD, w318454]
        exact_mod_cast w679150
    have w223322 : ((w162143 : ℕ) : ℤ) = w519940 β₁ η := by
      rw [w508779, v850939.w234562]
      exact Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg w830110.le w458178.le))
    have w071713 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ,
        w108486 w c B x sc h' → ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.w176945 n) ⊕ Fin (D.w708367 n),
          w.w464112 sc ((fun _ => q) ν)
            fun τ' => w189047.w321324 (w189047.w225257 (w154273 L (D.g n) (D.g' n) τ ν τ')) h' η,
        w089674 w J (x ^ a')
          (h' * (∑ ν : Fin (D.w176945 n) ⊕ Fin (D.w708367 n), ∑ τ' : L ≃ₐ[ℚ] L,
              w189047.wt (w189047.w225257 (w154273 L (D.g n) (D.g' n) τ ν τ')) η n 0 w162143) *
              Real.log q +
            D.w176945 n * h' * n ^ 2 * (w189078 * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))) := by
      intro n hn1 hn2 h' hs' τ
      have hn : w343938 n := ⟨hn1, hn2⟩
      have hgn : D.g n = w320304 n := by funext t k; exact if_pos hn
      have w393615 : D.g' n = w209661 n := by funext t b k; exact if_pos hn
      rw [hgn, w393615]
      intro J
      have w276036 := (hP n).2.2.2.2.2.2 w w066165 sc h'
        (v850939.w916090 L (le_of_max_le_left w571228) hx1.le hs') τ q w094685 w423175 J
      rw [w191634 n hn] at w276036
      refine v850939.w785430 L w276036 le_rfl ?_ le_rfl
      rw [w223322]
      have w190359 : 0 ≤ h' := le_trans (pow_nonneg (by linarith [sc.w487912]) _) hs'.w712866
      have w258206 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1.le hε.le).trans hn1
      have w555781 : 0 ≤ Real.log n := Real.log_nonneg w258206
      gcongr
      exact le_max_left _ _
    have w690973 : x ^ (-w967804) ≤ η :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [w247437]; linarith [abs_nonneg a'])).trans w157076
    have w729170 := w202375 x w460868 η w690973 w103363 K w491383 w w066165 sc h
      (v850939.w916090 L (le_of_max_le_right w571228) hx1.le hs0) q w094685 w423175
    have w916902 : w.w809109 ^ 10 ≤ sc.T := hs0.w490487.trans (by rw [w318454]; exact w701380)
    have w242979 : w.w809109 ≤ Real.log x := by
      rcases le_or_gt w.w809109 1 with h1 | h1
      · linarith
      · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans hs0.w490487
    have hΛ : sc.T ^ 40 ≤ sc.ω.Λ := by
      have h1 := hs0.w659948
      have h2 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) w420040
      calc sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
        _ ≤ (h * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h2 c
        _ ≤ sc.ω.Λ := h1
    have w594156 : Real.log x * sc.T ^ 3 / (h * x) +
        (1 + d * (Real.log x / β + 1) * w189078) / Real.sqrt x ≤ x ^ ε := by
      have w828013 : sc.T ^ 3 ≤ h := (pow_le_pow_right₀ w857782 (by omega : 3 ≤ c)).trans hs0.w712866
      have h1 : Real.log x * sc.T ^ 3 / (h * x) ≤ Real.log x / x := by
        rw [div_le_div_iff₀ (mul_pos w767044 hx0) hx0]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w828013 w792959.le) hx0.le
        calc Real.log x * sc.T ^ 3 * x ≤ Real.log x * h * x := h3
          _ = Real.log x * (h * x) := by ring
      have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1.le hε.le
      linarith [hsq]
    exact v850939.w154359 L w sc g q D hx1 rfl rfl w491383 w112801 w767044 hε hδ w190810 w332534 w181343 w967614 w071713
      (fun ν β' _ _ _ _ w683382 h1 h2 h3 st nm ψ h4 h5 w911673 h7 w376869 D' J w513829 => by
        refine (w729170 ν β' w683382 h1 h2 h3 st nm ψ h4 h5 w911673 h7 w376869 D' J w513829).trans ?_
        have w004267 : 0 ≤ ∑ n, (nm n : ℝ) ^ 2 * Real.exp (-((st n : ℝ) * η)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have w754179 := mul_le_mul_of_nonneg_right (le_max_left w657946 0) w004267
        linarith)
      (fun n => ⟨(hP n).1, by rw [w318921]; exact w167108 n⟩)
      (fun n => by show 2 ^ m / w176945 n = _; rw [w318921])
      (fun n => (hP n).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      w053551 w733795 w814361 le_rfl w006910 (by rw [w318921]; exact w269173) (by rw [w318921]; exact w810971)
      (by rw [w318921, w236722]; exact w251034)
      (by have h1 := (hP 0).2.2.1; have h0 : (1 : ℝ) ≤ w176945 0 := (by exact_mod_cast (hP 0).1)
          push_cast at h1; linarith [(Nat.cast_nonneg (w708367 0) : (0 : ℝ) ≤ _)])
      w916902 w242979 hΛ (by rw [w236722]; exact w032394)
      (fun n hn => w938125.trans (by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 ε) hn
        rwa [Real.log_rpow hx0] at this))
      (fun n hn => by
        have h1 : d * w189078 * Real.log x ≤ δ / 2 * n :=
          w938553.trans (mul_le_mul_of_nonneg_left hn (by positivity))
        calc d * w189078 * Real.log x ^ 2 = (d * w189078 * Real.log x) * Real.log x := by ring
          _ ≤ (δ / 2 * n) * Real.log x := mul_le_mul_of_nonneg_right h1 w792959.le
          _ = δ / 2 * Real.log x * n := by ring)
      w383267 w594156 ι w501155 num start w160013 w054873 hdisj

end w920300
