import P.M89658
import P.M40766
import P.M49428
import P.M01207
import P.M98376

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171 w544844 w660530)
open w439130.G (w036615 w536022)

namespace v567216

private theorem w819358 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : w036615 dep, G.w036615.v153197 b₀ = l ∧ G.w036615.v879376 b₀ = 0 ∧ ∀ β : w036615 dep, G.w036615.v153197 β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem w854677 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (w544844 (n := n) o i : Fin n → ℝ≥0) = w152791 ⟨o, ho⟩ i := by
  funext j
  unfold w544844 w152791
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : v166225} {n : ℕ}

private theorem v854966 (K : v479324 A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [v479324.val, add_mul, Finset.sum_add_distrib]

private theorem v767216 (K : v479324 A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [v479324.val]

private theorem w168284 (K : v479324 A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.v129527) := by
  simp [v479324.val, Pi.single_apply, K.w588876]

private theorem w830049 {ι : Type} [DecidableEq ι] (K : v479324 A n) {dep : ι → ℕ} {l : ι}
    {b₀ : w036615 dep} (hb₀ : G.w036615.v153197 b₀ = l) (huniq : ∀ β : w036615 dep, G.w036615.v153197 β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.v129527) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (w107972 : K.val (z' l) = K.val (z l) + c) :
    w025540 (fun _ : Unit => ((b₀, false) : w536022 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (w346892 K dep z) = w346892 K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [w025540, w346892, G.v099498]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [w025540, w346892, G.v099498, hb₀, w107972, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.w036615.v153197 β ≠ l := fun h => hβ (huniq β h)
      have w713276 : ((b₀, false) : w536022 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [w025540, w346892, G.v099498, w713276, hoff _ hl]

private theorem w779751 (X Y : A.M.Sub Unit) : w919496.rel X Y ≤ 1 := by
  have mass : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have h₁ := w694147.w021539 X
  have h₂ := w694147.w919790 (X ⊓ Y)
  rw [w919496.rel]
  linarith

private theorem w517609 (house : w246908) (K : v479324 A n) (hN : K.w306008) (c : K.C → ℤ) (X : ℝ)
    (hX : ∀ I, 0 ≤ X - K.v187697 I) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp (X - K.v187697 I)) :
    w168457 (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have w417636 : 0 ≤ K.J / K.Q := div_nonneg hN.w705503.le hN.w955518.le
  have w966046 : 0 ≤ X := by linarith [hX ∅, (hN.w981560 ∅).1]
  have w220495 : ∀ I, w168457 ((c I : A.v129527) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.v129527) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.v129527) 0).2.2.2.2.2.2.1 (c I) (X - K.v187697 I) (hX I) (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.v129527) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.v129527) * K.mon I)
    (X + K.J / K.Q) (add_nonneg w966046 w417636) w220495).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have w462571 : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 w462571
    have hr := hN.field.2.1
    linarith
  simp only [v479324.val]
  linarith

private theorem w479437 {K : v479324 A n} (hN : K.w306008) {len G w573261 r : ℝ}
    (hlen : len ≤ G * w573261 * r) (w736210 : 0 ≤ G) (w202065 : G ≤ K.Q * K.lam) (w289781 : 0 ≤ w573261)
    (hlu : w573261 ≤ K.w922789) (hr : r ≤ 1) : len ≤ 3 * K.w485201 2 * K.J := by
  have w281186 := hN.w705503
  have w663348 : K.w922789 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.w846178.2.1, hN.w846178.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.w485201 59 * K.J := by
    rw [v479324.w306008.w759747]
    have := (hN.w654653 59).ne'
    field_simp
  have h₁ : G * w573261 * r ≤ G * K.w922789 := by
    have := mul_le_mul_of_nonneg_left hlu w736210
    have h0 : 0 ≤ G * w573261 := mul_nonneg w736210 w289781
    nlinarith
  have h₂ : G * K.w922789 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul w202065 w663348 (by linarith [hN.w846178.1]) (mul_nonneg hN.w955518.le hN.w885716.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.w841343 (i := 2) (j := 59) (by norm_num)) w281186.le
  have h₄ := mul_pos (hN.w317451 2) w281186
  linarith

private theorem w973104 {K : v479324 A n} (hN : K.w306008) {mid Lw w218667 w673381 hg w894435 : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.w485201 4 ≤ Lw)
    (w916902 : Lw * mid ≤ K.k * w218667 - w673381 + w894435) (hHL : K.k * (hg - 3 * K.w485201 9 * K.lam * K.J) ≤ w673381)
    (w252782 : w218667 ≤ hg + K.w485201 60 * K.lam * K.J) (w575453 : w894435 ≤ K.J) : mid ≤ 5 * K.w485201 5 * K.J := by
  have w942730 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have w281186 := hN.w705503
  have w728137 : K.w485201 4 * K.w485201 5 = K.w485201 9 * K.lam := v479324.w306008.w418016 4 5
  have w077346 : K.J ≤ K.k * K.w485201 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.w485201 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.w829988 (by norm_num))) hN.w582702
    exact le_mul_of_one_le_left w281186.le h₂
  have w264636 : (K.k : ℝ) * (K.w485201 60 * K.lam * K.J) ≤ K.k * (K.w485201 9 * K.lam * K.J) := by
    have h₁ := hN.w841343 (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.w885716.le) w281186.le
    exact mul_le_mul_of_nonneg_left h₂ w942730.le
  have w732115 := mul_le_mul_of_nonneg_left w252782 w942730.le
  have w635146 : (K.k : ℝ) * K.w485201 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.w485201 4 * mid ≤ (K.k : ℝ) * K.w485201 4 * (5 * K.w485201 5 * K.J) := by
    have e : (K.k : ℝ) * K.w485201 4 * (5 * K.w485201 5 * K.J) = 5 * (K.k * K.w485201 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.w485201 4 * (5 * K.w485201 5 * K.J) = 5 * (K.k * (K.w485201 4 * K.w485201 5) * K.J) by
        ring, w728137]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos w942730 (hN.w317451 4))

private theorem w655293 {K : v479324 A n} (hN : K.w306008)
    {w210861 w349201 w064420 w055013 w701788 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : w210861 ≤ w349201 + w064420) (t₂ : w064420 ≤ w055013 + w701788)
    (l₁ : w349201 ≤ G * r₁) (l₂ : w701788 ≤ G * r₂) (hmid : w055013 ≤ 5 * K.w485201 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.w485201 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (w187344 : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.w485201 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : w210861 ≤ 3 * K.w485201 2 * K.J := by
  have w281186 := hN.w705503
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.v170258 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.v170258 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.w654653 4).ne'
  have w308160 := hN.w885716.ne'
  have hr₁' : 2 * (2 * K.w485201 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [v479324.w306008.w759747]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.w485201 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [v479324.w306008.w759747]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at w187344
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have w686241 : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.w955518
    have := hN.w885716
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) w686241
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.w485201 3 * K.J := by
    rw [v479324.w306008.w759747]
    have := (hN.w654653 3).ne'
    field_simp
    ring
  have hfin : 90 * K.w485201 3 * K.J + 5 * K.w485201 5 * K.J ≤ 3 * K.w485201 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.w059576 (i := 2) (j := 3) (by norm_num)) w281186.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.w059576 (i := 2) (j := 5) (by norm_num)) w281186.le
    have h₄ := mul_pos (hN.w317451 2) w281186
    linarith
  linarith

end v567216

theorem w443730 : w818701 := by
  intro house w223887 w806775 w889512 w257786 w164790 w343190 w678402 w855470 w791201 A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz w578199 w573381 hu w115613 w298011 hG₁ hG₂ hs
  obtain ⟨b₀, w464050, w745716, w785404⟩ := v567216.w819358 w578199
  have w718680 : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [w464050]
    · have w061750 : G.w036615.v153197 β ≠ l := fun h => hβ (w785404 β h)
      simp [hβ, w061750]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : w036615 dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [w718680 β]
    constructor
    · split_ifs <;> simp
    · simp
  have w600210 : w660530 s (0 : w036615 dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [w718680 b₀]; simp)⟩
  have mk := w223887 K hN
  obtain ⟨-, hframe⟩ := w889512 K
  have w727006 := K.S.w727006
  obtain ⟨w181829, w255198, w252782, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, w357961.w080701.Loc (a.F α) := a.w024166.1
  have w332728 := hN.w955518
  have w281186 := hN.w705503
  have w053627 : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.w695891 (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have w306636 : 0 < K.k := by omega
  have w942730 : (0 : ℝ) < K.k := by exact_mod_cast w306636
  have w993134 : (K.k : ℝ) ≤ Real.exp K.w922789 := hN.nodes.2.2.2.2.1
  have w866138 : K.w922789 ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left w281186.le (hN.w654653 12)
      (hN.v321964 (i := 12) (j := 60) (by norm_num))
    linarith [hN.w846178.2.1, hN.w846178.2.2.1]
  have w131380 : K.sig ≤ K.lam := by linarith [hN.w861241.2, hN.w885716]
  have w163247 := hN.w815583
  have w202065 : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul w298011 w131380 w163247.le w332728.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact w573381 (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have w544497 := w727006.len.le a.q (u ^ G₀)
  have w033166 : ∀ X Y : A.M.Sub Unit,
      A.B.w955899 a.q (u ^ G₀) X Y ≤ G₀ * w370835 u * w919496.rel X Y := by
    intro X Y
    rw [← w115613]
    exact (w544497 X Y huG).2
  have w177612 : ∀ z' : ι → K.C → ℤ, a.w668408 z' → w878527 K a.q a.w892880 2 z' := fun z' h l' I =>
    (h l' I).trans (by gcongr; norm_num)
  have w289781 : 0 ≤ w370835 u := (house u 0).1
  have w480655 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have w480935 : 3 * K.x ≤ a.w892880 l * Real.log ((a.q : ℕ) : ℝ) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply w573381
    have h0 : z l = 0 := by
      funext I
      have h₁ := hz l I
      rw [← Real.exp_log (pow_pos w480655 (a.w892880 l)), Real.log_pow] at h₁
      exact hN.w579607 hlt (by norm_num) h₁
    rw [h0]
    exact v567216.v767216 K
  have w358974 : K.w654594 (a.w892880 l * Real.log ((a.q : ℕ) : ℝ)) ∅ = K.J / (K.Q : ℝ) ^ 12 := by
    rw [v479324.w654594, if_pos w480935, v479324.v187697, if_pos rfl, sub_zero]
  let w011396 : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let w403459 : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have w595136 : ∀ v, w403459 v ≠ 0 := fun v => by simp only [w403459]; omega
  by_cases w925635 : ∃ v, -K.val (z l) = ((w403459 v : ℤ) : A.v129527)
  ·
    obtain ⟨v, hv'⟩ := w925635
    have w616323 : K.val (z l) = ((-(w403459 v) : ℤ) : A.v129527) := by rw [Int.cast_neg, ← hv', neg_neg]
    have w740289 : w370835 u ≤ K.w922789 := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 w573381 hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.v129527) 0).2.2.2.2.2.2.1 (-(w403459 v)) K.w922789 (by linarith [hN.w846178.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [w403459]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [w616323] at h₁ h₂
      linarith
    exact v567216.w479437 hN (w033166 _ _) (Nat.cast_nonneg G₀) w202065 w289781 w740289
      (v567216.w779751 _ _)
  simp only [not_exists] at w925635
  have w525928 : ∀ v, w878527 K a.q a.w892880 2 (w011396 v) := by
    intro v l' I
    have h₁ := hz l' I
    have w094685 : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.w892880 l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.w922789 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 w866138
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have w240005 : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.w892880 l' * Real.exp (K.w654594 (a.w892880 l' * Real.log ((a.q : ℕ) : ℝ)) I) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          rw [w358974]
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((w011396 v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [w011396, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.w892880 l' * Real.exp (K.w654594 (a.w892880 l' * Real.log ((a.q : ℕ) : ℝ)) I)) := by
        linarith
  have w826729 : ∀ v, K.val (w011396 v l) = K.val (z l) + ((w403459 v : ℤ) : A.v129527) := by
    intro v
    simp only [w011396, w403459, Pi.add_apply, Pi.single_eq_same]
    rw [v567216.v854966, v567216.w168284]
  have w275348 : ∀ v, w932892 (w060389 (a.mv (w011396 v)) a.F) (v987712 (w093002 K dep (w011396 v)) a.F) K.π ∧
      w673423 (w093002 K dep (w011396 v)) (K.w581994 (w536022 dep))
        (w025540 (fun _ : Unit => ((b₀, false) : w536022 dep)) (fun _ => (b₀, true))
          (fun _ => ((w403459 v : ℤ) : A.v129527)) (w346892 K dep z)) := by
    intro v
    refine ⟨a.w616100 _ (w525928 v), ?_⟩
    have hp := (hframe dep (w011396 v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [v567216.w830049 K w464050 w785404 z (w011396 v) _ (fun l' hl' => by
      simp [w011396, Pi.single_eq_of_ne hl']) (w826729 v)]
  have w425870 : w004246 (fun j : Fin n => G.wt dep s 0 (((b₀, false) : w536022 dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : w536022 dep), j)) := by
    have ho : G.w036615.v879376 b₀ < n := by rw [w745716]; exact hN.w054410
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : w536022 dep), j)) =
        w544844 (G.w036615.v879376 b₀) (0 + 1) := by
      funext j
      simp [G.wt, w544844, w745716, w718680]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : w536022 dep), j)) =
        w544844 (G.w036615.v879376 b₀) 0 := by
      funext j
      simp [G.wt, w544844, w745716]
    rw [e₁, e₀, v567216.w854677 ho, v567216.w854677 ho]
    exact w864363 _ 0
  obtain ⟨C, hCD, w734601⟩ := w164790 K hN a.F (K.w581994 (w536022 dep)) (w346892 K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) w403459 (fun v => a.mv (w011396 v)) (fun v => w093002 K dep (w011396 v))
    hloc (by simp) w425870 (fun v w h => by simpa [w403459, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [w403459]
      rw [abs_of_nonneg (by positivity)]
      omega)
    w181829 w255198 (fun P => (hframe dep z z).2.2.2.2.1 P) w275348
  have w045678 : w168457 (0 : A.v129527) ≤ 3 * K.J := by
    have := (house (0 : A.v129527) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have w083485 : ∀ v, (0 : A.v129527) ≠ ((w403459 v : ℤ) : A.v129527) := fun v h => by
    have h' : ((w403459 v : ℤ) : A.v129527) = 0 := h.symm
    exact w595136 v (by exact_mod_cast h')
  have w142431 : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have w456577 : w168457 (K.val (z l)) ≤ 3 * K.J := by
    have hX : ∀ I, 0 ≤ a.w892880 l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 - K.v187697 I :=
      fun I => by linarith [(hN.w981560 I).2, hN.w846178.2.2.2.2.2, div_pos w281186 (hN.w654653 12)]
    have hb := v567216.w517609 house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      rw [v479324.w654594, if_pos w480935] at h₁
      rwa [add_sub_assoc, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos w480655 _)])
    have h₁ := (a.w382937 l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left w281186.le (by norm_num) hN.w311877
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left w281186.le w332728
        (by simpa using hN.v321964 (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.w144903
      have := hN.w189020 (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.w311877]
    linarith
  have w225177 : w370835 u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 w573381 hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have w538446 := v567216.w830049 K w464050 w785404 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have w399096 := v567216.w830049 K w464050 w785404 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, v567216.v767216, add_neg_cancel])
  have hlhs : w168457 (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact w456577
  have w253253 := w734601 0 w045678 w083485
  rw [w538446] at w253253
  have w267843 := w734601 (-K.val (z l)) hlhs w925635
  rw [w399096] at w267843
  have w500537 : ∀ β, s β ≤ (0 : w036615 dep → ℝ≥0) β ∨
      Function.update z l 0 (G.w036615.v153197 β) = (0 : ι → K.C → ℤ) (G.w036615.v153197 β) := by
    intro β
    by_cases hβ : G.w036615.v153197 β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have w230692 := w257786 K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ w500537 w267843
  have rk := w806775 K hN a.F (w346892 K dep z)
  have w407006 := w806775 K hN a.F (K.w581994 (w536022 dep))
  have w439201 := w806775 K hN a.F (w346892 K dep 0)
  have w686350 := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at w686350
  have w266882 := rk.back (w093002 K dep z) (w093002 K dep (-z)) (K.w581994 (w536022 dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.w616100 z (w177612 z hz)) ((hframe dep z z).2.2.1) w686350 w253253
  have w634409 : (K.k : ℝ) * (2 * K.w485201 60) ≤ K.k * K.w485201 50 := by
    have h₁ := hN.w059576 (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.w317451 60
    exact mul_le_mul_of_nonneg_left (by linarith) w942730.le
  have w251242 : (K.k : ℝ) * (2 * K.w485201 60) ≤ K.k * K.w485201 52 := by
    have h₁ := hN.w059576 (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.w317451 60
    exact mul_le_mul_of_nonneg_left (by linarith) w942730.le
  have w586426 : 2 ≤ K.Q ^ 10 := by
    have := hN.w695891 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := w343190 a hN shape K.k s 0 ((a.mv z)⁻¹ • C.v892529 0) w306636 hwk
    (w407006.mono _ _ _ _ _ _ _ _ w266882 w634409 (by norm_num) w586426)
  rw [(mk.mv (a.mv z)⁻¹ (C.v892529 0) w253253.1.1).1] at hHL
  have hce := hN.w317795
  obtain ⟨c, hc₁, hc₂, w916902⟩ := w727006.w482450.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.w485201 4⌉₊)
    ((K.k : ℤ) * V.w499190 s 0 b - ((K.k * ⌈K.w485201 4⌉₊ : ℕ) : ℤ)) w053627 (neg_ne_zero.2 w573381)
    (dvd_neg.2 hu) w595136 w925635 (Nat.mul_pos w306636 hce.2.2.1)
  have w881833 : ∑ v, A.D (a.mv (w011396 v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [w881833] at w916902
  have w431313 : (K.k : ℤ) * V.w499190 s 0 b - (K.k : ℤ) * (⌈K.w485201 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have w398000 : c ≤ (K.k : ℤ) * V.w499190 s 0 b := by
    push_cast at hc₂
    linarith
  have w865293 : (K.k : ℝ) * (V.w499190 s 0 b : ℝ) - (K.k : ℝ) * (⌈K.w485201 4⌉₊ : ℝ) < c := by
    exact_mod_cast w431313
  have w783691 : (c : ℝ) ≤ (K.k : ℝ) * (V.w499190 s 0 b : ℝ) := by exact_mod_cast w398000
  have w695075 : -(⌈K.w485201 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.w499190 s 0 b ∧
      (c : ℝ) / K.k - V.w499190 s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.w499190 s 0 b = ((c : ℝ) - K.k * V.w499190 s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ w942730]
      linarith
    · rw [div_le_iff₀ w942730]
      linarith
  have w190968 : |(c : ℝ) / K.k - V.w499190 s 0 b| ≤ 2 * K.w485201 4 := by
    rw [abs_le]
    constructor <;> linarith [w695075.1, w695075.2, hce.2.1]
  have hw₁ := V.w247121 s 0 b
  have hw₂ := V.w247121 s 0 (b - g)
  have w302935 : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have w967783 : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.w499190 s 0 (b - g)| ≤
      5 * K.w485201 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [w302935]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.w829988 (i := 4) (by norm_num)
    constructor <;> linarith [w695075.1, w695075.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := w678402 a hN shape K.k 2 z s 0 (C.v892529 0) c (V.w499190 s 0 b) (2 * K.w485201 4) w306636 w600210
    (rk.mono _ _ _ _ _ _ _ _ w253253 w251242 (by norm_num) le_rfl) w190968
  have ts₂ := w678402 a hN shape K.k 2 0 s 0 (C.v892529 (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.w499190 s 0 (b - g)) (5 * K.w485201 4) w306636 w600210
    (w439201.mono _ _ _ _ _ _ _ _ w230692 w251242 (by norm_num) le_rfl) w967783
  rw [w302935] at ts₂
  have w824459 : a.w668408 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have w674005 := ((w791201 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, w600210⟩).1
  have w389710 := ((w791201 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨w824459, w600210⟩).1
  have w987972 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.w695891 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (w855470 a hN shape).2 _ _ _ _ _ _ _ w674005 ts₁ w987972.1
  have w187344 := (w855470 a hN shape).2 _ _ _ _ _ _ _ ts₂ w389710 w987972.2
  have hmid := v567216.w973104 hN (by exact_mod_cast w306636) (w544497 _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 w942730.le) w916902 hHL w252782
    hN.nodes.2.2.2.2.2.1
  have w572382 : (G₀ : ℝ) * w370835 u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul w202065 w225177 w289781 (mul_nonneg w332728.le hN.w885716.le)
  have hd₁ := w919496.w387477 (V.val ⟨z, s, 0, b⟩) ((C.v892529 0).step c)
  have hd₂ := w919496.w387477 ((C.v892529 (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact v567216.w655293 hN (w727006.len.w881442 _ _ _ _ _ huG) (w727006.len.w881442 _ _ _ _ _ huG)
    (w033166 _ _) (w033166 _ _) hmid w572382 (w919496.w858848 _ _) (w919496.w858848 _ _) hd₁ hd₂
    dA w187344

end w439130.w906888.w682013.v992012
