module
public import P.M52190
public import P.M77087
public import P.M09715
public import P.M18546
public import P.M05108
public import P.M03521
public import P.M43006
public import P.M81098
public import P.M36656
public import P.M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580

set_option maxHeartbeats 800000 in
theorem w099663 (hL : w222413) (hP : w932320) (hR : w127755) : w796216 := by
  obtain ⟨w950458, w332812, w239323⟩ := w259058 hP
  obtain ⟨w084419, w427857, w982678⟩ := w894937 hL hP hR
  have hκ : 10 ≤ max w950458 w084419 := le_trans w332812 (le_max_left _ _)
  obtain ⟨c, c', hc, w080981⟩ := w214310 (max w950458 w084419) hκ
  refine ⟨c, c', by omega, ?_⟩
  intro w m ℓ sc sc₁ g L w672386 hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ w020212 w019538 w972640 w106278 w146394 w364097 w033673 hη
    vr j₀ wd M a w012822 htop hT
  obtain ⟨h, k, S, G, w784561, w578794, hτ, he, w609517, w171938⟩ :=
    w080981 m ℓ sc g L w672386 hℓ hn w972640 w106278 w146394 w364097 w033673 hη w012822 htop hT
  change w264242 (max w950458 w084419) sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd at w784561
  have w496389 := w784561.mono w332812 (le_max_left _ _)
  have w951526 := w784561.mono w427857 (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := w106278.2.2.2.2.2.2.1
  have w294601 : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := w972640.trans_eq (congrArg (fun t => 4 * t) hlo)
  have w829658 := w784561.w986261
  have w304552 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) w829658
    exact_mod_cast this
  have w721472 := w784561.w864745
  have w155656 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) w829658
  have w702062 : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have w931902 : 0 < (m : ℝ) * wd := by positivity
  have hj := w264242.w216130 g L
  have w231581 := w784561.w378657
  have w009678 : 2 ≤ c := by omega
  have w670156 : w163219 (1 / 20) (w139866 (200 * ℓ) (1 / 20)) :=
    w120115 (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η) := by
    have := w784561.top_le; linarith
  obtain ⟨iA, w563421, hE⟩ := w031576 (A := 2 ^ h) (m := m) (j₀ := g.w274817 L)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) w670156 g Nat.one_le_two_pow w304552 hj w784561.w717292
    w784561.w093039 w784561.w169501 hK w784561.w551512
  have w193190 : w878463 g L m h ℓ wd iA w563421 := hE
  have w246785 := w784561.w330172 w193190.1
  set A := 2 ^ h with w948971
  set rr : ℕ → ℝ := fun α => g.β * Real.exp (w563421 α * g.η) / ((m : ℝ) ^ 2 * wd) with w227885
  simp only [M, a]
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans w231581 (le_self_pow₀ (by linarith) (by omega))
  have hsr : ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 = ∑ α : Fin A, (A : ℝ) * rr α :=
    (w286980 (fun p => rr p.1)).trans (by simp)
  have hcard : ((A * A : ℕ) : ℝ) = ∑ _α : Fin A, (A : ℝ) := by simp
  refine ⟨A * A, fun x => rr (finProdFinEquiv.symm x).1, fun x => (w347701 w246785 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x => iA (finProdFinEquiv.symm x).1, fun x => w563421 (finProdFinEquiv.symm x).1,
    fun x => w173933 m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, w007561 m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w948971]; positivity
  · exact w784561.w540283.trans w578794
  · have hk := (w944500 w246785).1
    have w463900 := w784561.w393300 w009678
    have hlm : 0 < Real.log m := Real.log_pos (by linarith)
    calc (m : ℝ) / ℓ ^ c ≤ m / (2000 * Real.log m) :=
          div_le_div_of_nonneg_left w155656.le (by positivity) w463900
      _ ≤ w007561 m := hk
  · exact (w944500 w246785).2
  · intro x
    obtain ⟨hr1, w367731⟩ := w246785.w058798 _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, w367731, ?_, w246785.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [w689377 w246785 (finProdFinEquiv.symm x).1.isLt]
    exact w058764 w246785 _ (finProdFinEquiv.symm x).2.isLt
  · intro x
    exact w246785.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · intro x i h1 h2
    exact w416446 w246785 (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := w246785.tiles _ (finProdFinEquiv.symm x).1.isLt
    show w651953 g L m A k wd (rr (finProdFinEquiv.symm x).1) (w563421 (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold w651953
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := w193190.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := w691037 g
    have w105879 : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left w105879 w931902.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right w105879 w931902.le
      linarith
  · intro x
    exact w901340 w246785 _ _
  · intro x μ hμ
    have hμ' : g.w274817 L ≤ μ := hμ
    obtain ⟨h1, h2⟩ := w475577 w246785 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left w931902.le hc1) hμp.le
  · intro x μ μ' hμ hμμ'
    exact w922912 w246785 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ μ' hμ hμμ'
    exact w547811 w246785 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ hμ hμ'
    exact w290119 w246785 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμ'
  · intro μ hμ
    have hμ' : 2 * g.w274817 L ≤ μ := hμ
    constructor
    · have key : ∀ α : Fin A, (A : ℝ) * rr α * w007561 m * w155627 (μ / wd) - 200 * A ≤
          ∑ a : Fin A, rr α * w173933 m A wd (rr α) a (rr α * μ) := by
        intro α
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => w173933 m A wd (rr α) a (rr α * μ))]
        have h1 := w731642 w246785 α.isLt hμ'
        obtain ⟨hr1, w367731⟩ := w246785.w058798 _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right w367731 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * w007561 m * w155627 (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * w007561 m * w155627 (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * w007561 m * w155627 (μ / wd) - ((A * A : ℕ) : ℝ) * ℓ ^ c
          ≤ ∑ α : Fin A, ((A : ℝ) * rr α * w007561 m * w155627 (μ / wd) - 200 * A) := by
            rw [hsr, hcard, e1, e2, Finset.sum_sub_distrib]
            exact sub_le_sub le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc w671926])
        _ ≤ ∑ α : Fin A, ∑ a : Fin A, rr α * w173933 m A wd (rr α) a (rr α * μ) :=
            Finset.sum_le_sum fun α _ => key α
        _ = ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * w173933 m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (rr (finProdFinEquiv.symm x).1 * μ) :=
            (w286980 (fun p => rr p.1 * w173933 m A wd (rr p.1) p.2 (rr p.1 * μ))).symm
    · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * (w347701 w246785 α a α.isLt).w024352 (rr α * μ) ≤
          (A : ℝ) * rr α * w007561 m * w155627 (μ / wd) + 200 * A := by
        intro α
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => (w347701 w246785 α a α.isLt).w024352 (rr α * μ))]
        have h1 := w310036 w246785 α.isLt hμ'
        obtain ⟨hr1, w367731⟩ := w246785.w058798 _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right w367731 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * w007561 m * w155627 (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * w007561 m * w155627 (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * (w347701 w246785 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).w024352 (rr (finProdFinEquiv.symm x).1 * μ)
          = ∑ α : Fin A, ∑ a : Fin A, rr α * (w347701 w246785 α a α.isLt).w024352 (rr α * μ) :=
            w286980 (fun p => rr p.1 * (w347701 w246785 p.1 p.2 p.1.isLt).w024352 (rr p.1 * μ))
        _ ≤ ∑ α : Fin A, ((A : ℝ) * rr α * w007561 m * w155627 (μ / wd) + 200 * A) :=
            Finset.sum_le_sum fun α _ => key α
        _ ≤ (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * w007561 m * w155627 (μ / wd) + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
            rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
            exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc w671926])
  · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * ((w347701 w246785 α a α.isLt).n : ℝ) ≤
        4 * ((A : ℝ) * rr α) * w007561 m + 200 * A := by
      intro α
      rw [← Finset.mul_sum]
      have hn' : ∀ a : Fin A, ((w347701 w246785 α a α.isLt).n : ℝ) = w112677 m A k a := fun a => by
        rw [w689377 w246785]
      simp only [hn']
      rw [Fin.sum_univ_eq_sum_range (fun a => (w112677 m A k a : ℝ))]
      have h1 := w772366 w246785
      obtain ⟨hr1, w367731⟩ := w246785.w058798 _ α.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
      have h3 := mul_le_mul_of_nonneg_right w367731 (by linarith : (0 : ℝ) ≤ 100 * A)
      linarith only [h2, h3]
    have e1 : 4 * (∑ α : Fin A, (A : ℝ) * rr α) * w007561 m =
        ∑ α : Fin A, 4 * ((A : ℝ) * rr α) * w007561 m := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
    calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * ((w347701 w246785 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n : ℝ)
        = ∑ α : Fin A, ∑ a : Fin A, rr α * ((w347701 w246785 α a α.isLt).n : ℝ) :=
          w286980 (fun p => rr p.1 * ((w347701 w246785 p.1 p.2 p.1.isLt).n : ℝ))
      _ ≤ ∑ α : Fin A, (4 * ((A : ℝ) * rr α) * w007561 m + 200 * A) :=
          Finset.sum_le_sum fun α _ => key α
      _ ≤ 4 * (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * w007561 m + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
          rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc w671926])
  · intro w875734 _ w430843 w713750 w169950 hgq w412579 JB
    have w313712 := w784561.w243429
    have w058502 := w021893 w231581 (le_max_left w950458 w084419) hκ hc
    have w549535 := w021893 w231581 (le_max_right w950458 w084419) hκ hc
    constructor
    · have w619423 : ∀ x : Fin (A * A), w755899 w950458 sc.ω m ℓ S wd 1 (w430843 (w347701 w246785 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) := by
        intro x
        obtain ⟨h1, h2, -⟩ := hgq x
        refine (w171938 _ (by exact_mod_cast h1) ?_).mono (le_max_left _ _) w313712
        have h2' : ((w430843 (w347701 w246785 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) ≤ w875734 := by exact_mod_cast h2
        exact (Real.log_le_log (by positivity) h2').trans w169950
      have w354342 : ∀ x : Fin (A * A), Real.exp ((200 * ℓ) ^ (w950458 + 3)) ≤ ((w430843 (w347701 w246785 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) := by
        intro x
        obtain ⟨-, -, h3⟩ := hgq x
        have : (200 * ℓ) ^ (w950458 + 3) ≤ ℓ ^ c := by
          have := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (w950458 + 3); linarith
        push_cast
        exact (Real.exp_le_exp.2 this).trans h3
      have w578199 : ∀ x x' : Fin (A * A), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm x').2 →
          w430843 (w347701 w246785 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 = w430843 (w347701 w246785 (finProdFinEquiv.symm x').1 (finProdFinEquiv.symm x').2 (finProdFinEquiv.symm x').1.isLt).n + 1 := by
        intro x x' hxx'
        rw [w689377 w246785, w689377 w246785, hxx']
      have hPa := w239323 w sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA w563421 finProdFinEquiv.symm
        (fun x => w430843 (w347701 w246785 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) w496389 w193190 hω₁ hn₁ (w020212.trans hlo) (by rw [w019538]; exact w294601)
        (by rw [hT₁]; exact w578794.trans hT) (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he) w619423 w354342 w578199 w412579
      intro X hX
      refine w178017.v090508.mono w (hPa X hX) w578794 ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← w246785.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        calc ((A * A : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (w950458 + 3)
            = ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ (w950458 + 3)) := by ring
          _ ≤ ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * ℓ ^ c :=
            mul_le_mul_of_nonneg_left w058502 (mul_nonneg (Nat.cast_nonneg _) w702062.le)
    · have w619423 := (w609517 w875734 w713750 w169950).mono (le_max_right _ _) w313712
      have hPb := w982678 w sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA w563421 rr w246785 finProdFinEquiv.symm w875734 w951526 w193190
        rfl hn hlo w294601 (w578794.trans hT) hτ he w619423 JB
      intro X hX
      refine w178017.v090508.mono w (hPb X hX) w578794 ?_ le_rfl
      rw [Fintype.card_fin]
      have w966046 : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      have hp0 := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (w084419 + 3)
      calc ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (200 * ℓ) ^ (w084419 + 3)
          ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (4 * (200 * ℓ) ^ (w084419 + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) w966046
        _ ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * ℓ ^ c := mul_le_mul_of_nonneg_left w549535 w966046

end w883580
