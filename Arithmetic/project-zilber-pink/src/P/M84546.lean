module
public import P.M75994
public import P.M45469
public import P.M46026
public import P.M55214
public import P.M42796
public import P.M49943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

private lemma w088542 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : v108763 j I m μ ≤ 1 := by
  unfold v108763
  split_ifs
  · by_cases h : μ ∈ I <;> simp [h]
  · simp

private lemma w944519 (j : ℕ) : v108763 j (∅ : Set ℝ) = 0 := by
  funext m μ
  unfold v108763
  split_ifs <;> simp

private lemma w715281 (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    Measurable (v108763 j I m) := by
  unfold v108763
  split_ifs
  · exact measurable_const.indicator hI
  · exact measurable_const

private lemma w154989 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : v108763 j I (m + 1) μ ≤ v108763 j I m μ := by
  unfold v108763
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · simp
  · exact le_rfl

private lemma w424732 {n : ℕ} (s : Finset ℕ) (j : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hj : ∀ d ∈ s, j d ≤ n) (hI : ∀ d ∈ s, MeasurableSet (I d)) :
    w849085 n (∑ d ∈ s, v108763 (j d) (I d)) := by
  refine ⟨fun m => ?_, ⟨s.card, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Finset.sum_apply]
    have h := Finset.measurable_sum s (f := fun d μ => v108763 (j d) (I d) m μ)
      (fun d hd => w715281 (j d) (hI d hd) m)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  · simp only [Finset.sum_apply]
    calc ∑ d ∈ s, v108763 (j d) (I d) m μ ≤ ∑ _d ∈ s, (1 : ℝ≥0) :=
          Finset.sum_le_sum fun d _ => w088542 _ _ _ _
      _ = s.card := by simp
  · simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun d _ => w154989 _ _ _ _
  · funext μ
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : ¬ m < j d := by have := hj d hd; omega
    simp [v108763, this]

private lemma w656267 {ω : v052466} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S)
    (w604799 : w323743 ω S n (fun _ : Unit => q)) : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨w463900, hq⟩ := w604799 ()
  have h4 := hq P hP
  have w094430 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
  have w773064 : (0 : ℝ) < (P : ℝ) ^ n := pow_pos w094430 n
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hle : (P : ℝ) ^ n ≤ q := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log w773064 hle
    _ ≤ S := w463900

private lemma w982446 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.v753664 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem w279126 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : w222413 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G T : ℝ) (Y n q : ℕ) [NeZero q] (p : ℕ → ℝ),
    w.w913560 ω S G → w.w809109 ≤ T → 100 ≤ T → T ^ c ≤ S → w.w183439 ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ n → (n : ℝ) ≤ S → 1 ≤ p 0 → (∀ d < n, p d ≤ p (d + 1)) →
    (∀ d < n, (S * p (d + 1) / p d) ^ c ≤ p d) → (p n * S) ^ c ≤ Y → (p n * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (p n * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T → w.w323743 ω S n (fun _ : Unit => q) →
    ∑ d ∈ Finset.range n, p (d + 1) * T ^ c ≤ G →
    w.v753664 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ d ∈ Finset.range n, v108763 (d + 1) (Set.Ioc (p d) (p (d + 1))))
      β (fun _ => q) (∑ d ∈ Finset.range n, p (d + 1) * T ^ c + S ^ 30) (n / T + 1 / S) := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c, ?_⟩
  intro w ω β S G T Y n q w190203 p hreg w916902 hT hTS w223238 w981415 hn1 hnS hp0 hmono w424931 w395747 w347985 w389952 w679150 w604799 hG
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have key : ∀ k d, d + k ≤ n → p d ≤ p (d + k) := by
    intro k
    induction k with
    | zero => intro d _; simp
    | succ k ih =>
      intro d hd
      calc p d ≤ p (d + k) := ih d (by omega)
        _ ≤ p (d + k + 1) := hmono (d + k) (by omega)
  have w909397 : ∀ d ≤ n, p d ≤ p n := by
    intro d hd
    have := key (n - d) d (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  have w750685 : ∀ d ≤ n, 1 ≤ p d := by
    intro d hd
    have := key d 0 (by omega)
    simp only [zero_add] at this
    linarith
  set s := (Finset.range n).filter (fun d => p d < p (d + 1)) with w333378
  have w994970 : s ⊆ Finset.range n := Finset.filter_subset _ _
  have w530532 : s.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  set a : ℕ → Nat.Primes → Unit → ℕ → ℝ → ℝ≥0 := fun d _ _ => v108763 (d + 1) (Set.Ioc (p d) (p (d + 1)))
    with w112074
  have w236722 : (0 : ℝ) < T ^ c := pow_pos w404670 c
  have w663595 : ∀ d ∈ Finset.range n, 0 ≤ p (d + 1) * T ^ c := by
    intro d hd
    have := w750685 (d + 1) (by simp at hd; omega)
    positivity
  have w931515 := w656267 (by linarith) w604799.v886128
  have w171476 : ∀ t ⊆ Finset.range n, w263960 ω S n (∑ d ∈ t, a d) := by
    intro t ht
    refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, w931515⟩
    · have : (∑ d ∈ t, a d) P α = ∑ d ∈ t, v108763 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
        simp [w112074, Finset.sum_apply]
      rw [this]
      exact w424732 t _ _ (fun d hd => by have := ht hd; simp at this; omega)
        (fun d _ => measurableSet_Ioc)
    · have h1 : ((∑ d ∈ t, a d) P α m μ : ℝ) ≤ t.card := by
        have : (∑ d ∈ t, a d) P α m μ ≤ ∑ _d ∈ t, (1 : ℝ≥0) := by
          simp only [Finset.sum_apply, w112074]
          exact Finset.sum_le_sum fun d _ => w088542 _ _ _ _
        have h2 : ((∑ _d ∈ t, (1 : ℝ≥0) : ℝ≥0) : ℝ) = t.card := by simp
        exact (NNReal.coe_le_coe.mpr this).trans h2.le
      have : (t.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card ht).trans (by simp)
      linarith
  have w313712 : ∀ d ∈ s, w263960 ω S n (a d) := by
    intro d hd
    have := w171476 {d} (by simpa using w994970 hd)
    simpa using this
  have w347990 : ∀ d ∈ s, w.v753664 ω S n (a d) β (fun _ => q) (p (d + 1) * T ^ c) T⁻¹ := by
    intro d hd
    have hdn : d < n := by simpa using w994970 hd
    have hlt : p d < p (d + 1) := (Finset.mem_filter.mp hd).2
    have hhi : p (d + 1) ≤ p n := w909397 (d + 1) (by omega)
    have w461631 : (p (d + 1) * S) ^ c ≤ (p n * S) ^ c :=
      pow_le_pow_left₀ (by have := w750685 (d + 1) (by omega); positivity)
        (mul_le_mul_of_nonneg_right hhi hS0) c
    have w515559 : (0 : ℝ) ≤ (Y : ℝ) ^ n := by positivity
    exact hc w ω β S G T (p d) (p (d + 1)) Y n (d + 1) q hreg w916902 hT hTS w223238 w981415 (by omega) (by omega)
      (w750685 d (by omega)) (w424931 d hdn) hlt (w461631.trans w395747) (w461631.trans w347985)
      ((mul_le_mul_of_nonneg_left w461631 w515559).trans w389952) w679150
  have w662413 : ∑ d ∈ s, p (d + 1) * T ^ c ≤ ∑ d ∈ Finset.range n, p (d + 1) * T ^ c :=
    Finset.sum_le_sum_of_subset_of_nonneg w994970 (fun d hd _ => w663595 d hd)
  have w836543 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsum := w883580.Field.v690086.w178017.v753664.v078602 hreg s ((by exact_mod_cast w530532 : (s.card : ℝ) ≤ n).trans hnS) w313712
    (w171476 s w994970) w604799 (B := fun d => p (d + 1) * T ^ c) (e := fun _ => T⁻¹)
    (fun d hd => (Finset.single_le_sum w663595 (w994970 hd)).trans hG) (w662413.trans hG)
    (fun _ _ => w836543) w347990
  have w887369 : (fun (_ : Nat.Primes) (_ : Unit) =>
      ∑ d ∈ Finset.range n, v108763 (d + 1) (Set.Ioc (p d) (p (d + 1)))) = ∑ d ∈ s, a d := by
    funext P α
    simp only [Finset.sum_apply, w112074, w333378]
    symm
    refine Finset.sum_filter_of_ne fun d _ w713276 => ?_
    by_contra hlt
    apply w713276
    rw [Set.Ioc_eq_empty hlt, w944519]
  rw [w887369]
  refine w982446 hsum (by linarith) ?_
  have : ∑ _d ∈ s, T⁻¹ ≤ (n : ℝ) / T := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w530532) (inv_nonneg.mpr w404670.le)
  linarith

end w883580.Field.v690086
