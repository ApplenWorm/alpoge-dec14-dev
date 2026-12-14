module
public import P.M75994
public import P.M46026
public import P.M50202
public import P.M40322
public import P.M81228

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

private theorem w649601 (k : ℕ) (lam : ℝ) : Measurable (w883580.w063852 k lam) :=
  (((measurable_const.min ((measurable_id.mul_const _).div_const _)).const_mul 2).sub_const 1).sub
    ((measurable_id.const_mul 2).div_const _)

private theorem w703025 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (w605702 : 0 < lam) (μ : ℝ) :
    w883580.w063852 k lam μ ≤ 1 := by
  unfold w883580.w063852
  rcases le_total 0 μ with hμ | hμ
  · have h1 : min 1 (μ * k / lam) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) w605702.le
    linarith
  · have h1 : min 1 (μ * k / lam) ≤ μ * k / lam := min_le_right _ _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : μ * k ≤ μ * 1 := mul_le_mul_of_nonpos_left hk' hμ
    have h2 : μ * k / lam ≤ μ / lam := by
      rw [div_le_div_iff_of_pos_right w605702]
      linarith
    have h4 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

private theorem w339197 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (w605702 : 0 < lam) (D N m : ℕ) (μ : ℝ) :
    (w883580.v872073 (w883580.w063852 k lam) (1 / (2 * D)) N m μ : ℝ) ≤ N / 4 := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  show ((w825613.v872073 (w883580.w063852 k lam μ) (1 / (2 * D)) N m).toNNReal : ℝ) ≤ N / 4
  rw [Real.coe_toNNReal _ (w825613.w536109 _ _ _ _)]
  exact w825613.w948347 (w703025 hk w605702 μ) he N m

private theorem w866979 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (w605702 : 0 < lam) {D n : ℕ}
    (hD : 1 ≤ D) (w547519 : D ≤ n) (N : ℕ) : w849085 n (w883580.v872073 (w883580.w063852 k lam) (1 / (2 * D)) N) := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  refine ⟨fun m => (w825613.w879959 (w649601 k lam) _ N m).real_toNNReal,
    ⟨(N / 4 : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Real.toNNReal_le_toNNReal (w825613.w948347 (w703025 hk w605702 μ) he N m)
  · exact Real.toNNReal_le_toNNReal (w825613.w333601 he N (Nat.le_succ m))
  · funext μ
    show (w825613.v872073 (w883580.w063852 k lam μ) (1 / (2 * D)) N m).toNNReal = 0
    rw [w825613.w088863 (w703025 hk w605702 μ) hD N (w547519.trans hm), Real.toNNReal_zero]

private theorem w715516 (n : ℕ) : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem w140053 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) :
    w849085 n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, w384773, w852336⟩ := ha
  obtain ⟨w367314, ⟨B, hB⟩, w948139, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (w367314 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (w384773 m μ) (w948139 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, w852336 m hm, hbz m hm, add_zero]

private theorem w893568 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) :
    w849085 n (t • a) := by
  obtain ⟨ham, ⟨A, hA⟩, w384773, w852336⟩ := ha
  refine ⟨fun m => (ham m).const_smul t, ⟨t * A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hA m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · exact mul_le_mul_of_nonneg_left (w384773 m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · rw [Pi.smul_apply, w852336 m hm, _root_.smul_zero]

private theorem w355851 {n : ℕ} (s : Finset ℕ) {a : ℕ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ B ∈ s, w849085 n (a B)) : w849085 n (∑ B ∈ s, a B) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w715516 n
  | insert B s hB ih =>
    rw [Finset.sum_insert hB]
    exact w140053 (ha B (Finset.mem_insert_self B s))
      (ih fun B' hB' => ha B' (Finset.mem_insert_of_mem hB'))

private theorem w171117 {ω : v052466} {S : ℝ} {n : ℕ} {r : ℕ → ℝ → ℝ≥0} (hr : w849085 n r)
    (hrS : ∀ m μ, (r m μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w263960 ω S n (fun (_ : Nat.Primes) (_ : Unit) => r) :=
  ⟨fun _ _ => ⟨fun _ => hr, fun _ => hrS⟩, by simpa using hS, hn⟩

private theorem w472356 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L}
    {ω : v052466} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S) (hq : w.w323743 ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  have w158248 : 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (hq ()).2 P hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (by linarith) n
  have h4 : (1 : ℝ) ≤ 4 * S ^ 20 := by
    have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hpos.le
  have h1 : (P : ℝ) ^ n ≤ q := by linarith
  have w226118 : (Fintype.card w.D : ℝ) * Real.log (q : ℝ) ≤ S := (hq ()).1
  have w094685 : (1 : ℝ) ≤ q := (one_le_pow₀ hP1).trans h1
  have w823810 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg w094685
  have w713276 : Nonempty w.D := Module.Basis.index_nonempty w.ω
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast Fintype.card_pos_iff.mpr w713276
  have hlq : Real.log (q : ℝ) ≤ S := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log hpos h1
    _ ≤ S := hlq

theorem w397862 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : w127755 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 z : ℝ)
    (Y n k q : ℕ) [NeZero q] (s : Finset ℕ) (lam : ℕ → ℝ) (D N : ℕ → ℕ) (wt : ℕ → ℝ≥0),
    w.w913560 ω S G → w.w809109 ≤ w046264 → w.w183439 ω Y (S ^ c)⁻¹ → 2 ≤ w046264 → Real.log S ≤ w046264 → Real.log G ≤ w046264 →
    Real.log Y ≤ w046264 → (n : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → w.w323743 ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S → (s.card : ℝ) ≤ S →
    (∀ B ∈ s, 2 ≤ D B ∧ 2 * D B + 5 ≤ n ∧ (N B : ℝ) ≤ Real.sqrt S ∧ ((k : ℝ) * S) ^ c ≤ lam B / k ∧
      lam B ^ c ≤ Y ∧ lam B ^ 3 ≤ G ∧ (wt B : ℝ) ≤ S ∧ wt B * (10 * N B / S) ≤ 1 / 2 ∧
      N B * lam B * z * w046264 ^ c ≤ G) →
    ∑ B ∈ s, (wt B : ℝ) * N B ≤ S →
    ∑ B ∈ s, wt B * (N B * lam B * z * w046264 ^ c) ≤ G →
    w.v753664 ω S n
      (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (∑ B ∈ s, wt B * (N B * lam B * z * w046264 ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω β S G w046264 z Y n k q _ s lam D N wt hreg w916902 w223238 hL w147088 w406982 w396579 hn hk hq hz w904699 w055033 hs hB w401818
    w560031
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w578897 : 1 ≤ k := by
    have : (1 : ℝ) ≤ S ^ c := one_le_pow₀ hS1
    exact_mod_cast this.trans hk
  have w532320 : (0 : ℝ) < k := by exact_mod_cast w578897
  have w605702 : ∀ B ∈ s, 0 < lam B := fun B hBs =>
    (div_pos_iff_of_pos_right w532320).mp (lt_of_lt_of_le (pow_pos (mul_pos w532320 hS0) c) (hB B hBs).2.2.2.1)
  have hnl := w472356 hS1 hq
  have hsq : (10 : ℝ) ≤ Real.sqrt S := by
    nlinarith [Real.sqrt_nonneg S, Real.mul_self_sqrt hS0.le]
  have w239028 : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs => by
    have h := mul_le_mul hsq (hB B hBs).2.2.1 (Nat.cast_nonneg _) (Real.sqrt_nonneg S)
    rw [Real.mul_self_sqrt hS0.le] at h
    exact h
  have hinv : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hst : ∀ B ∈ s, w849085 n (w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B)) :=
    fun B hBs => w866979 w578897 (w605702 B hBs) (by have := (hB B hBs).1; omega)
      (by have := (hB B hBs).2.1; omega) (N B)
  have w353292 : ∀ B ∈ s, ∀ m μ,
      (w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B) m μ : ℝ) ≤ N B := fun B hBs m μ => by
    have h := w339197 w578897 (w605702 B hBs) (D B) (N B) m μ
    have : (0 : ℝ) ≤ N B := Nat.cast_nonneg _
    linarith
  have w627839 : ∀ B ∈ s, (wt B : ℝ) * N B ≤ S := fun B hBs =>
    (Finset.single_le_sum (f := fun B => (wt B : ℝ) * N B)
      (fun i _ => mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)) hBs).trans w401818
  have w567403 : ∀ B ∈ s, w263960 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B)) := by
    intro B hBs
    refine w171117 (w893568 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (w353292 B hBs m μ) (NNReal.coe_nonneg _)).trans (w627839 B hBs)
  have w220495 : ∀ B ∈ s, w.v753664 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (wt B * (N B * lam B * z * w046264 ^ c)) (wt B * (10 * N B / S) + 1 / S) := by
    intro B hBs
    obtain ⟨hD, w547519, hN, w794563, w108215, w726199, w945463, hwe, w729139⟩ := hB B hBs
    have h1 := hc w ω β S G w046264 z (lam B) Y n (D B) (N B) k q hreg w916902 w223238 hL w147088 w406982 w396579 hD w547519 hn hN hk
      w794563 w108215 w726199 hq hz w904699 w055033
    have ha : w263960 ω S n
        (fun (_ : Nat.Primes) (_ : Unit) => w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B)) :=
      w171117 (hst B hBs) (fun m μ => by linarith [w353292 B hBs m μ, w239028 B hBs]) hS1 hnl
    have hca : w263960 ω S n (wt B • fun (_ : Nat.Primes) (_ : Unit) =>
        w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B)) :=
      w567403 B hBs
    have he : 10 * (N B : ℝ) / S ≤ 1 := by
      rw [div_le_one hS0]
      exact w239028 B hBs
    exact w883580.Field.v690086.w178017.v753664.smul hreg ha w945463 hca hq w729139 he (by linarith) h1
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B)) =
      fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B) := by
    funext P α
    simp only [Finset.sum_apply]
  have w795386 : w263960 ω S n (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B)) := by
    rw [heq]
    refine w171117
      (w355851 s fun B hBs => w893568 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
    refine le_trans (Finset.sum_le_sum fun B hBs => ?_) w401818
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (w353292 B hBs m μ) (NNReal.coe_nonneg _)
  have w489823 : ∀ B ∈ s, (wt B : ℝ) * (N B * lam B * z * w046264 ^ c) ≤ G := fun B hBs => by
    have w333658 : 0 ≤ z := by linarith
    have w262360 : 0 ≤ w046264 ^ c := pow_nonneg (by linarith) c
    exact (Finset.single_le_sum (f := fun B => (wt B : ℝ) * (N B * lam B * z * w046264 ^ c))
      (fun i hi => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (w605702 i hi).le) w333658) w262360)) hBs).trans w560031
  have hsum := w883580.Field.v690086.w178017.v753664.v078602 hreg s hs (β := β)
    (a := fun B => fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • w883580.v872073 (w883580.w063852 k (lam B)) (1 / (2 * D B)) (N B))
    (B := fun B => (wt B : ℝ) * (N B * lam B * z * w046264 ^ c)) (e := fun B => wt B * (10 * N B / S) + 1 / S)
    w567403 w795386 hq w489823 w560031 (fun B hBs => by linarith [(hB B hBs).2.2.2.2.2.2.2.1]) w220495
  rw [← heq]
  exact hsum

end w883580.Field.v690086
