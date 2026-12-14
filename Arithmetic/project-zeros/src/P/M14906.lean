module

public import P.M98452
public import P.M48199
public import P.M09968
public import P.M45505

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w862178
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}

theorem w577445 {p : ℕ} [Fact p.Prime] (hW : w356041) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    w883580.Cone.v376252 p n a b = w081091 n a b := by
  unfold w883580.Cone.v376252 w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w723703 hW hlo (ha m), w723703 hW hlo (hb m)]
  unfold w357961.w560388.w025060
  refine w203020 fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

open Classical in
theorem w056047 (w₀ : w883580.w178017) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) (hB : ∀ α, w849085 n (B α))
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w530770 (w₀.v896483 P n A E) (w₀.v896483 P n B E) = ∑ α, w883580.Cone.v376252 (P : ℕ) n (A α) (B α) := by
  have w266278 : ∀ C : σ → ℕ → ℝ → ℝ≥0, w₀.v896483 P n C E =
      (w₀.core P).v133105 (w883580.Cone.v896483 (w₀.sys P hP) n C fun o α => E α o) := fun C => by
    unfold w883580.w178017.v896483 w883580.Cone.v896483
    simp only [w883580.w178017.v439092, dif_pos hP]
    exact (w357961.w080701.w910652.w297091 _ _ _ _).symm
  rw [w266278 A, w266278 B, ((w₀.core P).w870966 _ _).1]
  exact w883580.Cone.w241033 (w₀.sys P hP) hA hB hE

theorem w174787 {ν : Type} [Fintype ν] [DecidableEq ν] (w688360 : w816080) (w251034 : w.w809109 ≤ w688360.T) (hIn : w.w231743 w688360.ω)
    {A A' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ i, w849085 w688360.n (A i)) (hA' : ∀ i, w849085 w688360.n (A' i))
    (hsA : ∀ i k μ, A i k μ ≠ 0 → 1 < μ ∧ μ < w688360.lo) (w901043 : ∀ i k μ, A' i k μ ≠ 0 → 1 < μ ∧ μ < w688360.lo)
    {V : ν → w131897 → 𝓞 L} {x x' : w.W.M.F} (hx : w.w937997 w688360 A V x) (hx' : w.w937997 w688360 A' V x')
    (w059889 : ∀ P ∈ w688360.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ w688360.n), w.w356504 P w688360.n w688360.τ E V) :
    0 ≤ ∑ i, w081091 w688360.n (A i) (A i) ∧ 0 ≤ ∑ i, w081091 w688360.n (A' i) (A' i) ∧
    |w225675 x - √(∑ i, w081091 w688360.n (A i) (A i))| ≤ w688360.e ∧
    |w225675 x' - √(∑ i, w081091 w688360.n (A' i) (A' i))| ≤ w688360.e ∧
    0 ≤ ∑ i, (w081091 w688360.n (A i) (A i) + w081091 w688360.n (A' i) (A' i) - 2 * w081091 w688360.n (A i) (A' i)) ∧
    |dist x x' - √(∑ i, (w081091 w688360.n (A i) (A i) + w081091 w688360.n (A' i) (A' i) -
      2 * w081091 w688360.n (A i) (A' i)))| ≤ 15 * w688360.e := by
  classical
  set w697783 := ∑ i, w081091 w688360.n (A i) (A i) with w631487
  set w375998 := ∑ i, w081091 w688360.n (A' i) (A' i) with hNB
  set w557457 := ∑ i, (w081091 w688360.n (A i) (A i) + w081091 w688360.n (A' i) (A' i) -
      2 * w081091 w688360.n (A i) (A' i)) with w868476
  have he := w688360.w126749
  have w281695 : ∀ P ∈ w688360.ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ w688360.n), w.w356504 P w688360.n w688360.τ E V →
      w225675 (w.v886128.v896483 P w688360.n A E) = √w697783 ∧ w225675 (w.v886128.v896483 P w688360.n A' E) = √w375998 ∧
      dist (w.v886128.v896483 P w688360.n A E) (w.v886128.v896483 P w688360.n A' E) = √w557457 ∧ 0 ≤ w697783 ∧ 0 ≤ w375998 ∧ 0 ≤ w557457 := by
    intro P hP E hE
    have h7 := w688360.ω.w899016 P hP
    have hlo : w688360.lo ≤ (P : ℝ) := (w688360.w694196 P hP).1
    have g : ∀ (C C' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, w849085 w688360.n (C i)) → (∀ i, w849085 w688360.n (C' i)) →
        (∀ i k μ, C i k μ ≠ 0 → 1 < μ ∧ μ < w688360.lo) → (∀ i k μ, C' i k μ ≠ 0 → 1 < μ ∧ μ < w688360.lo) →
        w530770 (w.v886128.v896483 P w688360.n C E) (w.v886128.v896483 P w688360.n C' E) = ∑ i, w081091 w688360.n (C i) (C' i) := by
      intro C C' hC hC' hsC w532345
      rw [w056047 w.v886128 h7 hC hC' (by convert hE.1)]
      exact Finset.sum_congr rfl fun i _ => w577445 w.w012600 hlo (hsC i) (w532345 i)
    have g1 := g A A hA hA hsA hsA
    have g2 := g A' A' hA' hA' w901043 w901043
    have w731638 := g A A' hA hA' hsA w901043
    rw [w206583, ← w631487] at g1
    rw [w206583, ← hNB] at g2
    have w341416 : 0 ≤ w697783 := g1 ▸ sq_nonneg _
    have w601221 : 0 ≤ w375998 := g2 ▸ sq_nonneg _
    have w469865 : dist (w.v886128.v896483 P w688360.n A E) (w.v886128.v896483 P w688360.n A' E) ^ 2 = w557457 := by
      have hip : w530770 (w.v886128.v896483 P w688360.n A E) (w.v886128.v896483 P w688360.n A' E) =
          (w225675 (w.v886128.v896483 P w688360.n A E) ^ 2 + w225675 (w.v886128.v896483 P w688360.n A' E) ^ 2 -
            dist (w.v886128.v896483 P w688360.n A E) (w.v886128.v896483 P w688360.n A' E) ^ 2) / 2 := rfl
      rw [w868476, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← w631487, ← hNB, ← w731638, ← g1, ← g2,
        hip]
      ring
    have w883109 : 0 ≤ w557457 := w469865 ▸ sq_nonneg _
    refine ⟨?_, ?_, ?_, w341416, w601221, w883109⟩
    · rw [← g1, Real.sqrt_sq (w603083 _)]
    · rw [← g2, Real.sqrt_sq (w603083 _)]
    · rw [← w469865, Real.sqrt_sq dist_nonneg]
  obtain ⟨-, hAx, w006910⟩ := hx
  obtain ⟨-, w049447, w574138⟩ := hx'
  have hM2 := v052466.w953472.v873474 w688360.ω w006910 w574138
  obtain ⟨P0, hP0, w307765, w085620⟩ := v052466.w953472.exists w688360.ω hM2 (by norm_num)
  obtain ⟨w465394, w076856⟩ := w059889 P0 hP0
  obtain ⟨n1, w570428, w074350, w341416, w601221, w883109⟩ := w281695 P0 hP0 w465394 w076856
  have d1 : dist (w.v040221 P0 x) (w.v886128.v896483 P0 w688360.n A w465394) ≤ w688360.e := w307765 w465394 w076856
  have d2 : dist (w.v040221 P0 x') (w.v886128.v896483 P0 w688360.n A' w465394) ≤ w688360.e := w085620 w465394 w076856
  have hSp : P0 ∈ w.w467740 := hIn hP0
  have r1 : w225675 (w.v040221 P0 x) = w225675 x := (w.w986725 hSp x).2
  have r2 : w225675 (w.v040221 P0 x') = w225675 x' := (w.w986725 hSp x').2
  refine ⟨w341416, w601221, ?_, ?_, w883109, ?_⟩
  · rw [← r1, ← n1]
    exact (abs_dist_sub_le _ _ 0).trans d1
  · rw [← r2, ← w570428]
    exact (abs_dist_sub_le _ _ 0).trans d2
  · rw [abs_le]
    constructor
    ·
      have w418967 := w.w412318 P0 x x'
      have t : dist (w.v886128.v896483 P0 w688360.n A w465394) (w.v886128.v896483 P0 w688360.n A' w465394) ≤
          dist (w.v040221 P0 x) (w.v886128.v896483 P0 w688360.n A w465394) + dist (w.v040221 P0 x) (w.v040221 P0 x') +
            dist (w.v040221 P0 x') (w.v886128.v896483 P0 w688360.n A' w465394) := by
        have := dist_triangle4 (w.v886128.v896483 P0 w688360.n A w465394) (w.v040221 P0 x) (w.v040221 P0 x') (w.v886128.v896483 P0 w688360.n A' w465394)
        rw [dist_comm (w.v886128.v896483 P0 w688360.n A w465394) (w.v040221 P0 x)] at this
        exact this
      rw [w074350] at t
      linarith
    ·
      have hM : w688360.ω.w953472 (1 / 10 + 1 / 10) fun P => dist (w.v040221 P x) (w.v040221 P x') ≤ √w557457 + 2 * w688360.e := by
        refine v052466.w953472.mono w688360.ω hM2 le_rfl fun P hP hPQ => ?_
        obtain ⟨E, hE⟩ := w059889 P hP
        obtain ⟨-, -, w894543, -⟩ := w281695 P hP E hE
        have e1 : dist (w.v040221 P x) (w.v886128.v896483 P w688360.n A E) ≤ w688360.e := hPQ.1 E hE
        have e2 : dist (w.v040221 P x') (w.v886128.v896483 P w688360.n A' E) ≤ w688360.e := hPQ.2 E hE
        have w376330 : dist (w.v886128.v896483 P w688360.n A' E) (w.v040221 P x') ≤ w688360.e := (dist_comm _ _).trans_le e2
        calc dist (w.v040221 P x) (w.v040221 P x')
            ≤ dist (w.v040221 P x) (w.v886128.v896483 P w688360.n A E) +
                dist (w.v886128.v896483 P w688360.n A E) (w.v886128.v896483 P w688360.n A' E) +
                dist (w.v886128.v896483 P w688360.n A' E) (w.v040221 P x') := dist_triangle4 _ _ _ _
          _ ≤ w688360.e + √w557457 + w688360.e := add_le_add (add_le_add e1 w894543.le) w376330
          _ = √w557457 + 2 * w688360.e := by ring
      have := w.w754733 w688360 hAx w049447 hIn w251034 (by norm_num) hM
      linarith

theorem w281321 (f : (L ≃ₐ[ℚ] L) → ℝ) : ∑ i : Unit × (L ≃ₐ[ℚ] L), f i.2 = ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  simp

theorem w419637 (w : w883580.Field.v690086.w178017 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.v462080, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem w518490 {m : ℕ} {a : w354910 L} (w009678 : 2 ≤ c) (ha : w733139 w sc c B m a) :
    (∀ τ, w849085 m (a τ)) ∧ (∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      w979548 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨-, hmn, g, ⟨⟨-, hW⟩, -⟩, -, w408410⟩ := ha
  have hTY : sc.T ≤ sc.Y := w883580.w481519.w463485 hW (by omega)
  obtain ⟨hK1, hK, w874779, hlo, -⟩ := hW
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w813904 : (1 : ℝ) < g.β * sc.T := by nlinarith
  have hlt : g.β * sc.T < sc.lo := by
    have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
    exact h2.trans_le ((pow_le_pow_right₀ w813904.le w009678).trans hlo)
  refine ⟨fun τ => (w408410 τ).1, fun τ => w883580.w481519.w203555 (w408410 τ).2.1 w195375 hK hlt, ?_⟩
  have w491383 : (g.K : ℝ) * g.η ≤ Real.log sc.T := by
    rw [← Real.log_exp ((g.K : ℝ) * g.η)]
    exact Real.log_le_log (Real.exp_pos _) hK
  have w146394 : 0 ≤ Real.log sc.Y := Real.log_nonneg (by linarith)
  have w459353 : (m : ℝ) * ((g.K : ℝ) * g.η) ≤ sc.T := by
    calc (m : ℝ) * ((g.K : ℝ) * g.η) ≤ (m : ℝ) * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (w491383.trans (Real.log_le_log (by linarith) hTY)) (Nat.cast_nonneg _)
      _ ≤ (sc.n : ℝ) * Real.log sc.Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) w146394
      _ ≤ sc.T := sc.w746105
  unfold w979548
  calc ∑ τ, w081091 m (a τ) (a τ) ≤ ∑ w354584 : L ≃ₐ[ℚ] L, sc.T := Finset.sum_le_sum fun τ _ =>
        (w883580.w796912 (w408410 τ).2.1 (w408410 τ).2.2 (w408410 τ).1.1).trans w459353
    _ = Fintype.card w.D * sc.T := by rw [Finset.sum_const, Finset.card_univ, w419637 w, nsmul_eq_mul]

theorem v044035 (R : v476373 w sc c B) {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c)
    (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a') (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    0 ≤ w979548 m a a ∧ w979548 m a a ≤ Fintype.card w.D * sc.T ∧ 0 ≤ w979548 m a' a' ∧
      w979548 m a' a' ≤ Fintype.card w.D * sc.T ∧
      |w225675 (R.w293067 a q X) - √(w979548 m a a)| ≤ sc.e ∧ |w225675 (R.w293067 a' q X) - √(w979548 m a' a')| ≤ sc.e ∧
      0 ≤ w060503 m a a' ∧ |dist (R.w293067 a q X) (R.w293067 a' q X) - √(w060503 m a a')| ≤ 15 * sc.e := by
  obtain ⟨w251034, hIn, hn⟩ := w774467.v075138 ha
  obtain ⟨hst, w217862, hg⟩ := w518490 w009678 ha
  obtain ⟨hst', w592597, hg'⟩ := w518490 w009678 ha'
  have hx := w774467.w777609 R ha hq hX
  have hx' := w774467.w777609 R ha' hq hX
  have w059889 : ∀ P ∈ (w816080.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n),
      w.w356504 P (w816080.depth sc m).n (w816080.depth sc m).τ E (fun _ => w.w623945 1 X) := by
    intro P hP
    have h := w774467.w763269 hc ha hq hX P hP
    rw [← hn] at h
    obtain ⟨E, w400209, w238992⟩ := h
    exact ⟨E, w400209, fun α τ' => (w238992 α τ').trans (show sc.τ / 4 ≤ sc.τ by linarith [sc.w282656])⟩
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), w849085 (w816080.depth sc m).n (a i.2) := fun i => by rw [hn]; exact hst i.2
  have hA' : ∀ i : Unit × (L ≃ₐ[ℚ] L), w849085 (w816080.depth sc m).n (a' i.2) := fun i => by rw [hn]; exact hst' i.2
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := w174787 (w816080.depth sc m) w251034 hIn hA hA' (fun i => w217862 i.2)
    (fun i => w592597 i.2) hx hx' w059889
  have eA : ∑ i : Unit × (L ≃ₐ[ℚ] L), w081091 (w816080.depth sc m).n (a i.2) (a i.2) = w979548 m a a := by
    rw [hn, w281321 (fun τ => w081091 m (a τ) (a τ))]; rfl
  have w062442 : ∑ i : Unit × (L ≃ₐ[ℚ] L), w081091 (w816080.depth sc m).n (a' i.2) (a' i.2) = w979548 m a' a' := by
    rw [hn, w281321 (fun τ => w081091 m (a' τ) (a' τ))]; rfl
  have w121947 : ∑ i : Unit × (L ≃ₐ[ℚ] L), (w081091 (w816080.depth sc m).n (a i.2) (a i.2) +
      w081091 (w816080.depth sc m).n (a' i.2) (a' i.2) - 2 * w081091 (w816080.depth sc m).n (a i.2) (a' i.2)) =
      w060503 m a a' := by
    rw [hn, w281321 (fun τ => w081091 m (a τ) (a τ) + w081091 m (a' τ) (a' τ) -
      2 * w081091 m (a τ) (a' τ))]
    unfold w060503 w979548
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eA] at h1 h3
  rw [w062442] at h2 h4
  rw [w121947] at h5 w911673
  exact ⟨h1, hg, h2, hg', h3, h4, h5, w911673⟩

theorem w410291 {u N e T : ℝ} (hu : 0 ≤ u) (h : |u - √N| ≤ e) (hN : 0 ≤ N) (w690640 : N ≤ T ^ 2 / 4) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |u ^ 2 - N| ≤ e * (T + 1) := by
  have hs : √N ≤ T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hs0 := Real.sqrt_nonneg N
  have hsq := Real.sq_sqrt hN
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hfac : u ^ 2 - N = (u - √N) * (u + √N) := by linear_combination hsq
  rw [hfac]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg hu hs0)]

theorem w452829 {m : ℕ} {a : w354910 L} (ha : w733139 w sc c B m a) : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨-, -, g, ⟨-, -, -, w916902⟩, -, -⟩ := ha
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hT := sc.w487912
  rcases le_or_gt w.w809109 25 with h | h
  · linarith
  · have h2 : w.w809109 ^ 2 ≤ w.w809109 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith

theorem w982799 (R : v476373 w sc c B) {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c)
    (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a') (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    |w225675 (R.w293067 a q X) ^ 2 - w979548 m a a| ≤ sc.e * (sc.T + 1) ∧
      |w225675 (R.w293067 a' q X) ^ 2 - w979548 m a' a'| ≤ sc.e * (sc.T + 1) ∧
      |dist (R.w293067 a q X) (R.w293067 a' q X) ^ 2 - w060503 m a a'| ≤ 15 * sc.e * (2 * sc.T + 3) ∧
      dist (R.w293067 a q X) (R.w293067 a' q X) ≤ √(w060503 m a a') + 15 * sc.e ∧ w979548 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨w586492, w674759, w606692, w318328, n1, w570428, d0, d1⟩ := v044035 R hc w009678 ha ha' hq hX
  have h4 := w452829 ha
  have hT := sc.w487912
  have he := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w424259
  have w631487 : w979548 m a a ≤ sc.T ^ 2 / 4 := by nlinarith
  have hNB : w979548 m a' a' ≤ sc.T ^ 2 / 4 := by nlinarith
  have s1 := w410291 (w603083 _) n1 w586492 w631487 he.le (by linarith) hT
  have s2 := w410291 (w603083 _) w570428 w606692 hNB he.le (by linarith) hT
  have hsA : √(w979548 m a a) ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have hsB : √(w979548 m a' a') ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have w631905 : dist (R.w293067 a q X) (R.w293067 a' q X) ≤ w225675 (R.w293067 a q X) + w225675 (R.w293067 a' q X) := by
    have := dist_triangle (R.w293067 a q X) 0 (R.w293067 a' q X)
    rw [dist_comm 0 (R.w293067 a' q X)] at this
    exact this
  rw [abs_le] at n1 w570428 d1
  have w599326 : √(w060503 m a a') ≤ sc.T + 1 := by linarith
  have w868476 : w060503 m a a' ≤ (2 * sc.T + 2) ^ 2 / 4 := by
    calc w060503 m a a' = √(w060503 m a a') ^ 2 := (Real.sq_sqrt d0).symm
      _ ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) w599326 2
      _ = (2 * sc.T + 2) ^ 2 / 4 := by ring
  have w624511 := w410291 dist_nonneg (abs_le.2 d1) d0 w868476 (by linarith) (by linarith) (by linarith)
  refine ⟨s1, s2, ?_, by linarith, w674759⟩
  calc |dist (R.w293067 a q X) (R.w293067 a' q X) ^ 2 - w060503 m a a'| ≤ 15 * sc.e * (2 * sc.T + 2 + 1) := w624511
    _ = 15 * sc.e * (2 * sc.T + 3) := by ring

theorem w169249 (R : v476373 w sc c B) {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c)
    (w009678 : 2 ≤ c) (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a') (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q}
    (hX : w369767 X) : |w530770 (R.w293067 a q X) (R.w293067 a' q X) - w979548 m a a'| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨s1, s2, w624511, -, -⟩ := w982799 R hc w009678 ha ha' hq hX
  have hT := sc.w487912
  have he := sc.w126749
  have hip : w530770 (R.w293067 a q X) (R.w293067 a' q X) = (w225675 (R.w293067 a q X) ^ 2 + w225675 (R.w293067 a' q X) ^ 2 -
      dist (R.w293067 a q X) (R.w293067 a' q X) ^ 2) / 2 := rfl
  have hG : w979548 m a a' = (w979548 m a a + w979548 m a' a' - w060503 m a a') / 2 := by unfold w060503; ring
  rw [hip, hG]
  rw [abs_le] at s1 s2 w624511 ⊢
  have w423175 : 16 * sc.T + 24 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left w423175 he.le
  constructor <;> nlinarith

theorem w353427 (R : v476373 w sc c B) {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c)
    (ha : w733139 w sc c B m a) (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    w225675 (R.w293067 a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  obtain ⟨s1, -, -, -, w674759⟩ := w982799 R hc w009678 ha ha hq hX
  have hT := sc.w487912
  have he := sc.w126749
  have w251178 : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.w174030 (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith)] at this
  have he1 : sc.e ≤ 1 / 100 := sc.w424259
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  rw [abs_le] at s1
  nlinarith

theorem w999721 (R : v476373 w sc c B) {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c)
    (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a') (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q}
    (hX : w369767 X) : dist (R.w293067 a q X) (R.w293067 a' q X) ^ 2 ≤ w060503 m a a' + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, w624511, -, -⟩ := w982799 R hc w009678 ha ha' hq hX
  have hT := sc.w487912
  have he := sc.w126749
  have w423175 : 30 * sc.T + 45 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left w423175 he.le
  rw [abs_le] at w624511
  nlinarith

theorem w795979 (R : v476373 w sc c B) {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c)
    (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a') (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q}
    (hX : w369767 X) : dist (R.w293067 a q X) (R.w293067 a' q X) ≤ √(w060503 m a a') + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, -, w886459, -⟩ := w982799 R hc w009678 ha ha' hq hX
  have hT := sc.w487912
  have he := sc.w126749
  have w423175 : 15 ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left w423175 he.le]

end w920300.v476373.w862178
