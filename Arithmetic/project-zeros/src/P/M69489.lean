module

public import P.M80458
public import P.M42036
public import P.M45505
public import P.M33164
public import P.M68071
public import P.M67268

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w990789 (E : w541013 L) {m q : ℕ} {a : w354910 L} (h : E.w323743 m a q) :
    w733139 E.w E.sc E.w229224 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩

theorem w634366 (E : w541013 L) {m : ℕ} {a : w354910 L} (ha : w354910.w662836 E.g m a) :
    w979548 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
  unfold w979548
  calc ∑ τ, w081091 m (a τ) (a τ) ≤ ∑ w354584 : L ≃ₐ[ℚ] L, (m * (E.g.K * E.g.η) : ℝ) :=
        Finset.sum_le_sum fun τ _ => w796912 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w367040 : (8 / 5 : ℝ) ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra hc
  push_neg at hc
  have h5 : (5 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have w376869 : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have w004267 : (5 : ℝ) ^ 5 < (2.7182818286 : ℝ) ^ 8 := lt_trans (w376869 ▸ h5) h1
  norm_num at w004267

theorem w461747 {d : ℕ} {m x Z : ℝ} (w512847 : 100 ≤ Z) (hd : (5 : ℝ) ^ d ≤ Z) (hx0 : 0 ≤ x)
    (hx : Real.exp x ≤ Z) (hm0 : 0 ≤ m) (hm : m ≤ Z) : (d : ℝ) * m * x + 1 ≤ Z ^ 2 := by
  have w019127 : 0 < Z := by linarith
  set t := Real.log Z with ht
  have w272961 : Real.exp t = Z := Real.exp_log w019127
  have hxt : x ≤ t := (Real.le_log_iff_exp_le w019127).mpr hx
  have hdt : (d : ℝ) * Real.log 5 ≤ t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hd
  have w404545 : 4 ≤ t := by
    rw [Real.le_log_iff_exp_le w019127]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h1
    linarith
  have h3 : t ^ 3 / 6 ≤ Z := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 3
    rw [w272961] at this
    simpa [Nat.factorial] using this
  have w342257 : t ^ 2 * 4 ≤ 6 * Z := by nlinarith
  have w356582 := w367040
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdx : (d : ℝ) * x * (8 / 5) ≤ t ^ 2 := by
    have h1 : (d : ℝ) * (8 / 5) ≤ t := by nlinarith
    nlinarith
  have w252118 : (d : ℝ) * x * 16 ≤ 15 * Z := by nlinarith
  have w981147 : 0 ≤ (d : ℝ) * x := mul_nonneg w579870 hx0
  nlinarith

theorem w776504 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q), E.w323743 m a q → w369767 X →
      w225675 (E.ℛ.w293067 a q X) ^ 2 ≤ E.Z ^ 2 := by
  refine ⟨2, fun E hE m q _ a X hF hX => ?_⟩
  have w630299 := w990789 E hF
  have w009678 : 2 ≤ E.w229224 := hE.1
  have h1 := w920300.v476373.w169249 E.ℛ (by omega) w009678 w630299 w630299 hF.2.2.2.2 hX
  rw [w903466.w206583] at h1
  have w860464 := (abs_le.mp h1).2
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 w009678
    have hpos : 0 < E.sc.T ^ E.w229224 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ E.w229224 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := w634366 E hF.2.2.2.1
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    have h := IsGalois.card_aut_eq_finrank ℚ L
    rw [← Module.finrank_eq_card_basis E.w.b, ← h]
    try simp [Nat.card_eq_fintype_card]
  rw [hcard] at hg
  have w460004 : (5 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.w982104
  have hd : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    le_trans (pow_le_pow_left₀ (by norm_num) w460004 _) E.pow_le
  have w491383 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.w890138.le
  have hfin := w461747 E.w472339 hd w491383 E.w419725 (Nat.cast_nonneg m) hF.2.2.1
  nlinarith

theorem w696611 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      (∀ i, w369767 (X i)) → w225675 (E.w158919 a q X) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, hc⟩ := w776504 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν hF hX
  have w019127 : 0 ≤ E.Z := by linarith [E.w472339]
  have hi : ∀ i, w225675 (E.ℛ.w293067 (a i) (q i) (X i)) ≤ E.Z := fun i =>
    (pow_le_pow_iff_left₀ (w603083 _) w019127 two_ne_zero).mp (hc E hE m (q i) (a i) (X i) (hF i) (hX i))
  calc w225675 (E.w158919 a q X) ≤ ∑ i, w225675 (E.ℛ.w293067 (a i) (q i) (X i)) :=
        w883580.Field.v690086.w959298.w954858 E.w _ _
    _ ≤ ∑ _i : ν, E.Z := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * E.Z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hν w019127
    _ = E.Z ^ (κ + 1) := (pow_succ _ _).symm

theorem w881223 (E : w541013 L) {Γ : Type} [Fintype Γ] (V : w131897 → Γ) (hV : w369767 V) :
    w225675 (w851296 E.w.W V) ^ 2 = Real.log (Fintype.card Γ) := by
  rw [w761826 hV.1, w369767.H hV]

end w920300.w541013

end
