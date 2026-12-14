module
public import P.M98476
public import P.M64671
public import P.M41656
public import P.M32419
public import P.M71572
public import P.M08964

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w429198
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

namespace w289603

theorem w419725 {c c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) : (62 + (c' + 7)) * 90 ≤ c := by
  have h1 : 62 + (c' + 7) ≤ c' + 100 := by
    rw [Nat.add_comm 62 (c' + 7), Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) c'
  have h2 : (62 + (c' + 7)) * 90 ≤ (c' + 100) * 2000 := Nat.mul_le_mul h1 (by norm_num)
  exact h2.trans (by rw [Nat.mul_comm]; exact hc)

theorem w120621 {T β R₀ w219224 : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (w195375 : 1 ≤ β) (w050386 : w219224 + 2 ≤ T ^ 62)
    (w532320 : 0 ≤ w219224) (w221876 : 0 ≤ R₀) (w546219 : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((w219224 + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have w354342 : (62 + (c' + 7)) * 90 ≤ c := w419725 hc
  have w911673 : 6 ≤ c' + 6 := Nat.le_add_left 6 c'
  have w458281 : c' ≤ c' + 6 := Nat.le_add_right c' 6
  have w404670 : (0 : ℝ) < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w320978 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w018205 : T ≤ β * T := le_mul_of_one_le_left w404670.le w195375
  have w713293 : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have w991805 : β ≤ β ^ 6 := le_self_pow₀ w195375 (by norm_num)
  have w500481 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ w195375 (by norm_num)
  have w240912 : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← w713293]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right w500481 w240912.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← w713293, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w991805 w240912.le) (by norm_num)
    exact w546219.trans this
  have w413076 : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ w320978
  have w118215 : β * T ≤ (β * T) ^ 6 := le_self_pow₀ w320978 (by norm_num)
  have w270758 : (β * T) ^ 6 ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ w320978 w911673
  have hpc : (β * T) ^ c' ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ w320978 w458281
  have w122007 : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have w376869 : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [w122007]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have w571953 : w219224 + 2 ≤ (β * T) ^ 62 := w050386.trans (pow_le_pow_left₀ w404670.le w018205 62)
  have w728137 : (w219224 + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul w571953 hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) w728137 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ w320978 w354342

theorem w266981 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (w251178 : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w952356 : 1 / T ≤ 1 := by rw [div_le_one w404670]; exact w857782
  have w462221 : e / T ≤ 1 := (div_le_self he0.le w857782).trans (w251178.trans w952356)
  have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) w462221 (by norm_num)
  have h2 : e / T ≤ e := div_le_self he0.le w857782
  have h3 : (T ^ c)⁻¹ ≤ (T ^ 900)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hc)
  linarith

theorem w554266 {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w636169 : 16 * T ≤ T ^ 900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) w404670.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ w857782 (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem w118742 {T w219224 : ℝ} (hT : 100 ≤ T) (w077616 : w219224 ≤ T ^ 61) : w219224 + 2 ≤ T ^ 62 := by
  have w404670 : (0 : ℝ) < T := by linarith
  have h1 : 100 * T ^ 61 ≤ T ^ 62 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (1 : ℝ) ≤ T ^ 61 := one_le_pow₀ (by linarith)
  linarith

theorem w745615 {T w219224 : ℝ} (hT : 100 ≤ T) (w050386 : w219224 + 2 ≤ T ^ 62) : (w219224 + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hp0 : 0 < T ^ 190 := by positivity
  have w376287 : 100 ≤ T ^ 128 := hT.trans (le_self_pow₀ w857782 (by norm_num))
  have hsplit : T ^ 190 = T ^ 62 * T ^ 128 := by rw [← pow_add]
  have w619322 : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [hsplit]
    calc 2 * T ^ 62 ≤ T ^ 128 * T ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 62 * T ^ 128 := mul_comm _ _
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem w960606 {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have w404670 : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos w404670; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) w404670.le
    _ = T ^ 2 := (_root_.sq T).symm

end w289603

open Classical in
theorem w606071 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (w080981 : w.w451918 c sc g)
    (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : w904492.v999155 w.W.M k)
    (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = w696289.R₀) (hfin : ∀ v, w.w152852 (D.z v))
    (hD : ∀ v, w.v319926 (D.z v) ≤ (g.β * sc.T) ^ c')
    (w833458 : ∀ v, sc.ω.w953472 (sc.T ^ 190)⁻¹ fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n), w.w356504 P sc.n (sc.τ / 4) E w696289.V →
        dist (w.v040221 P (D.z v)) (w.v886128.v896483 P sc.n w696289.b
          (w026286 E (none, w696289.τ) (some (.inr w696289.j), w696289.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    w450954 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + w696289.R₀) ((g.β * sc.T) ^ c') w696289.j w696289.τ w696289.b k w696289.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, w491383, w874779, w691213, w613119, -, -, -⟩ := w080981.1
  have hω : w.w231743 sc.ω := w080981.2.2.1.w131364
  have w881279 : w.w809109 ^ 10 ≤ sc.T := w080981.2.2.2
  have w009678 : 2 ≤ c := by omega
  have w991786 : 62 ≤ c := by omega
  have w750881 : 200 ≤ c := by omega
  have w934163 : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have w814361 : 0 < g.β := g.w751549
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w847779 : 0 < w696289.w056814 := lt_of_lt_of_le w814361 w696289.w163821
  have w056032 : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have w077616 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ w857782
    rw [hk]; linarith only [h1, h2, h3]
  have w809222 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ w857782 (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, w056032, hT]
    exact_mod_cast this
  have w532320 : 0 < k := by omega
  have w050386 : (k : ℝ) + 2 ≤ sc.T ^ 62 := w289603.w118742 hT w077616
  have w016436 : sc.T ^ 62 ≤ (g.β * sc.T) ^ c :=
    (pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375) 62).trans (pow_le_pow_right₀ w320978 w991786)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) w404670.le
    have h := mul_le_mul_of_nonneg_left this w814361.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, w546219, w053627, -, -⟩ := w883580.w765895.w840249 (c := c) (k := k) (hi := 2 * g.β * sc.T)
    w750881 hT w874779 w847779.le w696289.w288613 sc.w126749 he hhi w056032
  have w575593 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt w195375 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w491383 w814361.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := w691213
  have w890153 := w883580.w613205 w696289.w321324 w696289.w877958 w696289.le_one (w838590 := sc.lo) w847779.le w195375 w575593
  have w815473 := w883580.w613205 w696289.w321324 w696289.w877958 w696289.le_one (w838590 := g.β * sc.T + 1) (w056814 := 1) zero_le_one w195375
    (by have := mul_le_mul_of_nonneg_left w491383 w814361.le; linarith)
  have w638667 : ∀ α m μ, w696289.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ w713276
    refine (w815473.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * w696289.a α m μ ≠ 0
    simpa using w713276
  have w963920 : ∀ m μ, (w696289.a (none, w696289.τ) m μ : ℝ) - w696289.a (some (.inr w696289.j), w696289.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ w696289.w056814 * ((w696289.a (none, w696289.τ) m μ : ℝ) - w696289.a (some (.inr w696289.j), w696289.τ) m μ) ∧
        w696289.w056814 * ((w696289.a (none, w696289.τ) m μ : ℝ) - w696289.a (some (.inr w696289.j), w696289.τ) m μ) ≤ μ := by
    intro m μ w713276
    obtain ⟨h1, h2⟩ := w696289.w938749 m μ w713276
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : w696289.a (none, w696289.τ) m μ = 0
      · have hb : w696289.a (some (.inr w696289.j), w696289.τ) m μ ≠ 0 := by
          intro hb; apply w713276; rw [ha, hb]; simp
        exact w638667 _ m μ hb
      · exact w638667 _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := w883580.w712132 (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), w696289.τ))
    (j := (some (Sum.inr w696289.j), w696289.τ)) (w139207 := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) w847779 hhi
    w532320 w053627 w696289.int w963920
  have w990578 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
    have hg' : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [Fintype.card_eq_nat_card]; exact IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod, Nat.cast_mul, hg', ← hd, mul_comm]
    exact w696289.card
  have w342570 : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
    have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) w195375
    linarith
  have w968356 : sc.ω.w953472 (sc.T ^ 190)⁻¹ fun P => Function.Injective fun v => (cN v : ZMod P) := by
    refine v052466.w953472.mono _ (v052466.w064037 _ fun P hP => ?_) (by positivity) fun _ _ h => h
    intro v v' w920957
    have w191897 : sc.lo ≤ (P : ℝ) := (sc.w694196 P hP).1
    have w967363 : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      have h1 : sc.T ^ 62 < (g.β * sc.T) ^ c + 1 := by linarith
      have : (k : ℝ) + 2 < sc.lo + 1 := by linarith
      have w619322 : (k : ℝ) + 2 < sc.T ^ 62 + 1 := by linarith
      have hlo : sc.T ^ 62 ≤ sc.lo := w016436.trans w691213
      have w133947 : (k : ℝ) + 2 ≤ sc.lo := w050386.trans hlo
      have w396551 : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
      have w471488 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
        have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
        have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ w857782
        linarith
      linarith
    have w214085 : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast w967363
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 w920957
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨w747348, w583709⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have w463900 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have w860464 : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    have w471488 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
      have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ w857782
      linarith
    exact w289603.w960606 hT (by linarith)
  have w916902 : w.w809109 ≤ sc.T := by
    by_cases h : 1 ≤ w.w809109
    · exact (le_self_pow₀ h (by norm_num)).trans w881279
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.w694196 P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.w746105
  have hV : ∀ α, Loc (w696289.V α) := by
    intro α
    cases α with
    | none => exact w.w409168 1 (X := w696289.X) (w696289.w405995.1.comp Prod.fst)
    | some γ => exact w.w409168 1 (w696289.w154405 γ).1
  have heq : ∀ τ', τ' ≠ w696289.τ → w696289.b (none, τ') = w696289.b (some (.inr w696289.j), τ') := by
    intro τ' h
    show (fun m μ => w696289.w056814.toNNReal * w696289.a (none, τ') m μ) =
      fun m μ => w696289.w056814.toNNReal * w696289.a (some (.inr w696289.j), τ') m μ
    rw [w696289.eq τ' h]
  have w666257 : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + w696289.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ w857782)).trans (one_le_pow₀ w857782)) w814361.le
  have w065041 : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + w696289.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) w696289.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.w282656; linarith
  have w727537 := w289603.w266981 hT sc.w126749 sc.w174030 he sc.w840497 w934163
  exact ⟨{
    hT := hT
    hn := hn
    hcard := w696289.card
    hb := w890153.1
    w342570 := w342570
    w536209 := fun i m μ => (w890153.2.1 i m μ).trans w696289.w288613
    he₁ := he₁
    w065041 := w065041
    hsupp := w890153.2.2
    w884369 := fun P hP => (sc.w694196 P hP).1
    hint := hsg.1
    hk := w809222
    w328243 := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    w916902 := w916902
    w058702 := w178017.w056529 w009678 w080981 hω w696289
    hτ := hτ
    w727537 := w727537
    w052836 := w289603.w554266 hT w990578
    hc := hinj
    hneg := hrange
    w463900 := w463900
    w968356 := w968356
    hg := hg
    hR := w666257
    hfin := hfin
    hD := hD
    w833458 := w833458
    hε := w289603.w745615 hT w050386
    hΛ := (w289603.w120621 hT w195375 w050386 (Nat.cast_nonneg k) (Nat.cast_nonneg w696289.R₀) w546219 hc).trans w613119 }, w990578⟩

end w883580.Field.v690086.w429198
