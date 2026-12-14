module

public import P.M22798
public import P.M52545
public import P.M63448
public import P.M53961
public import P.M63940
public import P.M59044
public import P.M01095

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w238584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w653934 (w : w178017 L) {sc : w816080} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m Q : ℕ} {a : w354910 L}
    (ha : w733139 w sc c B m a) (hQ : w668408 w sc m Q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / sc.T := by
  obtain ⟨-, -, g, ⟨⟨⟨-, w665466⟩, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, w874779, w691213, -⟩ := hW
  have hT := sc.w487912
  have hτ := sc.w282656
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := w236722.trans w874779
  have w869705 : 0 < g.β := by linarith
  have w320978 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ w320978 (by omega)).trans w691213
  have w002486 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left w665466 w869705.le
    rwa [mul_inv_cancel₀ w869705.ne'] at this
  obtain ⟨-, w768970⟩ := sc.w694196 P hP
  have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have w022361 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0.le w768970 m
  have w597482 : 0 < sc.Y ^ m := (pow_pos hP0 m).trans_le w022361
  have w715305 : sc.Y ^ m * sc.lo ≤ Q := hQ.1
  have w971163 : 0 < sc.lo := by linarith
  have w307765 : (0 : ℝ) < Q := lt_of_lt_of_le (mul_pos w597482 w971163) w715305
  rw [div_le_div_iff₀ w307765 (by linarith), Nat.cast_pow]
  calc ((P : ℕ) : ℝ) ^ m * sc.T ≤ sc.Y ^ m * sc.T := mul_le_mul_of_nonneg_right w022361 (by linarith)
    _ ≤ sc.Y ^ m * (sc.T * (g.β * sc.τ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) w002486) w597482.le
    _ = sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    _ ≤ sc.τ * (sc.Y ^ m * sc.lo) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo w597482.le) hτ.le
    _ ≤ sc.τ * Q := mul_le_mul_of_nonneg_left w715305 hτ.le

theorem w824901 (w : w178017 L) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    (w350689 : ∀ j μ, a j μ ≤ 1) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    w225675 (w.v886128.v439092 P n a E) ≤ Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    rw [← Real.sqrt_sq (w603083 (w.v886128.v439092 P n a E)), ← w206583, w.w747061 P h7 ha ha hE]
    refine Real.sqrt_le_sqrt ?_
    have h := w843875 (p := (P : ℕ)) (n := n) (B := 1) zero_le_one (a := a)
      (fun j μ => by exact_mod_cast w350689 j μ)
    simpa using h
  · have h0 : w.v886128.v439092 P n a E = 0 := by
      unfold w883580.w178017.v439092
      rw [dif_neg h7]
    rw [h0]
    show dist (0 : (w.A.res P).M.F) 0 ≤ _
    rw [dist_self]
    exact Real.sqrt_nonneg _

theorem w342624 (w : w178017 L) (P : Nat.Primes) {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (a : ν → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i)) (w350689 : ∀ i j μ, a i j μ ≤ 1)
    (E : ν → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o i => E i o) :
    w225675 (w381257 Finset.univ fun i => w.v886128.v439092 P n (a i) (E i)) ≤
      Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  refine (w993584.w961043.w870740 _ _).trans ?_
  calc ∑ i ∈ Finset.univ, w225675 (w.v886128.v439092 P n (a i) (E i))
      ≤ ∑ _i ∈ (Finset.univ : Finset ν), Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => w824901 w P (ha i) (w350689 i) (w684230 hE i)
    _ = Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by simp

theorem w917322 (w : w178017 L) (sc : w816080) {Γ : Type} [Fintype Γ] {Z Z' : w131897 → Γ} (w512847 : Loc Z)
    (hZ' : Loc Z') {δ : ℝ} (hδ : v780494 (fun o => Z o ≠ Z' o) ≤ δ) (w730058 : δ ≤ sc.T * sc.τ)
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ 2) :
    dist (w851296 w.W Z) (w851296 w.W Z') ≤ 4 * sc.e / Real.sqrt sc.T := by
  have hT := sc.w487912
  have he := sc.w126749
  have he1 : sc.e ≤ 1 / sc.T := sc.w174030
  have hτ := sc.w840497
  have w404670 : 0 < sc.T := by linarith
  have w941848 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 w404670
  have hsq : Real.sqrt sc.T ^ 2 = sc.T := Real.sq_sqrt w404670.le
  have w522544 : 0 ≤ δ := (v724198.w814336 _).trans hδ
  have w689903 : sc.e ≤ 1 := he1.trans (by rw [div_le_one w404670]; linarith)
  have hee : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have h2 : sc.e ^ 2 ≤ 1 := pow_le_one₀ he.le w689903
    nlinarith [mul_nonneg (sq_nonneg sc.e) (sub_nonneg.2 h2)]
  have hδ1 : δ ≤ sc.e ^ 4 / sc.T ^ 3 := by
    calc δ ≤ sc.T * sc.τ := w730058
      _ ≤ sc.T * (sc.e / sc.T) ^ 4 := mul_le_mul_of_nonneg_left hτ w404670.le
      _ = sc.e ^ 4 / sc.T ^ 3 := by field_simp
  have hu2 : (sc.e / Real.sqrt sc.T) ^ 2 = sc.e ^ 2 / sc.T := by rw [div_pow, hsq]
  have w265392 : (sc.e / Real.sqrt sc.T) ^ 4 = sc.e ^ 4 / sc.T ^ 2 := by
    rw [show (sc.e / Real.sqrt sc.T) ^ 4 = ((sc.e / Real.sqrt sc.T) ^ 2) ^ 2 by ring, hu2, div_pow]
    ring
  have w942014 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx : δ ≤ (sc.e / Real.sqrt sc.T) ^ 4 := by
    rw [w265392]
    exact hδ1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) w942014)
  have w254762 : δ * sc.T ^ 2 ≤ (sc.e / Real.sqrt sc.T) ^ 2 := by
    rw [hu2]
    calc δ * sc.T ^ 2 ≤ sc.e ^ 4 / sc.T ^ 3 * sc.T ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = sc.e ^ 4 / sc.T := by field_simp
      _ ≤ sc.e ^ 2 / sc.T := div_le_div_of_nonneg_right hee w404670.le
  have h12 : δ ≤ 1 / 2 := by
    have : sc.e ^ 4 / sc.T ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le w689903
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3]
    linarith
  have hf := w545772 w.W w512847 hZ' hδ h12 hΓ
  have w741467 := w273069.w482231 w522544 (by positivity) h12 hx w254762
  calc dist (w851296 w.W Z) (w851296 w.W Z') ≤ 2 * w176568 δ (sc.T ^ 2) := hf
    _ ≤ 2 * (2 * (sc.e / Real.sqrt sc.T)) := by linarith
    _ = 4 * sc.e / Real.sqrt sc.T := by ring

theorem w706174 (w : w178017 L) {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε δ : ℝ} {q₁ q₂ : ℕ}
    {E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} {V : ν → w131897 → w778835 w.D q₁} {V' : ν → w131897 → w778835 w.D q₂}
    (h : w.w356504 P n ε E fun k => w.w623945 1 (V' k))
    (hδ : v780494 (fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ≤ δ) :
    w.w356504 P n (ε + δ) E fun k => w.w623945 1 (V k) := by
  refine ⟨h.1, fun α τ' => ?_⟩
  refine (v724198.w268309 (B := fun o => E (α, τ') o ≠ w.w293067 P n (τ' • w.w623945 1 (V' α) o))
    (C := fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ?_).trans (add_le_add (h.2 α τ') hδ)
  intro o hB hC
  push_neg at hB hC
  have w573381 : w.w623945 1 (V α) o = w.w623945 1 (V' α) o := by
    show w883580.Field.w136914 (w.v072991 1) (V α o) = w883580.Field.w136914 (w.v072991 1) (V' α o)
    simp only [w883580.Field.w136914, hC α]
  show ¬(E (α, τ') o ≠ w.w293067 P n (τ' • w.w623945 1 (V α) o))
  rw [w573381, hB]
  exact fun h' => h' rfl

theorem w005148 {T k d c : ℝ} (hT : 100 ≤ T) (w578897 : 1 ≤ k) (w963490 : k ^ 4 ≤ T) (w110546 : 1 ≤ d) (hdc : d ≤ c)
    (w916902 : c ^ 10 ≤ T) : 8 * k * d ≤ T := by
  have w404670 : 0 < T := by linarith
  have hc1 : 1 ≤ c := w110546.trans hdc
  have w148024 : c ^ 4 ≤ T := (pow_le_pow_right₀ hc1 (by norm_num)).trans w916902
  have w780940 : d ^ 4 ≤ T := (pow_le_pow_left₀ (by linarith) hdc 4).trans w148024
  have w944431 : (4096 : ℝ) ≤ T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
  have h4 : (8 * k * d) ^ 4 ≤ T ^ 4 := by
    calc (8 * k * d) ^ 4 = 4096 * (k ^ 4 * d ^ 4) := by ring
      _ ≤ 4096 * (T * T) := by gcongr
      _ = 4096 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) w404670.le (by norm_num)).1 h4

theorem w277246 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (a b y y' : X)
    (h : a ⊞₂ y' = b ⊞₂ y') : dist (a ⊞₂ y) (b ⊞₂ y) ≤ 2 * dist y y' := by
  have h1 : dist (a ⊞₂ y) (a ⊞₂ y') ≤ dist y y' := by simpa using w933315 a y a y'
  have h2 : dist (b ⊞₂ y') (b ⊞₂ y) ≤ dist y y' := by
    have := w933315 b y' b y
    rw [dist_self, zero_add, dist_comm y' y] at this
    exact this
  calc dist (a ⊞₂ y) (b ⊞₂ y) ≤ dist (a ⊞₂ y) (a ⊞₂ y') + dist (a ⊞₂ y') (b ⊞₂ y) := dist_triangle _ _ _
    _ = dist (a ⊞₂ y) (a ⊞₂ y') + dist (b ⊞₂ y') (b ⊞₂ y) := by rw [h]
    _ ≤ 2 * dist y y' := by linarith

theorem w728749 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (a y y' : X) (h : w530770 a y' = 0) :
    |w530770 a y| ≤ w225675 a * dist y y' := by
  have := w366186 a y y'
  rwa [h, sub_zero] at this

end w920300.v476373.w238584
