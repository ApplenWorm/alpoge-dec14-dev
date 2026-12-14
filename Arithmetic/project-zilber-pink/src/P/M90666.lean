module
public import P.M05123
public import P.M58125

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace w492574

theorem w797619 {n : ℕ} : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w390647 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) : w849085 n (a + b) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  obtain ⟨w456038, ⟨C, hC⟩, w303567, w824431⟩ := hb
  refine ⟨fun m => (h1 m).add (w456038 m), ⟨B + C, fun m μ => add_le_add (hB m μ) (hC m μ)⟩,
    fun m μ => add_le_add (h3 m μ) (w303567 m μ), fun m hm => ?_⟩
  funext μ
  simp [h4 m hm, w824431 m hm]

theorem w782271 {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0)) (hl : ∀ a ∈ l, ∀ α, w849085 n (a α)) (α : σ) :
    w849085 n (l.sum α) := by
  induction l with
  | nil => exact w797619
  | cons a l ih =>
    rw [List.sum_cons, Pi.add_apply]
    exact w390647 (hl a (by simp) α) (ih fun b hb => hl b (by simp [hb]))

theorem w398698 (w : w178017) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0))
    (hl : ∀ a ∈ l, ∀ α, w849085 n (a α)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w.v896483 P n l.sum E = (l.map fun a => w.v896483 P n a E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.foldr_nil]; exact w.w469567 P hP hE
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∀ α, w849085 n (b α) := fun b hb => hl b (by simp [hb])
    rw [List.sum_cons, w.w422331 P hP (hl a (by simp)) (w782271 l hl') hE, ih hl', List.map_cons,
      List.foldr_cons]

theorem w742775 (w : w178017) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ s, ∀ α, w849085 n (a i α)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w369767 fun o α => E α o) : w.v896483 P n (∑ i ∈ s, a i) E = w381257 s fun i => w.v896483 P n (a i) E := by
  have hl : ∀ b ∈ s.toList.map a, ∀ α, w849085 n (b α) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ha i (Finset.mem_toList.1 hi)
  rw [← Finset.sum_map_toList, w398698 w P hP _ hl hE, List.map_map]
  rfl

theorem w551011 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (w815056 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel w815056]

theorem w057950 {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) :
    100 ≤ G ∧ 1 / G ≤ S⁻¹ ^ 9 ∧ S⁻¹ ^ 9 ≤ 1 ∧ S ^ 3 ≤ G ∧ S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 ∧ G ^ 10 ≤ ω.Λ ∧
      G ^ 70 ≤ ω.Λ ∧ 0 ≤ Real.log G ∧ Real.log G ≤ S := by
  obtain ⟨hS, w903318, w463900, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w871604 : (0 : ℝ) < S := by linarith
  have w462571 : ∀ k : ℕ, k ≤ 50 → S ^ k ≤ G := fun k hk => (pow_le_pow_right₀ hS1 hk).trans w903318
  have hG : 100 ≤ G := by
    have := w462571 1 (by norm_num)
    rw [pow_one] at this
    linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have w114572 : 0 ≤ S⁻¹ := inv_nonneg.2 w871604.le
  refine ⟨hG, ?_, pow_le_one₀ w114572 hinv, w462571 3 (by norm_num), pow_le_pow_of_le_one w114572 hinv (by norm_num),
    (pow_le_pow_right₀ w417284 (by norm_num)).trans hΛ, (pow_le_pow_right₀ w417284 (by norm_num)).trans hΛ,
    Real.log_nonneg w417284, w463900⟩
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos w871604 9) (w462571 9 (by norm_num))

theorem w123204 {m : ℕ} [NeZero m] {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → w131897 → ZMod m} {V : σ → w131897 → ℤ}
    (h : w098394 τ E V) : w098394 (4 * τ) E V :=
  ⟨h.1, fun α => (h.2 α).trans (by linarith)⟩

theorem w827549 {S : ℝ} (hS : 0 ≤ S) : 0 ≤ v918804 S := pow_nonneg (inv_nonneg.2 hS) _

end w492574

open w492574

theorem w178017.w463243.add {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ} (ha : w733139 ω S n a V) (hb : w733139 ω S n b V)
    (hab : w733139 ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (w681963 : e' ≤ 1)
    (h : w.w463243 ω S n a V B e) (h' : w.w463243 ω S n b V B' e') :
    w.w463243 ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  obtain ⟨hG, w037486, hδ1, w819297, hδ2, w142391, -, w823810, w702144⟩ := w057950 hreg
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h
  obtain ⟨y', f', hy', w260546, w311748, hf'⟩ := h'
  obtain ⟨z, hz, -, w172296⟩ := w429240 w.w727006 ω hG w037486 hδ1 w819297 w819297 hB hB' w142391 hy hy'
  classical
  have w169809 : ∀ P ∈ ω.S, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V :=
    fun P hP => (hab.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (w169809 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w098394 (v918804 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (w169809 P hP).choose_spec
  have w578794 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have hR : S ^ 3 + S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := w551011 (C := 3) hS (k := 3) (m := 7) (by norm_num) (by norm_num)
    linarith
  have w337904 : ω.w953472 (S⁻¹ ^ 9) fun P =>
      dist (w.A.w420401 P z) (w.v896483 P n ((a + b) P) (E P)) ≤ (f P + f' P) + S⁻¹ ^ 2 := by
    refine v052466.w953472.mono ω w172296 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    have hsum : w.v896483 P n ((a + b) P) (E P) = w.v896483 P n (a P) (E P) ⊞₂ w.v896483 P n (b P) (E P) :=
      w.w422331 P h7 (ha.2.2 P hP).1 (hb.2.2 P hP).1 (hE P hP).1
    rw [hsum]
    calc dist (w.A.w420401 P z) (w.v896483 P n (a P) (E P) ⊞₂ w.v896483 P n (b P) (E P))
        ≤ dist (w.A.w420401 P z) (w.A.w420401 P y ⊞₂ w.A.w420401 P y') +
            dist (w.A.w420401 P y ⊞₂ w.A.w420401 P y') (w.v896483 P n (a P) (E P) ⊞₂ w.v896483 P n (b P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + (f P + f' P) :=
          add_le_add hQ.1 ((w903466.w933315 _ _ _ _).trans
            (add_le_add (hf P hP _ (hE P hP)) (hf' P hP _ (hE P hP))))
      _ ≤ (f P + f' P) + S⁻¹ ^ 2 := by linarith
  have w112245 : ∑ P ∈ ω.S, ω.w P * (f P + f' P) ≤ e + e' := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨u, g, hu, hg0, w718143, hg⟩ := w.w890109 hreg hab hz hR E
    (fun P hP => w123204 (w827549 hS0) (hE P hP)) (fun P => add_nonneg (w029106 P) (w260546 P))
    (by linarith) w112245 w337904
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, w718143, hg⟩
  have w687945 := w551011 (C := 3 * 10 ^ 4) hS (k := 4) (m := 30) (by norm_num) (by norm_num)
  have hmul : 10 ^ 4 * (S ^ 3 + S ^ 3 + 1) * Real.log G ≤ 10 ^ 4 * (3 * S ^ 3) * S :=
    mul_le_mul (by linarith) w702144 w823810 (by positivity)
  have w633072 : 10 ^ 4 * (3 * S ^ 3) * S = 3 * 10 ^ 4 * S ^ 4 := by ring
  linarith

theorem w178017.w463243.smul {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ} (ha : w733139 ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : w733139 ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.w463243 ω S n a V B e) :
    w.w463243 ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h
  classical
  have w169809 : ∀ P ∈ ω.S, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V :=
    fun P hP => (hca.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (w169809 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w098394 (v918804 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (w169809 P hP).choose_spec
  have hR : (c : ℝ) * S ^ 3 ≤ S ^ 7 := by
    have h4 := w551011 (C := 1) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    have : (c : ℝ) * S ^ 3 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hS0 3)
    have w633072 : S * S ^ 3 = 1 * S ^ 4 := by ring
    linarith
  have w337904 : ω.w953472 (S⁻¹ ^ 9) fun P =>
      dist (w.A.w420401 P (c • y)) (w.v896483 P n ((c • a) P) (E P)) ≤ c * f P + S⁻¹ ^ 2 := by
    refine v052466.w953472.mono ω (v052466.w064037 ω fun P hP => ?_) (by positivity) fun _ _ hQ => hQ
    have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    rw [v746865.w817772, show (c • a) P = c • a P from rfl,
      w.w273869 P h7 (ha.2.2 P hP).1 c (hE P hP).1, w903466.v039638]
    have := mul_le_mul_of_nonneg_left (hf P hP _ (hE P hP)) (NNReal.coe_nonneg c)
    have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
    linarith
  have w112245 : ∑ P ∈ ω.S, ω.w P * (c * f P) ≤ c * e := by
    have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  exact w.w890109 hreg hca (hy.smul w.w727006 c) hR E (fun P hP => w123204 (w827549 hS0) (hE P hP))
    (fun P => mul_nonneg (NNReal.coe_nonneg c) (w029106 P)) (by linarith) w112245 w337904

theorem w178017.w463243.w635416 {w : w178017} {ω : v052466} {S : ℝ} (hS : 0 ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, w849085 n (a P α)) {V : σ → w131897 → ℤ} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.w463243 ω S n a V B e) :
    w.w463243 ω S n (c • a) V (c * B) (c * e) := by
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, fun P => c * f P, (hy.smul w.w727006 c).mono ?_ le_rfl, fun P => mul_nonneg (NNReal.coe_nonneg c) (w029106 P), ?_,
    fun P hP E hE => ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hS 3)
    linarith
  · have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  · rw [v746865.w817772, show (c • a) P = c • a P from rfl, w.w273869 P (ω.w899016 P hP) (ha P hP) c hE.1,
      w903466.v039638]
    exact mul_le_mul_of_nonneg_left (hf P hP E hE) (NNReal.coe_nonneg c)

theorem w178017.w463243.v078602 {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ}
    (ha : ∀ i ∈ s, w733139 ω S n (a i) V) (hsum : w733139 ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.w463243 ω S n (a i) V (B i) (e i)) :
    w.w463243 ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  obtain ⟨hG, w037486, hδ1, w819297, hδ2, -, w929002, w823810, w702144⟩ := w057950 hreg
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have w903318 : S ≤ G := by
    have := w819297
    have h1 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  classical
  simp only [w178017.w463243, w178017.w006080] at h
  choose! y f hy w029106 hfe hf using h
  obtain ⟨z, hz, -, w172296⟩ := w529899 w.w727006 ω hG w037486 hδ1 s (hs.trans w903318) (R := fun _ => S ^ 3) hy
    (fun _ _ => w819297) hB w929002
  have w169809 : ∀ P ∈ ω.S, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V :=
    fun P hP => (hsum.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (w169809 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w098394 (v918804 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (w169809 P hP).choose_spec
  have hcard0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have w092377 : ∑ _i ∈ s, S ^ 3 = s.card * S ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
  have w224482 : s.card * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right hs (pow_nonneg hS0 3)
    have w633072 : S * S ^ 3 = S ^ 4 := by ring
    linarith
  have w689553 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by linarith)
  have hR : ∑ _i ∈ s, S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := w551011 (C := 2) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    rw [w092377]
    linarith
  have w337904 : ω.w953472 (S⁻¹ ^ 9) fun P =>
      dist (w.A.w420401 P z) (w.v896483 P n ((∑ i ∈ s, a i) P) (E P)) ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by
    refine v052466.w953472.mono ω w172296 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    rw [Finset.sum_apply, w742775 w P h7 s (fun i => a i P) (fun i hi => ((ha i hi).2.2 P hP).1)
      (hE P hP).1]
    calc dist (w.A.w420401 P z) (w381257 s fun i => w.v896483 P n (a i P) (E P))
        ≤ dist (w.A.w420401 P z) (w381257 s fun i => w.A.w420401 P (y i)) +
            dist (w381257 s fun i => w.A.w420401 P (y i)) (w381257 s fun i => w.v896483 P n (a i P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + ∑ i ∈ s, f i P :=
          add_le_add hQ ((w121177 s _ _).trans (Finset.sum_le_sum fun i hi => hf i hi P hP _ (hE P hP)))
      _ ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by linarith
  have w112245 : ∑ P ∈ ω.S, ω.w P * ∑ i ∈ s, f i P ≤ ∑ i ∈ s, e i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i hi => hfe i hi
  have w162504 : ∑ i ∈ s, e i ≤ S + 1 := by
    have : ∑ i ∈ s, e i ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum he
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨u, g, hu, hg0, w718143, hg⟩ := w.w890109 hreg hsum hz hR E
    (fun P hP => w123204 (w827549 hS0) (hE P hP)) (fun P => Finset.sum_nonneg fun i hi => w029106 i hi P)
    w162504 w112245 w337904
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, w718143, hg⟩
  have w687945 := w551011 (C := 4 * 10 ^ 5) hS (k := 6) (m := 30) (by norm_num) (by norm_num)
  have hA : (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ S * (2 * S ^ 4) := by
    rw [w092377]
    exact mul_le_mul hs (by linarith) (by positivity) hS0
  have hmul : 2 * 10 ^ 5 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) * Real.log G ≤ 2 * 10 ^ 5 * (S * (2 * S ^ 4)) * S := by
    have : 2 * 10 ^ 5 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) = 2 * 10 ^ 5 * ((s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1)) := by
      ring
    rw [this]
    exact mul_le_mul (by linarith) w702144 w823810 (by positivity)
  have w633072 : 2 * 10 ^ 5 * (S * (2 * S ^ 4)) * S = 4 * 10 ^ 5 * S ^ 6 := by ring
  linarith
end w883580
