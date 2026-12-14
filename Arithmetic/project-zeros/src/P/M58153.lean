module
public import P.M57794

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped BigOperators NumberField

namespace w920300.v493898.w704916.w960914

variable {L : Type} [Field L] [NumberField L]

def v840495 (x : 𝓞 L) : ℝ := NumberField.house (x : L)

theorem w515328 (x : 𝓞 L) : 0 ≤ v840495 x := NumberField.house_nonneg _

theorem w629331 : v840495 (0 : 𝓞 L) = 0 := by
  simp [v840495, NumberField.house]

theorem w827291 : v840495 (1 : 𝓞 L) = 1 := by
  simpa [v840495] using NumberField.house_pow (0 : L) 0

theorem w620528 (x y : 𝓞 L) : v840495 (x * y) ≤ v840495 x * v840495 y := by
  simpa [v840495] using NumberField.house_mul_le (x : L) (y : L)

theorem w585276 (x y : 𝓞 L) : v840495 (x + y) ≤ v840495 x + v840495 y := by
  simpa [v840495] using NumberField.house_add_le (x : L) (y : L)

theorem w314475 (x : 𝓞 L) : v840495 (-x) = v840495 x := by
  simp [v840495, NumberField.house]

def v072991 (P : (𝓞 L)[X]) (k D m : ℕ) : (𝓞 L)[X] := P ^ ((D - m) / k) * X ^ m

def w130144 (P : (𝓞 L)[X]) (k D : ℕ) (B : ℝ) (G : (𝓞 L)[X]) : Prop :=
  ∃ q : ℕ → 𝓞 L, G = ∑ m ∈ range (D + 1), C (q m) * v072991 P k D m ∧ ∑ m ∈ range (D + 1), v840495 (q m) ≤ B

variable {P : (𝓞 L)[X]} {k D : ℕ}

theorem w130144.mono {B B' : ℝ} {G : (𝓞 L)[X]} (h : w130144 P k D B G) (hB : B ≤ B') : w130144 P k D B' G := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hB⟩

theorem w390933 : w130144 P k D 0 0 :=
  ⟨fun _ => 0, by simp, by simp [w629331]⟩

theorem w130144.add {B₁ B₂ : ℝ} {G₁ G₂ : (𝓞 L)[X]} (h₁ : w130144 P k D B₁ G₁) (h₂ : w130144 P k D B₂ G₂) :
    w130144 P k D (B₁ + B₂) (G₁ + G₂) := by
  obtain ⟨q₁, e₁, b₁⟩ := h₁
  obtain ⟨q₂, e₂, b₂⟩ := h₂
  refine ⟨fun m => q₁ m + q₂ m, ?_, ?_⟩
  · rw [e₁, e₂, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by rw [C_add, add_mul]
  · calc ∑ m ∈ range (D + 1), v840495 (q₁ m + q₂ m) ≤ ∑ m ∈ range (D + 1), (v840495 (q₁ m) + v840495 (q₂ m)) :=
          sum_le_sum fun m _ => w585276 _ _
      _ = ∑ m ∈ range (D + 1), v840495 (q₁ m) + ∑ m ∈ range (D + 1), v840495 (q₂ m) := sum_add_distrib
      _ ≤ B₁ + B₂ := add_le_add b₁ b₂

theorem w130144.smul {B : ℝ} {G : (𝓞 L)[X]} (c : 𝓞 L) (h : w130144 P k D B G) :
    w130144 P k D (v840495 c * B) (C c * G) := by
  obtain ⟨q, e, b⟩ := h
  refine ⟨fun m => c * q m, ?_, ?_⟩
  · rw [e, mul_sum]
    exact sum_congr rfl fun m _ => by rw [C_mul, mul_assoc]
  · calc ∑ m ∈ range (D + 1), v840495 (c * q m) ≤ ∑ m ∈ range (D + 1), v840495 c * v840495 (q m) :=
          sum_le_sum fun m _ => w620528 _ _
      _ = v840495 c * ∑ m ∈ range (D + 1), v840495 (q m) := (mul_sum _ _ _).symm
      _ ≤ v840495 c * B := mul_le_mul_of_nonneg_left b (w515328 c)

theorem w004442 {m : ℕ} (hm : m ≤ D) : w130144 P k D 1 (v072991 P k D m) := by
  refine ⟨fun m' => if m' = m then 1 else 0, ?_, ?_⟩
  · rw [sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_single m]
    · simp [w827291]
    · intro m' _ hm'
      simp [hm', w629331]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

theorem w130144.v078602 {ι : Type*} (s : Finset ι) {B : ι → ℝ} {G : ι → (𝓞 L)[X]}
    (h : ∀ i ∈ s, w130144 P k D (B i) (G i)) : w130144 P k D (∑ i ∈ s, B i) (∑ i ∈ s, G i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using (w390933 : w130144 P k D 0 0)
  · intro a s ha ih h
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem w349823 {k t : ℕ} (hk : 0 < k) (h : (t + 1) / k ≠ t / k) :
    (t + 1) / k = t / k + 1 ∧ ∀ l < k, (t - l) / k = t / k := by
  have hd : k ∣ t + 1 := by
    by_contra hd
    exact h (by rw [Nat.succ_div]; simp [hd])
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  rw [Nat.mul_succ] at hc
  have e : t = k * c' + (k - 1) := by omega
  have hq : t / k = c' := by
    rw [e, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hc, hq, show k * c' + k = k * (c' + 1) by ring, Nat.mul_div_cancel_left _ hk]
  · rw [show t - l = k * c' + (k - 1 - l) by omega, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), hq,
      add_zero]

theorem w129401 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {m : ℕ} (hm : m ≤ D) (a b : 𝓞 L) :
    w130144 P k (D + 1) (v840495 π₀ * v840495 a + v840495 b * (v840495 π₀ + 1 + ∑ l ∈ range k, v840495 (lam l)))
      (C π₀ * v072991 P k D m * (C a * X + C b)) := by
  have e1 : v072991 P k (D + 1) (m + 1) = P ^ ((D - m) / k) * X ^ (m + 1) := by
    simp only [v072991, show D + 1 - (m + 1) = D - m by omega]
  have split : C π₀ * v072991 P k D m * (C a * X + C b) =
      C (π₀ * a) * v072991 P k (D + 1) (m + 1) + C b * (C π₀ * v072991 P k D m) := by
    rw [e1]
    simp only [v072991, C_mul, pow_succ]
    ring
  rw [split]
  have h1 : w130144 P k (D + 1) (v840495 (π₀ * a) * 1) (C (π₀ * a) * v072991 P k (D + 1) (m + 1)) :=
    (w004442 (by omega)).smul _
  have hS : 0 ≤ ∑ l ∈ range k, v840495 (lam l) := sum_nonneg fun l _ => w515328 (lam l)
  have w368920 : D + 1 - m = D - m + 1 := by omega
  by_cases hj : (D - m + 1) / k = (D - m) / k
  · have e2 : C b * (C π₀ * v072991 P k D m) = C (b * π₀) * v072991 P k (D + 1) m := by
      simp only [v072991, w368920, hj, C_mul]
      ring
    rw [e2]
    refine (h1.add ((w004442 (by omega)).smul (b * π₀))).mono ?_
    have := w620528 π₀ a
    have := w620528 b π₀
    have := w515328 b
    have := w515328 π₀
    nlinarith
  · obtain ⟨w974735, w800715⟩ := w349823 (by omega) hj
    have w112245 : k ≤ D - m + 1 := by
      by_contra hlt
      have h0 : (D - m + 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0] at w974735
      exact absurd w974735.symm (Nat.succ_ne_zero _)
    have hπ : C π₀ = P - X * ∑ l ∈ range k, C (lam l) * X ^ l := by
      rw [hP]
      ring
    have hsum : ∑ l ∈ range k, C (-lam l) * v072991 P k (D + 1) (m + 1 + l) =
        -((X * ∑ l ∈ range k, C (lam l) * X ^ l) * (P ^ ((D - m) / k) * X ^ m)) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l < k := mem_range.1 hl
      simp only [v072991, show D + 1 - (m + 1 + l) = D - m - l by omega, w800715 l hl', C_neg]
      ring
    have w694113 : C π₀ * v072991 P k D m =
        v072991 P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * v072991 P k (D + 1) (m + 1 + l) := by
      rw [hsum]
      simp only [v072991, w368920, w974735]
      rw [hπ]
      ring
    rw [w694113]
    have h2 : w130144 P k (D + 1) (1 + ∑ l ∈ range k, v840495 (-lam l) * 1)
        (v072991 P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * v072991 P k (D + 1) (m + 1 + l)) :=
      (w004442 (by omega)).add (w130144.v078602 _ fun l hl =>
        (w004442 (by have := mem_range.1 hl; omega)).smul _)
    refine (h1.add (h2.smul b)).mono ?_
    simp only [mul_one, w314475]
    have := w620528 π₀ a
    have := w515328 b
    have := w515328 π₀
    nlinarith

theorem w130144.v791119 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {G : (𝓞 L)[X]}
    (h : w130144 P k D B G) (a b : 𝓞 L)
    (hK : v840495 π₀ * v840495 a + v840495 b * (v840495 π₀ + 1 + ∑ l ∈ range k, v840495 (lam l)) ≤ K) :
    w130144 P k (D + 1) (B * K) (C π₀ * G * (C a * X + C b)) := by
  obtain ⟨q, e, hb⟩ := h
  have hK0 : 0 ≤ K := le_trans (add_nonneg (mul_nonneg (w515328 _) (w515328 _))
    (mul_nonneg (w515328 _) (add_nonneg (add_nonneg (w515328 _) zero_le_one)
      (sum_nonneg fun l _ => w515328 (lam l))))) hK
  have e' : C π₀ * G * (C a * X + C b) =
      ∑ m ∈ range (D + 1), C (q m) * (C π₀ * v072991 P k D m * (C a * X + C b)) := by
    rw [e, mul_sum, sum_mul]
    exact sum_congr rfl fun m _ => by ring
  rw [e']
  refine (w130144.v078602 _ fun m hm =>
    ((w129401 hk hP (Nat.lt_succ_iff.mp (mem_range.mp hm)) a b).mono hK).smul (q m)).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hb hK0

def v208099 (P : (𝓞 L)[X]) (k D : ℕ) (π₀ : 𝓞 L) (B : ℝ) (F : (𝓞 L)[X]) : Prop :=
  w130144 P k D B (C π₀ ^ D * F)

theorem w628979 (π₀ : 𝓞 L) : v208099 P k 0 π₀ 1 1 := by
  have := w004442 (P := P) (k := k) (D := 0) (m := 0) le_rfl
  simpa [v208099, v072991] using this

theorem v208099.w220890 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : v208099 P k D π₀ B F) (a b : 𝓞 L)
    (hK : v840495 π₀ * v840495 a + v840495 b * (v840495 π₀ + 1 + ∑ l ∈ range k, v840495 (lam l)) ≤ K) :
    v208099 P k (D + 1) π₀ (B * K) (F * (C a * X + C b)) := by
  have := w130144.v791119 hk hP h a b hK
  unfold v208099
  convert this using 1
  rw [pow_succ]
  ring

theorem v208099.w677581 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : v208099 P k D π₀ B F) (a b : 𝓞 L)
    (hK : v840495 π₀ * v840495 a + v840495 b * (v840495 π₀ + 1 + ∑ l ∈ range k, v840495 (lam l)) ≤ K) (n : ℕ) :
    v208099 P k (D + n) π₀ (B * K ^ n) (F * (C a * X + C b) ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.w220890 hk hP a b hK
    rw [← add_assoc, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact this

theorem v208099.w665855 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {K : ℝ} {ι : Type*} (s : Finset ι)
    (a b : ι → 𝓞 L)
    (hK : ∀ i ∈ s, v840495 π₀ * v840495 (a i) + v840495 (b i) * (v840495 π₀ + 1 + ∑ l ∈ range k, v840495 (lam l)) ≤ K)
    (n : ℕ) {B : ℝ} {F : (𝓞 L)[X]} (h : v208099 P k D π₀ B F) :
    v208099 P k (D + s.card * n) π₀ (B * K ^ (s.card * n)) (F * ∏ i ∈ s, (C (a i) * X + C (b i)) ^ n) := by
  classical
  revert hK
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using h
  · intro i s hi ih hK
    have h' := (ih fun j hj => hK j (mem_insert_of_mem hj)).w677581 hk hP (a i) (b i)
      (hK i (mem_insert_self i s)) n
    have e1 : D + (s.card + 1) * n = D + s.card * n + n := by ring
    have e2 : B * K ^ ((s.card + 1) * n) = B * K ^ (s.card * n) * K ^ n := by ring
    have w694113 : F * ((C (a i) * X + C (b i)) ^ n * ∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) =
        F * (∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) * (C (a i) * X + C (b i)) ^ n := by ring
    rw [Finset.card_insert_of_notMem hi, prod_insert hi, e1, e2, w694113]
    exact h'

theorem w352720 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, v840495 (a i) ≤ H) (hb : ∀ i ∈ s, v840495 (b i) ≤ H) (l : ℕ) :
    v840495 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff l) ≤ (2 * H) ^ s.card := by
  classical
  revert ha hb l
  refine Finset.induction_on s ?_ ?_
  · intro _ _ l
    rcases l with _ | l
    · simp [w827291]
    · simp [coeff_one, w629331]
  · intro i s hi ih ha hb l
    have hG := ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
    rw [prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
    have e : ((C (a i) * X + C (b i)) * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l =
        a i * (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l +
          b i * (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l := by
      rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    have hX : v840495 ((X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l) ≤ (2 * H) ^ s.card := by
      rcases l with _ | l
      · rw [coeff_X_mul_zero, w629331]
        exact hM
      · rw [coeff_X_mul]
        exact hG l
    rw [e]
    have w573381 := hG l
    generalize (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = u at hX ⊢
    generalize (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = v at w573381 ⊢
    calc v840495 (a i * u + b i * v) ≤ v840495 (a i * u) + v840495 (b i * v) := w585276 _ _
      _ ≤ v840495 (a i) * v840495 u + v840495 (b i) * v840495 v := add_le_add (w620528 _ _) (w620528 _ _)
      _ ≤ H * (2 * H) ^ s.card + H * (2 * H) ^ s.card :=
          add_le_add (mul_le_mul (ha i (mem_insert_self i s)) hX (w515328 _) hH)
            (mul_le_mul (hb i (mem_insert_self i s)) w573381 (w515328 _) hH)
      _ = (2 * H) ^ s.card * (2 * H) := by ring

theorem w254543 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) :
    (∏ i ∈ s, (C (a i) * X + C (b i))).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [prod_insert hi, Finset.card_insert_of_notMem hi]
  have h1 := natDegree_linear_le (a := a i) (b := b i)
  exact natDegree_mul_le.trans (by omega)

theorem w640609 {p : (𝓞 L)[X]} (hp : p.natDegree ≤ k) :
    p = C (p.coeff 0) + X * ∑ l ∈ range k, C (p.coeff (l + 1)) * X ^ l := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

def w079681 (H : ℝ) (k : ℕ) : ℝ := H * (2 * (2 * H) ^ k + 1 + k * (2 * H) ^ k)

theorem w405602 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, v840495 (a i) ≤ H) (hb : ∀ i ∈ s, v840495 (b i) ≤ H) {a' b' : 𝓞 L} (ha' : v840495 a' ≤ H)
    (hb' : v840495 b' ≤ H) :
    v840495 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) * v840495 a' + v840495 b' *
             (v840495 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
               ∑ l ∈ range s.card, v840495 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1))) ≤
      w079681 H s.card := by
  have hc := w352720 s a b hH ha hb
  have hsum : ∑ l ∈ range s.card, v840495 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) ≤
      s.card * (2 * H) ^ s.card := by
    calc _ ≤ ∑ _l ∈ range s.card, (2 * H) ^ s.card := sum_le_sum fun l _ => hc (l + 1)
      _ = s.card * (2 * H) ^ s.card := by simp
  have h0 := hc 0
  have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
  have hnn : 0 ≤ v840495 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
      ∑ l ∈ range s.card, v840495 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) :=
    add_nonneg (add_nonneg (w515328 _) zero_le_one) (sum_nonneg fun l _ => w515328 _)
  calc _ ≤ (2 * H) ^ s.card * H + H * ((2 * H) ^ s.card + 1 + s.card * (2 * H) ^ s.card) :=
        add_le_add (mul_le_mul h0 ha' (w515328 _) hM)
          (mul_le_mul hb' (by linarith) hnn hH)
    _ = w079681 H s.card := by unfold w079681; ring

end w920300.v493898.w704916.w960914
