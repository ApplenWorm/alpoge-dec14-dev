import P.M45289
import P.M91424
import P.M14224
set_option autoImplicit false

namespace w675311.E.v342601
open NumberField Module w341306 w341306.w618655
variable {K : Type} [Field K] [NumberField K]
def w117227 (H : ℝ) (k : ℕ) (x : K) : Prop := v074912 (w236842 k (finrank ℚ K) H) x

section
variable (w283160 : w899759) {H : ℝ} (H1 : 1 ≤ H) {a b : ℕ} {x y : K}
include w283160 H1
theorem mono (h : w117227 H a x) (l : a ≤ b) : w117227 H b x := w074002.mono h ((w283160 a b _ _ 0 H H finrank_pos H1).2.2.1 l le_rfl le_rfl)
theorem mul (h : w117227 H a x) (k : w117227 H b y) : w117227 H (a + b + 1) (x * y) := w074002.mono (w074002.mul h k) (w283160 a b _ 0 0 H H finrank_pos H1).2.2.2.1
theorem v494659 (a : ℕ) : 1 ≤ w236842 a (finrank ℚ K) H := H1.trans (w283160 a 0 _ 0 0 H H finrank_pos H1).1
theorem add (h : w117227 H a x) (k : w117227 H b y) : w117227 H (a + b + 4) (x + y) := by
  have p := (w283160 a b _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.1
  have q : (2 : ℝ) ≤ w236842 2 (finrank ℚ K) H := by exact_mod_cast (w283160 0 0 _ 0 2 H H finrank_pos H1).2.1
  have r := (w283160 (a + b + 1) 2 _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.1
  rw [show a + b + 1 + 2 + 1 = a + b + 4 from rfl] at r
  exact w074002.mono (w074002.add h k) ((mul_le_mul p q zero_le_two (zero_le_one.trans (v494659 w283160 H1 (a + b + 1)))).trans r)
theorem v308409 (h : w117227 H a x) (x0 : x ≠ 0) : w117227 H (a + 4) x⁻¹ := by
  refine w074002.mono (w074002.v308409 le_rfl h x0) ((pow_le_pow_right₀ (v494659 w283160 H1 a) (show _ ≤ finrank ℚ K * 3 by have := finrank_pos (R := ℚ) (M := K); omega)).trans ?_)
  rw [pow_mul]
  have p := (w283160 a 0 _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.2.2.1
  have q := (w283160 (a + 1) 0 _ 0 3 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.2.1
  rw [show a + 1 + 3 = a + 4 from rfl] at q
  exact (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (v494659 w283160 H1 a)) _) p 3).trans q
theorem w074567 (h : v489348 (w236842 a (finrank ℚ K) H) x) : w117227 H a x := ⟨⟨1, one_pos, by simpa using v494659 w283160 H1 a, by simpa using h.1⟩, h.2⟩
theorem v284890 {t : ℕ} (h : (t : ℝ) ≤ w236842 a (finrank ℚ K) H) : w117227 H a (t : K) := w074567 w283160 H1 ⟨w074002.v284890 t, fun ι => by simpa using h⟩
theorem w095070 (a : ℕ) : w117227 H a (0 : K) := by simpa using v284890 (K := K) (t := 0) w283160 H1 (by simpa using zero_le_one.trans (v494659 w283160 H1 a))
theorem v122109 (a : ℕ) : w117227 H a (1 : K) := by simpa using v284890 (K := K) (t := 1) w283160 H1 (by simpa using v494659 w283160 H1 a)
omit w283160 H1 in
theorem v480196 (h : w117227 H a x) : w117227 H a (-x) := ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, by simpa using q.2.2.neg⟩, fun ι => by simpa using h.2 ι⟩
theorem v078602 {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, w117227 H a (f i)) {n : ℕ} (c : Fintype.card ι ≤ n) : w117227 H (n * (a + 4)) (∑ i, f i) := by
  refine mono w283160 H1 (a := (Finset.univ : Finset ι).card * (a + 4)) ?_ (Nat.mul_le_mul_right _ c)
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact w095070 w283160 H1 _
  | cons i s m k => rw [Finset.sum_cons, Finset.card_cons]; exact mono w283160 H1 (add w283160 H1 (h i) k) (le_of_eq (by ring))
theorem v227210 {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, w117227 H 0 (f i)) {n : ℕ} (c : Fintype.card ι ≤ n) : w117227 H n (∏ i, f i) := by
  refine mono w283160 H1 (a := (Finset.univ : Finset ι).card) ?_ c
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact v122109 w283160 H1 _
  | cons i s m k => rw [Finset.prod_cons, Finset.card_cons]; exact mono w283160 H1 (mul w283160 H1 (h i) k) (le_of_eq (by ring))
theorem det {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ K) (h : ∀ i j, w117227 H 0 (A i j)) {n : ℕ} (c : Fintype.card μ ≤ n) : w117227 H (n.factorial * (n + 4)) A.det := by
  rw [Matrix.det_apply]
  refine v078602 w283160 H1 (fun σ => ?_) (by rw [Fintype.card_perm]; exact Nat.factorial_le c)
  have p := v227210 w283160 H1 (fun i => h (σ i) i) c
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact v480196 p

theorem v821038 {c : ℕ} (red : ∀ D : ℕ, 0 < D → ∀ y : 𝓞 K, ∃ z : 𝓞 K, v489348 (D * w236842 c (finrank ℚ K) H) ((y - D * z : 𝓞 K) : K)) {ι : Type} [Fintype ι] (d : ι → K) {M n : ℕ} (M0 : 0 < M)
    (cn : Fintype.card ι ≤ n) (s : ∀ i, w117227 H a (d i)) (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → (∀ i, d i ∈ O) ∧ ∃ i, O.valuation (d i) = 1) :
    ∃ y : ι → K, ∑ i, y i * d i = 1 ∧ ∀ i, w117227 H ((n + 2) * (2 * a + c + 20)) (y i) ∧ ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → y i ∈ O := by
  classical
  obtain ⟨i₀, z⟩ := (h ⊤ (((⊤ : ValuationSubring K).valuation_eq_one_iff ⟨M, trivial⟩).1 (IsUnit.of_mul_eq_one ⟨(M : K)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 M0.ne')))))).2
  have z : d i₀ ≠ 0 := fun e => by simp [e] at z
  have w233073 := v308409 w283160 H1 (s i₀) z
  obtain ⟨D, w109557, w231127, u⟩ := w233073.1
  obtain ⟨t, k, y, t0, w757562, ⟨t', w412504⟩, e⟩ := v791575 d i₀ w109557 ⟨_, u⟩ (inv_mul_cancel_right₀ z _) fun O o => (h O o).2
  choose q hq using red D w109557
  have w744651 : (t : K) ≠ 0 := Nat.cast_ne_zero.2 t0.ne'
  have st : w117227 H (a + 4) (t : K) := v284890 w283160 H1 ((Nat.cast_le.2 w757562).trans w231127)
  let r : ι → K := fun i => ((y i - D * q (y i) : 𝓞 K) : K)
  have sr : ∀ i, w117227 H (a + 4 + c + 1) (r i) := fun i => w074567 w283160 H1 ⟨(hq _).1, fun ι => ((hq _).2 ι).trans
    ((mul_le_mul_of_nonneg_right w231127 (zero_le_one.trans (v494659 w283160 H1 c))).trans (w283160 _ c _ 0 0 H H finrank_pos H1).2.2.2.1)⟩
  have w169351 := mul w283160 H1 (add w283160 H1 st (v480196 (v078602 w283160 H1 (fun i => mul w283160 H1 (sr i) (s i)) cn))) w233073
  refine ⟨fun i => (t : K)⁻¹ * (r i + if i = i₀ then (t + -∑ i, r i * d i) * (d i₀)⁻¹ else 0), ?_, fun i => ⟨?_, fun O o => mul_mem ?_ (add_mem (int O _) ?_)⟩⟩
  · simp only [mul_assoc, add_mul (r _), ite_mul, zero_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    field_simp
    ring
  · refine mono w283160 H1 (mul w283160 H1 (v308409 w283160 H1 st w744651) (add w283160 H1 (sr i) (b := a + 4 + n * (a + 4 + c + 1 + a + 1 + 4) + 4 + (a + 4) + 1) ?_)) (by nlinarith)
    split_ifs
    exacts [w169351, w095070 w283160 H1 _]
  · have m : (t : K) * t' = M ^ k := by exact_mod_cast w412504.symm
    rw [show (t : K)⁻¹ = t' * (M : K)⁻¹ ^ k by rw [inv_pow, ← m, mul_inv, mul_left_comm, mul_inv_cancel₀ fun e => pow_ne_zero k (Nat.cast_ne_zero.2 M0.ne') (by rw [← m, e, mul_zero]), mul_one]]
    exact mul_mem (natCast_mem O _) (pow_mem (by rw [← O.valuation_le_one_iff, map_inv₀, o, inv_one]) k)
  · split_ifs
    · rw [show (t + -∑ i, r i * d i) * (d i₀)⁻¹ = D * (d i₀)⁻¹ * ∑ i, q (y i) * d i by
        rw [← e, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [r]; push_cast; ring]
      exact mul_mem (int O ⟨_, u⟩) (sum_mem fun i _ => mul_mem (int O _) ((h O o).1 i))
    · exact zero_mem _

theorem v044035 {c σ : ℕ} (red : ∀ D : ℕ, 0 < D → ∀ y : 𝓞 K, ∃ z : 𝓞 K, v489348 (D * w236842 c (finrank ℚ K) H) ((y - D * z : 𝓞 K) : K)) {μ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (A : Matrix μ ν K) {M : ℕ} (cs : Fintype.card μ + Fintype.card ν ≤ σ) (M0 : 0 < M) (s : ∀ i j, w117227 H 0 (A i j))
    (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) : ∃ B : Matrix ν μ K, A * B = 1 ∧ ∀ i j,
      w117227 H ((σ + 1) ^ σ * (((σ + 1) ^ σ + 2) * (2 * (σ.factorial * (σ + 4)) + c + 20) + σ * (σ.factorial * (σ + 4) + 5) + 5)) (B i j) ∧ ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → B i j ∈ O := by
  classical
  have cm : Fintype.card μ ≤ σ := by omega
  have cn : Fintype.card (μ → ν) ≤ (σ + 1) ^ σ := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos cm)
  obtain ⟨y, e, hy⟩ := v821038 w283160 H1 red (fun I : μ → ν => (A.submatrix id I).det) M0 cn (fun I => det w283160 H1 _ (fun i j => s _ _) cm) fun O o => ⟨fun I => w293545 O _ fun i j => (h O o).1 _ _, (h O o).2⟩
  refine ⟨∑ I, y I • ((1 : Matrix ν ν K).submatrix id I * (A.submatrix id I).adjugate), ?_, fun i j => ?_⟩
  · rw [Matrix.mul_sum, ← one_smul K (1 : Matrix μ μ K), ← e, Finset.sum_smul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, show A * (1 : Matrix ν ν K).submatrix id I = A.submatrix id I by ext; simp [Matrix.mul_apply, Matrix.one_apply], Matrix.mul_adjugate, mul_smul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Matrix.adjugate_apply, Matrix.submatrix_apply, Matrix.one_apply]
  refine ⟨v078602 w283160 H1 (a := _ + _ + 1) (fun I => mul w283160 H1 (hy I).1 (v078602 w283160 H1 (a := _ + 1) (fun k => ?_) cm)) cn, fun O o => sum_mem fun I _ => mul_mem ((hy I).2 O o) (sum_mem fun k _ => mul_mem ?_
    (w293545 O _ (w215508 (· ∈ O) O.zero_mem O.one_mem _ (fun _ _ => (h O o).1 _ _) _ _)))⟩
  · refine mono w283160 H1 (mul w283160 H1 (a := 0) ?_ (det w283160 H1 _ (w215508 (w117227 H 0) (w095070 w283160 H1 0) (v122109 w283160 H1 0) (A.submatrix id I) (fun _ _ => s _ _) j k) cm)) (by omega)
    split_ifs
    exacts [v122109 w283160 H1 0, w095070 w283160 H1 0]
  · split_ifs
    exacts [O.one_mem, O.zero_mem]
end

theorem v879687 (k : w087046) (c : ℕ) : Computable fun σ : ℕ => (σ + 1) ^ σ * (((σ + 1) ^ σ + 2) * (2 * (σ.factorial * (σ + 4)) + c + 20) + σ * (σ.factorial * (σ + 4) + 5) + 5) := by
  have A := fun {f g : ℕ → ℕ} a b => ((k f g).1 a b).1
  have M := fun {f g : ℕ → ℕ} a b => ((k f g).1 a b).2.1
  have p : Primrec fun σ : ℕ => (σ + 1) ^ σ := ((k _ _).1 Primrec.succ Primrec.id).2.2.1
  have f : Primrec fun σ : ℕ => σ.factorial * (σ + 4) := M ((k _ _).1 Primrec.id Primrec.id).2.2.2 (A Primrec.id (.const 4))
  exact (M p (A (A (M (A p (.const 2)) (A (A (M (.const 2) f) (.const c)) (.const 20))) (M Primrec.id (A f (.const 5)))) (.const 5))).to_comp
end w675311.E.v342601

namespace w675311.E
open NumberField Module w341306 w341306.w618655

theorem w310414 : v119115 → w990209 → w424664 → w866278 := by
  rintro - e ⟨c, hc⟩
  refine ⟨_, v342601.v879687 e.w382273 c, fun σ μ ν K _ _ _ _ _ A M H cs M0 H1 s h => ?_⟩
  have d : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have w979360 : 1 ≤ H * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le H1 d
  refine v342601.v044035 e.w848280 w979360 (fun D w109557 y => ((hc K D w109557).2 y).imp fun z q => ⟨q.1, fun ι => (q.2 ι).trans (mul_le_mul_of_nonneg_left ?_ D.cast_nonneg)⟩) A cs M0
    (fun i j => w074002.mono (s i j) ((le_mul_of_one_le_right (zero_le_one.trans H1) d).trans (e.w848280 0 0 _ 0 0 _ 0 finrank_pos w979360).1)) h
  exact (e.w848280 c c _ _ 0 _ _ finrank_pos d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (zero_le_one.trans d) H1)
end w675311.E
