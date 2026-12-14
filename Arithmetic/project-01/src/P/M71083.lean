import P.M64586

namespace w595962

open w242173.K w242173.K.w561525 Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : V ν → ℂ}

theorem w579983 [NeZero m] (h : w421579 Ω) (hF : w750543 Ω 1 F) (hl : ∀ l, S ((m : ℤ) • l) F = F) (b : w529675 ν m) :
    ∃ c : ℂ, P b F = c • v159054 1 (v749107 b) (w385834 Ω) := by
  have h₀ (l l') : S (l + (m : ℤ) • l') F = S l F := by
    conv_rhs => rw [← hl l', S, w587992, smul_smul, ← w958366, ← two_mul, w347996, one_smul, add_comm]
  have h₁ : w750543 Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => w750543.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.v159054 h _).smul _).smul _
  obtain ⟨u, hu⟩ := w827110 b
  have h₂ (l) : v159054 1 (w502884 l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (v749107 b) (w502884 l)) • P b F := by
    rw [P, w760938, ← w900144 (fun c => ex (-2 * sym (v749107 b) (w502884 c)) • S c F) (fun c c' => by
      rw [h₀]
      congr 1
      refine w001669 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [w240570, w586524, w668331, w542873, ← w370283, Int.cast_natCast, hu, w319795]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [w006831, w587992, smul_comm, smul_smul (ex (2 * _)), ← w958366, w240570, w668331]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.v633342 (h₁.v159054 h (-v749107 b)) fun l => by
    have e := congrArg (v159054 1 (-v749107 b)) (h₂ l)
    rw [w883849, w006831, w006831, w158689, smul_comm, ← inv_smul_eq_iff₀ (w714227 _)] at e
    rw [← e, w883849, add_comm, smul_smul, w129431 (w502884 l), w985354]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (w714227 _), ← w958366]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← w006831, ← hc, w883849, w985354, w728079, add_neg_cancel, w540329]
  simp [w287139]

omit [DecidableEq ν] in
theorem w513710 {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ∃ q : ℚ, (sym a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := w319795 l l'
  rw [← e, ← e', w370283, w542873] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem w899225 {a : V ν} (ha : IsRat a) {n : ℕ} (n₀ : n ≠ 0) : IsRat ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem w118667 (t : ℂ) (r : ℕ) : ex t ^ r = ex (r * t) := by
  rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem w940810 (h : w421579 Ω) {j : ℕ} (hF : w750543 Ω 1 F) (hl : ∀ l, S (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * w385834 Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * w385834 Ω (a + v422919 3 l)) = 1)
    (small : ∀ l, F (v422919 3 l) ∈ Q) {a : V ν} (ha : IsRat a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ex (k * sym a b) ∈ R := by
    obtain ⟨q, e⟩ := w513710 ha hb
    simpa [e] using root (k * q)
  have e := congrFun (w502575 (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _) (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := w579983 h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (w221882 b)
  have u : IsRat (v422919 3 l) := w899225 (w103710 l) three_ne_zero
  have h₁ : P b F (v422919 3 l) ∈ Q := by
    rw [P, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by simpa using phase (-2) (w221882 b) (w103710 _))
      (mul (by simpa using root ((up c).1 ⬝ᵥ (up c).2 : ℤ)) (mul (by simpa using phase 1 (w103710 _) u) ?_))
    convert small (l + (3 : ℤ) • up c) using 2
    rw [v422919, v422919, w240570, w586524, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (w221882 b) ha) (int _ (w080968 ha (w221882 b)))) hz)
    (phase (-1) (w221882 b) u)) h₁ using 1
  have h₂ : ex ((-1 : ℤ) * sym (v749107 b) (v422919 3 l)) * ex ((1 : ℝ) * sym (v749107 b) (v422919 3 l)) = 1 := by
    simp [← w958366, w287139]
  simp only [hc, Pi.smul_apply, smul_eq_mul, v159054, add_comm _ (v749107 b), Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * ex (1 * sym (v749107 b) a) * w385834 Ω (v749107 b + a)) * (one + z * κ * w385834 Ω (v749107 b + v422919 3 l) * h₂)

end

theorem w884518.w099013 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ} {G : V ν → ℂ}
    (hG : w884518 N Ω 1 G) (h : w421579 Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ} {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * w385834 Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * w385834 Ω (a + v422919 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • v422919 (3 ^ i) l) ∈ P) {a : V ν} (ha : IsRat a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := w899225 ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : IsRat (v422919 3 l₀) := w899225 (w103710 l₀) three_ne_zero
  have val {x} (hx : IsRat x) : κ * v159054 1 (v422919 3 l₀) (w385834 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := w513710 c hx
    rw [v159054, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (w080968 hx c))
  have key := w940810 (j := k + k + 1) (Q := P) (F := fun x => (κ * v159054 1 (v422919 3 l₀) (w385834 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x => ?_) root three int unit (fun l => ?_)
    (w949402 a' n)
  · obtain ⟨q, e⟩ := w513710 c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, v159054, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one, ← w958366]
    simp [w287139]
  · obtain ⟨f, f₁, f₂⟩ := h.w499379.v159054 h (v422919 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.w499379
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, w371225, Prod.smul_fst, w024670, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, w118667, mul_mul_mul_comm, ← w958366, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • w502884 (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = w502884 ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, w586524, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [S, Pi.smul_apply, smul_eq_mul]
    rw [v159054, smul_add, e, smul_add, w296844 h, v159054.eq_1 _ _ G, ← w158689, ← w958366, ← w958366, mul_left_comm κ, mul_pow, w118667,
      mul_left_comm (_ ^ r) (ex _), mul_assoc (ex _), ← mul_assoc, ← mul_assoc, ← w958366, ← w958366, pow_succ, ← hn]
    congr 1
    refine w001669 ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [v422919, w586524, w370283, w542873, w319795, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem (val (w899225 (w899225 (w103710 l) three_ne_zero) n₀)) r) ?_
    convert small (k + k + 1) l using 3
    rw [v422919, v422919, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end w595962
