import P.M16529

open w403962 w403962.w732699
namespace w595962

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : w340506 ν → ℂ}

theorem w579983 [NeZero m] (h : w021954 Ω) (hF : w547856 Ω 1 F)
    (hl : ∀ l, w007435 ((m : ℤ) • l) F = F) (b : v892385 ν m) :
    ∃ c : ℂ, w377745 b F = c • w360844 1 (w680086 b) (w498431 Ω) := by
  have h₀ (l l') : w007435 (l + (m : ℤ) • l') F = w007435 l F := by
    conv_rhs => rw [← hl l', w007435, w617406, smul_smul, ← w928827,
      ← two_mul, w487193, one_smul, add_comm]
  have h₁ : w547856 Ω 1 (w377745 b F) :=
    Finset.sum_induction _ _ (fun _ _ => w547856.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.w360844 h _).smul _).smul _
  obtain ⟨u, hu⟩ := w182677 b
  have h₂ (l) :
    w360844 1 (w099752 l) (w377745 b F) = w244397 (l.1 ⬝ᵥ l.2 : ℤ) • w244397
    (2 * w040172 (w680086 b) (w099752 l)) • w377745 b F := by
    rw [w377745, w823110, ← w946290 (fun c =>
      w244397 (-2 * w040172 (w680086 b) (w099752 c)) • w007435 c F)
        (fun c c' => by
      rw [h₀]
      congr 1
      refine w205253 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [w340534, w896139, w685715, w844390,
        ← w478646, Int.cast_natCast, hu, w699023]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [w001789, w617406, smul_comm,
      smul_smul (w244397 (2 * _)), ← w928827, w340534, w685715]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.w856725 (h₁.w360844 h (-w680086 b)) fun l => by
    have e := congrArg (w360844 1 (-w680086 b)) (h₂ l)
    rw [w089151, w001789, w001789,
      w667545, smul_comm, ← inv_smul_eq_iff₀ (w232323 _)] at e
    rw [← e, w089151, add_comm, smul_smul,
      w925503 (w099752 l), w684154]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (w232323 _), ← w928827]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← w001789, ← hc, w089151, w684154,
    w077657, add_neg_cancel, w886934]
  simp [w922061]

omit [DecidableEq ν] in
theorem w418121 {a b : w340506 ν} (ha : w221534 a)
    (hb : w221534 b) : ∃ q : ℚ, (w040172 a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := w699023 l l'
  rw [← e, ← e', w478646, w844390] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem w899225 {a : w340506 ν} (ha : w221534 a) {n : ℕ} (n₀ : n ≠ 0) :
    w221534 ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem w664586 (t : ℂ) (r : ℕ) : w244397 t ^ r = w244397 (r * t) := by
  rw [w244397, w244397, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem w940810 (h : w021954 Ω) {j : ℕ} (hF : w547856 Ω 1 F) (hl : ∀ l,
    w007435 (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, w244397 q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, w221534 a →
      κ * w498431 Ω a ∈ R)
    (unit : ∀ a, w221534 a → ∃ l, ∃ z ∈ R, z * (κ * w498431 Ω (a + v422919 3 l)) = 1)
    (small : ∀ l, F (v422919 3 l) ∈ Q) {a : w340506 ν} (ha : w221534 a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : w340506 ν} (ha : w221534 a) (hb : w221534 b) :
    w244397 (k * w040172 a b) ∈ R := by
    obtain ⟨q, e⟩ := w418121 ha hb
    simpa [e] using root (k * q)
  have e := congrFun (w929528 (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _)
      (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := w579983 h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (w853369 b)
  have u : w221534 (v422919 3 l) :=
    w899225 (w545310 l) three_ne_zero
  have h₁ : w377745 b F (v422919 3 l) ∈ Q := by
    rw [w377745, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by
      simpa using phase (-2) (w853369 b)
        (w545310 _))
      (mul (by simpa using root ((w881019 c).1 ⬝ᵥ (w881019 c).2 : ℤ)) (mul (by
        simpa using phase 1 (w545310 _) u) ?_))
    convert small (l + (3 : ℤ) • w881019 c) using 2
    rw [v422919, v422919, w340534, w896139, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (w853369 b) ha)
    (int _ (w850087 ha (w853369 b)))) hz)
    (phase (-1) (w853369 b) u)) h₁ using 1
  have h₂ : w244397 ((-1 : ℤ) * w040172 (w680086 b) (v422919 3 l)) * w244397
    ((1 : ℝ) * w040172 (w680086 b) (v422919 3 l)) = 1 := by
    simp [← w928827, w922061]
  simp only [hc, Pi.smul_apply, smul_eq_mul, w360844, add_comm _ (w680086 b),
    Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * w244397 (1 * w040172 (w680086 b) a) * w498431 Ω
    (w680086 b + a)) * (one + z * κ * w498431 Ω (w680086 b + v422919 3 l) *
    h₂)

end

theorem w884518.w099013 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ}
    {G : w340506 ν → ℂ}
    (hG : w884518 N Ω 1 G) (h : w021954 Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ}
      {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, w244397 q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, w221534 a →
      κ * w498431 Ω a ∈ R)
    (unit : ∀ a, w221534 a → ∃ l, ∃ z ∈ R, z * (κ * w498431 Ω (a + v422919 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • v422919 (3 ^ i) l) ∈ P) {a : w340506 ν}
      (ha : w221534 a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := w899225 ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : w221534 (v422919 3 l₀) :=
    w899225 (w545310 l₀) three_ne_zero
  have val {x} (hx : w221534 x) :
    κ * w360844 1 (v422919 3 l₀) (w498431 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := w418121 c hx
    rw [w360844, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (w850087 hx c))
  have key := w940810 (j := k + k + 1) (Q := P) (F := fun x =>
    (κ * w360844 1 (v422919 3 l₀) (w498431 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x =>
      ?_) root three int unit (fun l => ?_)
    (w627107 a' n)
  · obtain ⟨q, e⟩ := w418121 c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀),
      smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, w360844, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one,
        ← w928827]
    simp [w922061]
  · obtain ⟨f, f₁, f₂⟩ := h.w515119.w360844 h (v422919 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.w499379
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by
      fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, w731808, Prod.smul_fst, w985513, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, w664586, mul_mul_mul_comm, ← w928827, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • w099752 (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = w099752
      ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, w896139, Int.cast_natCast,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [w007435, Pi.smul_apply, smul_eq_mul]
    rw [w360844, smul_add, e, smul_add, w060287 h,
      w732699.w360844.eq_1 _ _ G, ← w667545, ← w928827, ← w928827,
      mul_left_comm κ, mul_pow, w664586,
      mul_left_comm (_ ^ r) (w244397 _), mul_assoc (w244397 _), ← mul_assoc, ← mul_assoc,
        ← w928827, ← w928827, pow_succ, ← hn]
    congr 1
    refine w205253 ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [v422919, w896139, w478646, w844390,
      w699023, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem
      (val (w899225 (w899225 (w545310 l) three_ne_zero) n₀)) r)
      ?_
    convert small (k + k + 1) l using 3
    rw [v422919, v422919, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end w595962
