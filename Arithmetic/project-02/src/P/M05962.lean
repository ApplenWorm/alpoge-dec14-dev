import Mathlib.NumberTheory.Height.MvPolynomial
import P.M08769
import P.M82821
import P.M91597

section
open w403962.v227629
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : w882018 n → k} {a a' b b' : w882018 n}

theorem w465632 {e : w456366 →+* ℂ} {Ω c} {E : ℚ →
    w456366} {θ : w882018 n → w456366} (h : w246677 e Ω c E θ) :
    w530511 E θ :=
  ⟨w282979.v074346 e.injective (RingHom.id _) (w121219 h) (by
    simpa only [h.ex, ← h.w456816] using w280147 h.sg (r := 2) two_ne_zero),
      w874639 h⟩

theorem w530511.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k}
    (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : w882018 n → R} {c : k} (c₀ : c ≠ 0)
    (h : w530511 (fun t => f (E t)) fun a => c * f (θ a)) :
      w530511 (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨w282979.v074346 i φ c₀ h.w178655, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : v892385 n 2, E (w126535 (w560311 b) (∑ j, a j)) * ∏ i,
        θ (a i + w560311 b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.w833144 a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem w792683 (h : w282979 2 E θ) (t : ℚ) :
    ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (w287376 h _ t).1, ← w506375 h t.num,
    ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem w606156 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K}
    (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem w384790 (h : w282979 2 E θ) {m : ℕ} (z : m ≠ 0)
    (l : m • a ∈ w429632 n) :
    ∃ (c : v892385 n m) (t : ℚ), θ a = E t * θ (w560311 c) := by
  obtain ⟨c, e⟩ := w559830 z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (w560311 c) a).symm).trans (h.w443008 _ _ e)⟩

theorem w757233 (h : w530511 E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : v892385 n m → v892385 n 2 → v892385 n m) (w : v892385 n m → v892385 n 2 →
      ℚ), ∀ t,
      2 ^ Fintype.card n * θ (w560311 t) ^ 4 = ∑ b,
        E (w t b) * (θ (w560311 (s t b)) * θ (w560311 b) ^ 3) := by
  choose s w e using fun (x : v892385 n m) (b : v892385 n 2) =>
    w384790 h.w178655 z (a := 2 • w560311 x + w560311 b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (w664965 z x) 2)
        (w348580 d (w664965 two_ne_zero b)))
  refine ⟨s, fun t b => w126535 (w560311 b) (2 • w560311 t) + w t b,
    fun t => ?_⟩
  have := h.w833144 ![2 • w560311 t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • w560311 t, 0, 0, 0] : Fin 4 →
    w882018 n) j = 2 • w560311 t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • w560311 t = w560311 t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.w178655.even,
    show 2 • w560311 t - w560311 t = w560311 t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.w178655.add]
  ring

theorem w196201 {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B]
    {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem w738717 {K T : Type} [Field K] [Fintype T] {X : T →
    K} {a : v892385 n 2 → K}
    {s : T → v892385 n 2 → T} {w : T → v892385 n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨w196201 h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using w196201 (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem w182640 (a : w882018 n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ w429632 n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have w314287 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ w429632 n :=
    w894262.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 w314287, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem w530511.w018672 (h : w530511 E θ) (v : AbsoluteValue k ℝ)
    (a : w882018 n) :
    (∃ b : v892385 n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v
      (θ (w560311 b))) ∧
      (IsNonarchimedean v → ∃ b : v892385 n 2,
        v (2 ^ Fintype.card n * θ a) ≤ v (θ (w560311 b))) := by
  obtain ⟨N, z, l⟩ := w182640 a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := w757233 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ :=
    w384790 h.w178655 z' (w348580 (dvd_mul_left N 2) l)
  have := w738717 (X := fun t => θ (w560311 t)) (a := fun b =>
    θ (w560311 b)) e v
    (fun t b => w606156 v (w792683 h.w178655 _)) c
  rwa [u, mul_left_comm, map_mul,
    w606156 v (w792683 h.w178655 _), one_mul]

theorem w102429 (h : w530511 E θ) (t : (2 : k) ≠ 0) (c : Fin 4 →
    w882018 n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ w429632 n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.w833144 fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i
    (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨w560311 b, w664965 two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem w530511.w760372 (h : w530511 E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r)
    (z : r ≠ 0)
    (s : w351299 fun b : v892385 n r => θ (w560311 b) ≠ 0) :
      w845344 θ := by
  let P : w882018 n → Prop := fun a => ∃ b, 2 • b ∈ w429632 n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have w582664 : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, w838305⟩ ⟨y, w223984, y2⟩
    obtain ⟨b, w747348, w583709⟩ :=
      w102429 h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [w838305, w838305, y2, (h.w178655.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem w223984 x1) w747348
    · convert w583709 using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ w429632 n → ∃ b, 4 • b ∈ w429632 n ∧ θ (a + b) ≠ 0 :=
    fun a l => by
    obtain ⟨c, e⟩ := w559830 z (w348580 d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨w560311 c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ w582664 (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ w429632 n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have w182631 : ∀ {b}, 4 • b ∈ w429632 n → P b := fun {b} l => by
    obtain ⟨x, x1, w838305⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert w582664 (w582664 (p0 w838305) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 w838305) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, w838305⟩
    have := w102429 h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [w838305, f2, (h.w178655.even _).trans_ne f2, f2]) 0
    convert w582664 (w182631 (b := (2 : ℚ)⁻¹ • (x - f)) (by
      convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end w403962.w732699.w418408

end

end

section
open w403962.v227629
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : w982096}
  {ε : w456366 →+* PadicAlgCl p} {E : ℚ → w456366} {θ θ' : w882018 n → w456366}
  {τ : w558530 L}

theorem w678256 {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : w882018 n}
    (h : m • a ∈ w429632 n) :
    ∃ (b : v892385 n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : w882018 n → k},
      w530511 E θ →
      θ a = E s * θ (w560311 b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ :=
    w894262.1 (show (m * c) • a ∈ w429632 n by
      rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := w783984 z e
  exact ⟨b, _, fun k =>
    (congrArg _ (add_sub_cancel _ _).symm).trans (k.w178655.w443008 (w560311 b) _ l)⟩

theorem w651928 (h : w530511 E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [w214203 h.w178655]
    | succ N ih => rw [pow_succ, ih, ← h.w178655.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    w506375 h.w178655] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

section
variable {R : Subring w456366} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔
    ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem w943691 : (2 : F) ≠ 0 :=
  fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem w907677 (h : w530511 E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : w456366}
    (m0 : m ≠ 0)
    (b : ∀ b : v892385 n r, ‖ε (θ (w560311 b) / m)‖ ≤ 1) :
      ∃ ϑ : w882018 n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    w943691 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ :=
    (h.w018672 ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ :=
    w678256 z ((by
      norm_num : 2 ∣ 8).trans d) (w664965 two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow,
    w651928 h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem w250500 (f : w171965 ε q τ.1) (y : R) :
    ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : w456366) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem w212649 {ι : Type} (w583265 : q ≠ 0) (f : w171965 ε q τ.1)
    {x x' : ι →
    R} {κ : w456366}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have w525533 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := w250500 hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, w525533⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := w250500 hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, w525533⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

theorem w745329 (h : w530511 E θ) (d : 8 ∣ r) (z : r ≠ 0)
    (u : w057728 ε fun b : v892385 n r => θ (w560311 b)) :
    ∃ (m : w456366) (ϑ : w882018 n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧
      w351299 fun b : v892385 n r => ρ (ϑ (w560311 b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, w382937⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := w907677 hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact w382937 b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (w560311 b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem w374742 {R : Subring w456366} {F : Type} [Field F] (ρ : R →+* F)
    (h : w530511 E θ) {e : ℚ → R} {ϑ : w882018 n → R}
    {m : w456366} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    w530511 (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  w530511.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

end w403962.w732699.w418408

end

end

section
open w403962.v227629
open Matrix Module

noncomputable section
namespace w403962.w732699.w418408

variable {e : w456366 →+* ℂ} {ε : ℚ → w456366}

theorem w203729 {L : w982096} {p q : ℕ} [Fact p.Prime]
    {ι : w456366 →+* PadicAlgCl p} {γ : w558530 L} (f : w171965 ι q γ.1)
    (r : ℕ) : w171965 ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w227741 ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := w250500 hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

end w403962.w732699.w418408

end

end

section
open Matrix Polynomial
noncomputable section
namespace w403962.w732699.w418408

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem w260663 [NormedField k] [IsUltrametricDist k] {E : ℚ →
    k} {θ : w882018 n → k} (h : w530511 E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, w566220 a → ∃ b,
      2 • b ∈ w429632 n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : v892385 n 4, θ (a + w560311 b) ≠ 0) (a : w882018 n) :
      ∃ b : v892385 n 4, ‖θ (a + w560311 b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : v892385 n 4 =>
    ‖θ (A + w560311 i)‖
  have w382937 (A β) (m : 4 • β ∈ w429632 n) :
    ‖θ (A + β)‖ ≤ ‖θ (A + w560311 (ν A))‖ := by
    obtain ⟨i, w, e⟩ := w795305 E m
    simpa [w564317, u] using (congrArg norm (e θ h.w178655 A)).trans_le (by
      simpa [w564317, u] using hν A i)
  have m := fun i : v892385 n 4 => w664965 four_ne_zero i
  have up {A A'} (l : A - A' ∈ w429632 n) :
    ‖θ (A + w560311 (ν A))‖ ≤ ‖θ (A' + w560311 (ν A'))‖ := by
    convert w382937 A' (A - A' + w560311 (ν A)) (smul_add 4 (A - A') _ ▸ add_mem
      (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := w182640 a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ :=
    Finite.exists_min fun c : v892385 n N =>
    ‖θ (w560311 c + w560311 (ν (w560311 c)))‖
  have lo (A) (o : N • A ∈ w429632 n) :
    ‖θ (w560311 c + w560311 (ν (w560311 c)))‖ ≤ ‖θ
    (A + w560311 (ν A))‖ :=
    (w559830 z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • w560311 c) (smul_comm N 2 (w560311 c) ▸ nsmul_mem
    (w664965 z c) 2)
  generalize w560311 c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-w560311 (ν (2 • B))) (w566220.v480196 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize w560311 (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ w429632 n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.w833144 ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ),
    -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t,
    show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by
      module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + w560311 (ν B))‖ :=
    (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + w560311 (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := w709768 (w664965 two_ne_zero b)
      have x₃ := w709768 x₁
      have w571971 (γ) (o : 4 • γ ∈ w429632 n) :
        ‖θ (-(B + γ) + w560311 b)‖ ≤ ‖θ (B + w560311 (ν B))‖ := by
        rw [← h.w178655.even, show -(-(B + γ) + w560311 b) = B + (γ - w560311 b) by
          abel]
        exact w382937 _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := w382937 B (β - δ - x + w560311 b) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := w571971 (β - δ + x) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := w571971 δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem w969534 [Field k] {E : ℚ → k} {θ : w882018 n → k} (h : w530511 E θ)
    (t : (2 : k) ≠ 0) (s : w845344 θ)
    (ne : ∀ a, ∃ b : v892385 n 4, θ (a + w560311 b) ≠ 0) : w388622 2 θ :=
      fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (w560311 i) ⟨2, w664965 four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ :=
    w102429 h t ![-a + w560311 i, -a + w560311 i,
    w560311 i + x, -(w560311 i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.w178655.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end w403962.w732699.w418408

end

end
