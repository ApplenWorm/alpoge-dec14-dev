module
public import P.M44629
public import P.M81227

public section

noncomputable section
namespace w387988.w530595.v801307
open NumberField Height Real Module Polynomial w439130.V.w618655 w387988.w530595.w300631

namespace w023300

variable {d n : ℕ}

def w444854 (n : ℕ) (q : ℚ) (i : ℕ) : ℤ := q.num ^ i * (q.den : ℤ) ^ (n - i)

def w279731 (c : Fin d × Fin (n + 1) → w937576 d n) (z : ℚ × ℚ) : MvPolynomial (w937576 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (w444854 n z.2 p.1 * w444854 n z.1 p.2) * MvPolynomial.X (c p)

def w432676 (z : ℚ × ℚ) : MvPolynomial (w937576 d n) ℤ :=
  ∑ q : Fin (n + 1), MvPolynomial.C ((z.2.den : ℤ) ^ n * w444854 n z.1 q) *
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl q)))

def w880971 (a : Fin 3) : MvPolynomial (w937576 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def w906087 (z : ℚ × ℚ) : MvPolynomial (w937576 d n) ℤ :=
  w279731 (fun p => Sum.inr (Sum.inl p)) z ^ 2 * w432676 z -
    ∏ a : Fin 3, (w279731 Sum.inl z - w880971 a * w432676 z)

def w967398 (T : Finset (ℚ × ℚ)) (E : Finset ℚ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (w937576 d n) ℤ) :=
  {f | (∃ z ∈ T, z.1 ∉ E ∧ f = w906087 z) ∨ f = inverse i j l}

theorem w777716 {k : Type} [Field k] [CharZero k] (q : ℚ) {i : ℕ} (hi : i ≤ n) :
    (w444854 n q i : k) = (q : k) ^ i * (q.den : k) ^ n := by
  have hden : (q.den : k) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hnum : (q.num : k) = (q : k) * q.den := by
    rw [Rat.cast_def]
    field_simp
  rw [w444854]
  push_cast
  rw [hnum, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]

theorem w571411 {k : Type} [Field k] [CharZero k] (z : ℚ × ℚ) : (z.2.den : k) ^ n * (z.1.den : k) ^ n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 z.2.den_ne_zero)) (pow_ne_zero _ (Nat.cast_ne_zero.2 z.1.den_ne_zero))

theorem w131664 {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : w937576 d n → k)
    (c : Fin d × Fin (n + 1) → w937576 d n) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (w279731 c z) =
      (z.2.den : k) ^ n * (z.1.den : k) ^ n * (v960740 fun p => u (c p)).evalEval (z.1 : k) (z.2 : k) := by
  rw [w881883, Finset.mul_sum]
  simp only [w279731, map_sum, map_mul, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [w777716 _ (by have := p.1.2; omega), w777716 _ (by have := p.2.2; omega)]
  ring

theorem w036025 {k : Type} [Field k] [CharZero k] (u : w937576 d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (w432676 (d := d) z) = (z.2.den : k) ^ n * (z.1.den : k) ^ n *
      (w781150 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) := by
  rw [w452465, Finset.mul_sum]
  simp only [w432676, map_sum, map_mul, map_pow, map_natCast, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [w777716 _ (by have := q.2; omega)]
  ring

theorem w834686 {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : w937576 d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (w906087 z) = ((z.2.den : k) ^ n * (z.1.den : k) ^ n) ^ 3 *
      ((v960740 fun p => u (Sum.inr (Sum.inl p))).evalEval (z.1 : k) (z.2 : k) ^ 2 *
          (w781150 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) -
        ∏ a : Fin 3, ((v960740 fun p => u (Sum.inl p)).evalEval (z.1 : k) (z.2 : k) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            (w781150 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k))) := by
  simp only [w906087, map_sub, map_mul, map_pow, map_prod, w131664 hdn, w036025, w880971,
    MvPolynomial.aeval_X]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  ring

theorem w523336 {k : Type} [Field k] {x y y' : k} (hx : x ≠ 0) (e : Fin 3 → k) :
    y' ^ 2 * x - ∏ a : Fin 3, (y - e a * x) = x ^ 3 * ((y' / x) ^ 2 - ∏ a : Fin 3, (y / x - e a)) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  field_simp

theorem w400190 {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (ℚ × ℚ)} {E : Finset ℚ}
    {i : Fin d} {j l : Fin (n + 1)} (hdn : d ≤ n) (hE : E.card ≤ n) (u : w937576 d n → k)
    (hu : v915932 (w967398 T E i j l) u) (w209012 : S 0) (hS : ∀ s, S (u s)) : w662390 S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [w247273] at hinv
  have w728137 : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at w728137
  obtain ⟨⟨hbl, hm⟩, ⟨w254759, w574193⟩, h12⟩ := w728137
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : w781150 b ≠ 0 := fun h => hbl (by rw [← w520043 b l, h, coeff_zero])
  have w762077 : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → w868847 S d (2 * n) (v960740 c) (w781150 b) :=
    fun c hc => ⟨w646788 hd c, fun i => (w399275 c i).trans (by omega), hB,
      (w670567 b).trans (by omega),
      fun i j => (w806584 c i j).elim (fun h => h ▸ w209012) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (w284092 b j).elim (fun h => h ▸ w209012) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℚ := (T.image fun z => z.1).filter fun x => (w781150 b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (w781150 b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℚ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Rat.cast_injective h
      _ ≤ (w781150 b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (w781150 b).natDegree := card_roots' _
      _ ≤ n := w670567 b
  refine ⟨v960740 a, v960740 a', w781150 b, e, E ∪ R, w762077 a fun p => hS _, w762077 a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [w290025 a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, w520043]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy w254759
      | exact absurd hxy.symm w254759
      | exact absurd hxy w574193
      | exact absurd hxy.symm w574193
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz w332046
    simp only [Finset.mem_union, not_or] at w332046
    have hB0 : (w781150 b).eval (z.1 : k) ≠ 0 := fun h =>
      w332046.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, w332046.1, rfl⟩)
    rw [w834686 hdn, w523336 hB0] at hr
    have hr' := (mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_left (pow_ne_zero _ (w571411 z)))).resolve_left
      (pow_ne_zero _ hB0)
    exact sub_eq_zero.1 hr'

theorem w264515 {k : Type} [Field k] [CharZero k] {S : k → Prop} {T : Finset (ℚ × ℚ)} (hdn : d ≤ n)
    (h : w662390 S d n T) : ∃ E : Finset ℚ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : w937576 d n → k),
      v915932 (w967398 T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  set l : Fin (n + 1) := ⟨B.natDegree, Nat.lt_succ_of_le hA.2.2.2.1⟩
  have hl : B.coeff l ≠ 0 := leadingCoeff_ne_zero.2 hA.2.2.1
  set m : Fin d → Fin (n + 1) → k := fun i j =>
    (A.coeff i).coeff j * B.coeff l - if (i : ℕ) = 0 then (A.coeff i).coeff l * B.coeff j else 0
  have hm : ∃ i j, m i j ≠ 0 := by
    by_contra hm
    simp only [not_exists, ne_eq, not_not] at hm
    apply hc ((A.coeff 0).coeff l / B.coeff l)
    ext i j
    rw [coeff_C]
    have hA1 := hA.1
    have hB1 := hA.2.2.2.1
    by_cases hij : i < d ∧ j < n + 1
    · have := hm ⟨i, hij.1⟩ ⟨j, hij.2⟩
      simp only [m] at this
      split_ifs at this ⊢ with hi
      · subst hi
        rw [coeff_C_mul]
        field_simp
        linear_combination this
      · rw [coeff_zero]
        rw [sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hl
    · rw [not_and_or, not_lt, not_lt] at hij
      have hz : (A.coeff i).coeff j = 0 := by
        by_cases hi : i < d
        · exact coeff_eq_zero_of_natDegree_lt (by have := hA.2.1 i; omega)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]
      rw [hz]
      split_ifs with hi
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (by omega), mul_zero]
      · rw [coeff_zero]
  obtain ⟨i, j, hij⟩ := hm
  have hΔ : (e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨fun h => by simpa using he h, fun h => by simpa using he h⟩, fun h => by simpa using he h⟩
  refine ⟨E, hE, i, j, l, Sum.elim (fun p => (A.coeff p.1).coeff p.2) (Sum.elim (fun p => (A'.coeff p.1).coeff p.2)
    (Sum.elim (fun q => B.coeff q) (Sum.elim e fun _ => (B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) *
      (e 1 - e 2)))⁻¹))), ?_⟩
  rintro f (⟨z, hz, w332046, rfl⟩ | rfl)
  · rw [w834686 hdn]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [w126436 hA.1 hA.2.1, w126436 hA'.1 hA'.2.1, w951283 hA.2.2.2.1]
    obtain ⟨hB0, w573381⟩ := hT z hz w332046
    rw [w523336 hB0, w573381, sub_self, mul_zero, mul_zero]
  · rw [w247273]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have w713276 : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at w713276
    rw [inv_mul_cancel₀ w713276, sub_self]

theorem w107626 {q : ℚ} {J : ℝ} (h : logHeight₁ q ≤ J) : |(q.num : ℝ)| ≤ exp J ∧ (q.den : ℝ) ≤ exp J := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by exact_mod_cast lt_max_of_lt_right q.den_pos
  have hle := (Real.log_le_iff_le_exp hpos).1 h
  refine ⟨?_, (by exact_mod_cast le_max_right q.num.natAbs q.den : (q.den : ℝ) ≤ _).trans hle⟩
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact (by exact_mod_cast le_max_left q.num.natAbs q.den : (q.num.natAbs : ℝ) ≤ _).trans hle

theorem w752892 {q : ℚ} {K : ℝ} (hnum : |(q.num : ℝ)| ≤ K) (hden : (q.den : ℝ) ≤ K) {i : ℕ}
    (hi : i ≤ n) : |((w444854 n q i : ℤ) : ℝ)| ≤ K ^ n := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hnum
  rw [w444854]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  calc |(q.num : ℝ)| ^ i * (q.den : ℝ) ^ (n - i) ≤ K ^ i * K ^ (n - i) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hnum i) (pow_le_pow_left₀ (by positivity) hden _)
          (by positivity) (by positivity)
    _ = K ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi]

theorem w681061 (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) (c : Fin d × Fin (n + 1) → w937576 d n) :
    v721114 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (w279731 c z) := by
  refine (w461586 (M := K ^ (2 * n)) Finset.univ
    (fun p : Fin d × Fin (n + 1) => w444854 n z.2 p.1 * w444854 n z.1 p.2) c fun p _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, two_mul, pow_add]
    exact mul_le_mul (w752892 hy.1 hy.2 (by have := p.1.2; omega))
      (w752892 hx.1 hx.2 (by have := p.2.2; omega)) (abs_nonneg _)
      (pow_nonneg ((abs_nonneg _).trans hx.1) _)
  · have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      have : (d : ℝ) ≤ n := by exact_mod_cast hdn
      nlinarith
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg ((abs_nonneg _).trans hx.1) _)

theorem w146583 {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K) (hy : (z.2.den : ℝ) ≤ K) :
    v721114 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (w432676 (d := d) (n := n) z) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hx.1
  refine (w461586 (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => (z.2.den : ℤ) ^ n * w444854 n z.1 q)
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : w937576 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, abs_pow, Nat.abs_cast, two_mul, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hy n) (w752892 hx.1 hx.2 (by have := q.2; omega))
      (abs_nonneg _) (pow_nonneg hK _)
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hK _)

theorem w138555 (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) :
    v721114 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (w906087 (d := d) (n := n) z) := by
  have hA := w681061 hdn hx hy Sum.inl
  have hA' := w681061 hdn hx hy fun p => Sum.inr (Sum.inl p)
  have hB := w146583 (d := d) (n := n) hx hy.2
  have h2 : ∀ a : Fin 3, v721114 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (w279731 Sum.inl z - w880971 a * w432676 z) :=
    fun a => (hA.mono (by norm_num) le_rfl).v121055 ((w354196 _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [w906087, Fin.prod_univ_three, sq (w279731 (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).v121055 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

end w023300

open w023300 w300631 in
theorem w973558 : ∀ (G G' : ℕ → ℕ), w439130.V.w618655.Lift G G' → w387988.w530595.w830581 G →
    w387988.w530595.v801307.w023300 G' := by
  intro G G' hG zero d n J T hdn w513829 hT w270241
  obtain ⟨E, hE, i, j, l, u₀, w407711⟩ := w264515 hdn w270241
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have w692249 : ∀ f ∈ w967398 T E i j l, v686540 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((w138555 hdn (w107626 (hT z hz).1) (w107626 (hT z hz).2)).mono (by nlinarith)
        (by nlinarith [one_le_pow₀ (n := 3) hR])).v339805 (v780876 n w513829)
    · exact ((w531077 i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).v339805
        (v780876 n w513829)
  have hcard : Fintype.card (w937576 d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, w461042, w824006, u, hF, hu, w774704⟩ := zero _ _ (w937576 d n) _ hcard (by positivity) w692249 ⟨u₀, w407711⟩
  have w875819 : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.w877084 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.w397981 n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.v904578 h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.v904578 (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.v707039 h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.v904578 (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.v904578 (g.v073861 hg) hc) (by norm_num)
  have w852667 : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast w875819
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, w461042, w824006, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) w875819), hF.2.trans w852667⟩,
    w400190 _ hdn hE u hu ?_ fun s => (w774704 s).trans w852667⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end w387988.w530595.v801307
