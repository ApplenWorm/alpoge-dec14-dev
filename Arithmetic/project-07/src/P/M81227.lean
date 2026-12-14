module
public import P.M15303
public import P.M73496
public import P.M49920

public section

noncomputable section
namespace w387988.w530595
open NumberField Height Real Module Polynomial w439130.V.w618655 w439130.w290523.w451509.v686540

namespace w300631

abbrev w937576 (d n : ℕ) : Type :=
  (Fin d × Fin (n + 1)) ⊕ (Fin d × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Fin 3 ⊕ Unit

variable {d n : ℕ}

def v645221 (c : Fin d × Fin (n + 1) → w937576 d n) (z : Fin 2 → ℤ) : MvPolynomial (w937576 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) * MvPolynomial.X (c p)

def w600736 (j : Fin (n + 1)) : MvPolynomial (w937576 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))

def v388482 (x : ℤ) : MvPolynomial (w937576 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (x ^ (j : ℕ)) * w600736 j

def v485831 (a : Fin 3) : MvPolynomial (w937576 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def v748800 (z : Fin 2 → ℤ) : MvPolynomial (w937576 d n) ℤ :=
  v645221 (fun p => Sum.inr (Sum.inl p)) z ^ 2 * v388482 (z 0) - ∏ a : Fin 3, (v645221 Sum.inl z - v485831 a * v388482 (z 0))

def v015178 (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (w937576 d n) ℤ :=
  MvPolynomial.X (Sum.inl (i, j)) * w600736 l - if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * w600736 j else 0

def inverse (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (w937576 d n) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
    (w600736 l * v015178 i j l * ((v485831 0 - v485831 1) * (v485831 0 - v485831 2) * (v485831 1 - v485831 2))) - 1

def w215121 (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (w937576 d n) ℤ) :=
  {f | (∃ z ∈ T, z 0 ∉ E ∧ f = v748800 z) ∨ f = inverse i j l}

theorem w966788 {Ω : Type} [CommRing Ω] (u : w937576 d n → Ω) (c : Fin d × Fin (n + 1) → w937576 d n)
    (z : Fin 2 → ℤ) : MvPolynomial.aeval u (v645221 c z) =
      ∑ p : Fin d × Fin (n + 1), u (c p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ)) := by
  simp only [v645221, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem w395988 {Ω : Type} [CommRing Ω] (u : w937576 d n → Ω) (x : ℤ) : MvPolynomial.aeval u (v388482 x) =
    ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (x : Ω) ^ (j : ℕ) := by
  simp only [v388482, w600736, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem w760866 {Ω : Type} [CommRing Ω] (u : w937576 d n → Ω) (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (v748800 z) =
      (∑ p : Fin d × Fin (n + 1), u (Sum.inr (Sum.inl p)) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) ^ 2 *
          (∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) -
        ∏ a : Fin 3, ((∑ p : Fin d × Fin (n + 1), u (Sum.inl p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) := by
  simp only [v748800, map_sub, map_mul, map_pow, map_prod, w966788, w395988, v485831, MvPolynomial.aeval_X]

theorem w247273 {Ω : Type} [CommRing Ω] (u : w937576 d n → Ω) (i : Fin d) (j l : Fin (n + 1)) :
    MvPolynomial.aeval u (inverse i j l) = u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
      (u (Sum.inr (Sum.inr (Sum.inl l))) * (u (Sum.inl (i, j)) * u (Sum.inr (Sum.inr (Sum.inl l))) -
        if (i : ℕ) = 0 then u (Sum.inl (i, l)) * u (Sum.inr (Sum.inr (Sum.inl j))) else 0) *
        ((u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))))) - 1 := by
  by_cases hi : (i : ℕ) = 0 <;> simp [inverse, v015178, w600736, v485831, hi]


section w806347
variable {k : Type} [Field k]

def v960740 (a : Fin d × Fin (n + 1) → k) : k[X][X] :=
  ∑ p : Fin d × Fin (n + 1), C (C (a p) * X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)

def w781150 (b : Fin (n + 1) → k) : k[X] := ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ)

theorem w029491 (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((v960740 a).coeff i).coeff j = ∑ p : Fin d × Fin (n + 1), if (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j then a p else 0 := by
  rw [v960740, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h1 : i = (p.1 : ℕ)
  · rw [ite_eq_left h1, coeff_C_mul_X_pow]
    by_cases h2 : j = (p.2 : ℕ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1.symm, coeff_zero]

theorem w988782 (b : Fin (n + 1) → k) (j : ℕ) :
    (w781150 b).coeff j = ∑ q : Fin (n + 1), if (q : ℕ) = j then b q else 0 := by
  rw [w781150, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : j = (q : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem w290025 (a : Fin d × Fin (n + 1) → k) (p : Fin d × Fin (n + 1)) :
    ((v960740 a).coeff p.1).coeff p.2 = a p := by
  rw [w029491, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · simp

theorem w520043 (b : Fin (n + 1) → k) (j : Fin (n + 1)) : (w781150 b).coeff j = b j := by
  rw [w988782, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Fin.ext h)
  · simp

theorem w806584 (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((v960740 a).coeff i).coeff j = 0 ∨ ∃ p, ((v960740 a).coeff i).coeff j = a p := by
  by_cases h : ∃ p : Fin d × Fin (n + 1), (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j
  · obtain ⟨p, rfl, rfl⟩ := h
    exact Or.inr ⟨p, w290025 a p⟩
  · refine Or.inl ?_
    rw [w029491]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => h ⟨q, hq⟩

theorem w284092 (b : Fin (n + 1) → k) (j : ℕ) :
    (w781150 b).coeff j = 0 ∨ ∃ q, (w781150 b).coeff j = b q := by
  by_cases h : j < n + 1
  · exact Or.inr ⟨⟨j, h⟩, w520043 b ⟨j, h⟩⟩
  · refine Or.inl ?_
    rw [w988782]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q : ℕ) = j) => h (hq ▸ q.2)

theorem w646788 (hd : 0 < d) (a : Fin d × Fin (n + 1) → k) : (v960740 a).natDegree < d := by
  have : (v960740 a).natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    ext j
    rw [w029491, coeff_zero]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.1.2; omega
  omega

theorem w399275 (a : Fin d × Fin (n + 1) → k) (i : ℕ) : ((v960740 a).coeff i).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [w029491]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2.2; omega

theorem w670567 (b : Fin (n + 1) → k) : (w781150 b).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [w988782]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2; omega

theorem w881883 (a : Fin d × Fin (n + 1) → k) (x y : k) :
    (v960740 a).evalEval x y = ∑ p : Fin d × Fin (n + 1), a p * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  simp only [v960740, evalEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem w452465 (b : Fin (n + 1) → k) (x : k) :
    (w781150 b).eval x = ∑ j : Fin (n + 1), b j * x ^ (j : ℕ) := by
  simp [w781150, eval_finsetSum]

theorem w126436 {A : k[X][X]} (hA : A.natDegree < d) (hA' : ∀ i, (A.coeff i).natDegree ≤ n) :
    v960740 (fun p : Fin d × Fin (n + 1) => (A.coeff p.1).coeff p.2) = A := by
  ext i j
  by_cases h : i < d ∧ j < n + 1
  · exact w290025 _ (⟨i, h.1⟩, ⟨j, h.2⟩)
  · rw [w029491, Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q.1 : ℕ) = i ∧ (q.2 : ℕ) = j) =>
      h ⟨hq.1 ▸ q.1.2, hq.2 ▸ q.2.2⟩]
    by_cases hi : i < d
    · exact (coeff_eq_zero_of_natDegree_lt (by have := hA' i; omega)).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]

theorem w951283 {B : k[X]} (hB : B.natDegree ≤ n) :
    w781150 (fun j : Fin (n + 1) => B.coeff j) = B := by
  ext j
  by_cases h : j < n + 1
  · exact w520043 _ ⟨j, h⟩
  · rw [w988782, coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_eq_zero fun (q : Fin (n + 1)) _ => ite_eq_right fun hq => h (by have := q.2; omega)

end w806347

theorem w400190 {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ}
    {i : Fin d} {j l : Fin (n + 1)} (hE : E.card ≤ n) (u : w937576 d n → k) (hu : v915932 (w215121 T E i j l) u)
    (w209012 : S 0) (hS : ∀ s, S (u s)) : w662390 S d (2 * n) T := by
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
  set R : Finset ℤ := (T.image fun z => z 0).filter fun x => (w781150 b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (w781150 b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℤ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Int.cast_injective h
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
    have hB0 : (w781150 b).eval (z 0 : k) ≠ 0 := fun h =>
      w332046.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, w332046.1, rfl⟩)
    rw [w760866] at hr
    simp only [v080867, w881883, w452465] at hB0 ⊢
    rw [Fin.prod_univ_three] at hr ⊢
    rw [← sub_eq_zero]
    have w789047 : (∑ q : Fin (n + 1), b q * (z 0 : k) ^ (q : ℕ)) ^ 3 ≠ 0 := pow_ne_zero _ hB0
    rw [← mul_eq_zero_iff_right w789047]
    rw [← hr]
    field_simp
    ring

theorem w692898 {k : Type} [Field k] {A : k[X][X]} (hA : A.natDegree < d)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ n) (x y : k) :
    A.evalEval x y = ∑ p : Fin d × Fin (n + 1), (A.coeff p.1).coeff p.2 * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  conv_lhs => rw [← w126436 hA hA']
  exact w881883 _ x y

theorem v626171 {k : Type} [Field k] {B : k[X]} (hB : B.natDegree ≤ n) (x : k) :
    B.eval x = ∑ q : Fin (n + 1), B.coeff q * x ^ (q : ℕ) := by
  conv_lhs => rw [← w951283 hB]
  exact w452465 _ x

theorem w264515 {k : Type} [Field k] {S : k → Prop} {T : Finset (Fin 2 → ℤ)} (h : w662390 S d n T) :
    ∃ E : Finset ℤ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : w937576 d n → k),
      v915932 (w215121 T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hA.1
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
  · rw [w760866]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← w692898 hA.1 hA.2.1, ← w692898 hA'.1 hA'.2.1, ← v626171 hA.2.2.2.1]
    obtain ⟨hB0, w573381⟩ := hT z hz w332046
    simp only [v080867] at w573381
    rw [Fin.prod_univ_three] at w573381 ⊢
    set x := B.eval (z 0 : k)
    set y := A.evalEval (z 0 : k) (z 1 : k)
    set y' := A'.evalEval (z 0 : k) (z 1 : k)
    have key : y' ^ 2 * x - (y - e 0 * x) * (y - e 1 * x) * (y - e 2 * x) =
        x ^ 3 * ((y' / x) ^ 2 - (y / x - e 0) * (y / x - e 1) * (y / x - e 2)) := by
      field_simp
    rw [key, w573381, sub_self, mul_zero]
  · rw [w247273]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have w713276 : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at w713276
    rw [inv_mul_cancel₀ w713276, sub_self]

def v721114 {σ : Type} (m : ℕ) (r : ℝ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ m ∧ (w661807 P : ℝ) ≤ r

section Small
variable {σ : Type} {m m' : ℕ} {r s : ℝ} {P Q : MvPolynomial σ ℤ}

theorem v721114.mono (h : v721114 m r P) (hm : m ≤ m') (hr : r ≤ s) : v721114 m' s P := ⟨h.1.trans hm, h.2.trans hr⟩

theorem v721114.add (hP : v721114 m r P) (hQ : v721114 m s Q) : v721114 m (r + s) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hP.1 hQ.1),
    (Nat.cast_le.2 (w480501 P Q)).trans (by push_cast; linarith [hP.2, hQ.2])⟩

theorem v721114.v121055 (hP : v721114 m r P) (hQ : v721114 m s Q) : v721114 m (r + s) (P - Q) := by
  have hQ' : v721114 m s (-Q) := ⟨by rw [MvPolynomial.totalDegree_neg]; exact hQ.1, by
    have : w661807 (-Q) = w661807 Q := by simp [w661807]
    rw [this]; exact hQ.2⟩
  rw [sub_eq_add_neg]
  exact hP.add hQ'

theorem v721114.mul (hP : v721114 m r P) (hQ : v721114 m' s Q) : v721114 (m + m') (r * s) (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (Nat.cast_le.2 (w775919 P Q)).trans (by
      push_cast
      exact mul_le_mul hP.2 hQ.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hP.2))⟩

theorem w430936 (c : ℤ) (v : σ) : v721114 1 |(c : ℝ)| (MvPolynomial.C c * MvPolynomial.X v) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]), ?_⟩
  rw [MvPolynomial.C_mul_X_eq_monomial]
  by_cases hc : c = 0
  · simp [w661807, hc]
  · rw [w661807, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

theorem w354196 (v : σ) : v721114 1 1 (MvPolynomial.X v : MvPolynomial σ ℤ) := by
  simpa using w430936 1 v

theorem v721114.v078602 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} {r : ι → ℝ}
    (h : ∀ x ∈ t, v721114 m (r x) (f x)) : v721114 m (∑ x ∈ t, r x) (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [v721114, w661807]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem w461586 {ι : Type} (t : Finset ι) (c : ι → ℤ) (v : ι → σ) {M : ℝ} (hc : ∀ x ∈ t, |(c x : ℝ)| ≤ M) :
    v721114 1 (t.card * M) (∑ x ∈ t, MvPolynomial.C (c x) * MvPolynomial.X (v x)) := by
  refine (v721114.v078602 t fun x _ => w430936 (c x) (v x)).mono le_rfl ?_
  simpa using Finset.sum_le_card_nsmul t _ M hc

theorem v721114.v339805 (h : v721114 m r P) {t : ℝ} (hr : r ≤ exp t) : v686540 m t P := by
  refine ⟨h.1, le_trans (le_of_eq ?_) (h.2.trans hr)⟩
  simp [w661807, Nat.cast_sum]

end Small

theorem w905188 {x y : ℤ} {K : ℝ} (hK : 1 ≤ K) (hx : |(x : ℝ)| ≤ K) (hy : |(y : ℝ)| ≤ K) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : |((x ^ i * y ^ j : ℤ) : ℝ)| ≤ K ^ (2 * n) := by
  push_cast
  rw [abs_mul, abs_pow, abs_pow]
  calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ j ≤ K ^ n * K ^ n :=
        mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hK hi))
          ((pow_le_pow_left₀ (abs_nonneg _) hy j).trans (pow_le_pow_right₀ hK hj)) (by positivity) (by positivity)
    _ = K ^ (2 * n) := by ring

theorem w870739 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K)
    (c : Fin d × Fin (n + 1) → w937576 d n) : v721114 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (v645221 c z) := by
  refine (w461586 Finset.univ (fun p : Fin d × Fin (n + 1) => z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) c
    fun p _ => w905188 (n := n) hK (hz 1) (hz 0) (by have := p.1.2; omega) (by have := p.2.2; omega)).mono le_rfl ?_
  have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    nlinarith
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem w197661 {K : ℝ} (hK : 1 ≤ K) {x : ℤ} (hx : |(x : ℝ)| ≤ K) :
    v721114 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (v388482 (d := d) (n := n) x) := by
  refine (w461586 (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => x ^ (q : ℕ))
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : w937576 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hK (by have := q.2; omega))
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem w952983 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K) :
    v721114 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (v748800 (d := d) (n := n) z) := by
  have hA := w870739 hdn hK hz Sum.inl
  have hA' := w870739 hdn hK hz fun p => Sum.inr (Sum.inl p)
  have hB := w197661 (d := d) (n := n) hK (hz 0)
  have h2 : ∀ a : Fin 3, v721114 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (v645221 Sum.inl z - v485831 a * v388482 (z 0)) :=
    fun a => (hA.mono (by norm_num) le_rfl).v121055 ((w354196 _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [v748800, Fin.prod_univ_three, sq (v645221 (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).v121055 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

theorem w531077 (i : Fin d) (j l : Fin (n + 1)) : v721114 7 17 (inverse i j l) := by
  have w579418 : v721114 2 1 (0 : MvPolynomial (w937576 d n) ℤ) := ⟨by simp, by simp [w661807]⟩
  have w919490 : v721114 2 1 (if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * w600736 j else 0 :
      MvPolynomial (w937576 d n) ℤ) := by
    split_ifs
    · exact ((w354196 _).mul (w354196 _)).mono le_rfl (by norm_num)
    · exact w579418
  have hm : v721114 2 (1 * 1 + 1) (v015178 i j l) := ((w354196 _).mul (w354196 _)).v121055 w919490
  have w328243 : ∀ a b : Fin 3, v721114 1 (1 + 1) (v485831 (d := d) (n := n) a - v485831 b) :=
    fun a b => (w354196 _).v121055 (w354196 _)
  have w313712 : v721114 7 1 (1 : MvPolynomial (w937576 d n) ℤ) := ⟨by simp, by simp [w661807]⟩
  have hb : v721114 1 1 (w600736 (d := d) l) := w354196 _
  have h := (w354196 (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).mul
    ((hb.mul hm).mul (((w328243 0 1).mul (w328243 0 2)).mul (w328243 1 2)))
  exact ((h.mono (by norm_num) le_rfl).v121055 w313712).mono le_rfl (by norm_num)

theorem v780876 (n : ℕ) {J : ℝ} (w513829 : 1 ≤ J) :
    17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp (12 * ((n : ℝ) + 1) * J) := by
  have h1 : (n : ℝ) + 1 ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]
  have h2 : exp J ^ (2 * n) = exp (2 * n * J) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have w911673 : (17 : ℝ) ≤ exp 6 := by
    have := add_one_le_exp (2 : ℝ)
    have h : exp 6 = exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := pow_le_pow_left₀ (by norm_num) this 3
    norm_num at this
    linarith
  have e1 : exp (n : ℝ) ^ 2 * exp (2 * n * J) = exp (2 * n + 2 * n * J) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have e2 : exp (2 * n + 2 * n * J) ^ 3 = exp (3 * (2 * n + 2 * n * J)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc 17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp 6 * (exp (n : ℝ) ^ 2 * exp (2 * n * J)) ^ 3 := by
        rw [h2]
        gcongr
    _ = exp (6 + 3 * (2 * n + 2 * n * J)) := by rw [e1, e2, ← exp_add]
    _ ≤ exp (12 * ((n : ℝ) + 1) * J) := by
        apply exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

end w300631

open w300631 in
theorem w918358 : ∀ (G G' : ℕ → ℕ), w439130.V.w618655.Lift G G' → w830581 G → w023300 G' w662390 := by
  intro G G' hG zero d n J T hdn w513829 hT w270241
  obtain ⟨E, hE, i, j, l, u₀, w407711⟩ := w264515 w270241
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have w692249 : ∀ f ∈ w215121 T E i j l, v686540 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((w952983 hdn hK (hT z hz)).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).v339805
        (v780876 n w513829)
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
    w400190 _ hE u hu ?_ fun s => (w774704 s).trans w852667⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end w387988.w530595
