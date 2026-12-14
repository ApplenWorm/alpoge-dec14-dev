import P.M18619

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w903466

namespace w349613

private theorem w564941 {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem w737153 (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem w052252 {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((w737153 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((w737153 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← w564941 (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem w663169 (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have w549568 : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    w549568, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem w640441 (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (w055743 : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have w098123 : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := w052252 ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, w055743])
    rw [w663169 a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero w098123
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]

private theorem w099020 {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem w364023 (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : v166225}

private theorem w493190 (y : A.M.F) (s : ℝ) : 0 ≤ w322504.w553964 (y.step s) ∧
    w322504.w553964 (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (w322504.w367611.monotone le_top).trans_eq ?_⟩
  rw [w322504.w038050, A.v296260]
  simp

private theorem w824543 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    w322504.w553964 (y.step ((R : ℝ) - j)) :=
  fun _ _ h => w322504.w367611.monotone (y.anti (by gcongr))

private theorem w061048 {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) :
    w225675 y.w219048 ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (w322504.w553964 (y.step ((R : ℝ) - j))) (w322504.w553964 (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), w322504.w553964 (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.w499633
  have norm := hy.w803044
  rw [A.v296260] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * w322504.w553964 (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * w322504.w553964 (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), w322504.w553964 (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [w560912.w643623 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.v296260),
      w099020 (w824543 y R),
    coeff, ← mean, norm]
  ring

end w349613

open w349613 in
theorem w900846 : w349613 := by
  intro A y z R' R hy hz
  have my := hy.w499633
  have w646542 := hz.w499633
  rw [A.v296260, mul_one] at my w646542
  have w511153 := w640441 (fun j => w322504.w553964 (y.step ((R' : ℝ) - j)))
      (fun i => w322504.w553964 (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (w493190 y _).1) (fun j => (w493190 y _).2)
        (fun i => (w493190 z _).1)
    (fun i => (w493190 z _).2) (w603083 y.w219048) (w603083 z.w219048) (w061048 hy)
        (w061048 hz)
  simp only [w364023, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← w646542] at w511153
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [w511153]

end w439130.w906888.w682013.v992012

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 NumberField

private abbrev v900797 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem w927279 {R : Type} [CommRing R] (a b : R) : v900797 (a * b) =
    v900797 a * v900797 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem w789710 {R : Type} [CommRing R] (a b : R) : v900797 (a + b) =
    v900797 a + v900797 b := by
  ext i j
  simp

private theorem w296820 (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.v129527)
    {S S' : (A.v132842 ℓ).T.tov747052.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem w314277 (A : v166225) (ℓ : Nat.Primes) (c : A.v129527) (U : A.M.Sub Unit) :
    A.B.op ℓ (v900797 c) (A.B.w199037 ℓ U) ≤ A.B.w199037 ℓ U := by
  refine (A.B.w432884 ℓ _ U).trans ((A.B.w199037 ℓ).mono ?_)
  have e : v341367 (v900797 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (v747052.Sub.w605169 _ _ U).trans (v747052.Sub.v117787 U).le

private theorem w596997 (A : v166225) (ℓ : Nat.Primes) : A.B.w199037 ℓ (⊤ : A.M.Sub Unit) =
    (A.v132842 ℓ).T.o := by
  rw [A.B.w922226]
  exact (A.v132842 ℓ).w557385

private theorem w347604 (A : v166225) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.w199037 ℓ U ≤
    (A.v132842 ℓ).T.o := by
  rw [← w596997 A ℓ]
  exact (A.B.w199037 ℓ).mono le_top

private theorem w741439 (A : v166225) (ℓ : Nat.Primes) (c : A.v129527) :
    A.B.op ℓ (v900797 c) (A.v132842 ℓ).T.o ≤ (A.v132842 ℓ).T.o := by
  rw [← w596997 A ℓ]
  exact w314277 A ℓ c ⊤

private theorem w397399 (A : v166225) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (v900797 (m : A.v129527)) (A.B.w199037 ℓ U) = A.B.w199037 ℓ U := by
  have e : v900797 (m : A.v129527) = w837720 A.v129527 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.w199037 ℓ U ∈ (A.v132842 ℓ).T.C Unit := (A.B.w087250 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have w573381 : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.w687794, A.B.w282760 ℓ _ hC _ hm0, w573381, Nat.cast_zero]
  exact v556251.w033000 hC

private theorem w490425 (A : v166225) (ℓ : Nat.Primes) (c : A.v129527) {S : (A.v132842 ℓ).T.tov747052.Sub Unit}
    (h : S ≤ (A.v132842 ℓ).T.o) : A.B.op ℓ (v900797 c) S ≤ A.B.op ℓ (v900797 c) (A.v132842 ℓ).T.o :=
  w296820 A ℓ _ h

private theorem w827069 (A : v166225) (ℓ : Nat.Primes) (α β : A.v129527) (hαβ : w692859 ℓ α β)
    (Y Z : (A.v132842 ℓ).T.tov747052.Sub Unit) (hY : A.B.op ℓ (v900797 α) (A.v132842 ℓ).T.o ≤ Y)
    (w512847 : A.B.op ℓ (v900797 β) (A.v132842 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.w199037 ℓ U ≤ (A.B.w199037 ℓ U ⊓ Y) ⊔ (A.B.w199037 ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.v129527) (W : (A.v132842 ℓ).T.tov747052.Sub Unit), A.B.op ℓ (v900797 c) (A.v132842 ℓ).T.o ≤ W →
      A.B.op ℓ (v900797 (d * c)) (A.B.w199037 ℓ U) ≤ A.B.w199037 ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (w314277 A ℓ _ U) ?_
    rw [mul_comm, w927279, A.B.op_mul]
    exact (w490425 A ℓ c ((w314277 A ℓ d U).trans (w347604 A ℓ U))).trans hW
  calc A.B.w199037 ℓ U = A.B.op ℓ (v900797 (m : A.v129527)) (A.B.w199037 ℓ U) := (w397399 A ℓ m hm U).symm
    _ = A.B.op ℓ (v900797 (x * α) + v900797 (y * β)) (A.B.w199037 ℓ U) := by rw [← w789710, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z w512847))

private theorem w644560 (A : v166225) (ℓ : Nat.Primes) (α β : A.v129527) (hαβ : w692859 ℓ α β)
    (Y Z : (A.v132842 ℓ).T.tov747052.Sub Unit) (hY : A.B.op ℓ (v900797 α) (A.v132842 ℓ).T.o ≤ Y)
    (w512847 : A.B.op ℓ (v900797 β) (A.v132842 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) Y + (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) Z =
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (Y ⊓ Z) := by
  have w391512 := (A.v132842 ℓ).T.w680505 (A := A.B.w199037 ℓ U) (B := A.B.w199037 ℓ U)
      (a := A.B.w199037 ℓ U ⊓ Y)
    (b := A.B.w199037 ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.v132842 ℓ).T.w961613, (A.v132842 ℓ).T.w961613, sup_idem, inf_idem,
    (A.v132842 ℓ).T.w644840 (w827069 A ℓ α β hαβ Y Z hY w512847 U), zero_add] at w391512
  rw [w391512, ← (A.v132842 ℓ).T.w961613 (A.B.w199037 ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem w238852 {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : w692859 ℓ a b)
    (hc : w692859 ℓ a c) : w692859 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem w809473 {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : w692859 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem w022926 : w506853 := by
  intro A ℓ k a Y X U w734129 hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (Y v) =
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (s.inf Y) ∧ A.B.op ℓ (v900797 (∏ v ∈ s, a v)) (A.v132842 ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.v132842 ℓ).T.w644840 le_top], le_top⟩
    | insert v s w573381 ih =>
      have hcop : w692859 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => w238852 ℓ) (w809473 ℓ _)
          fun w hw => w734129 (fun e => w573381 (e ▸ hw))
      rw [Finset.sum_insert w573381, Finset.inf_insert, Finset.prod_insert w573381, ih.1]
      refine ⟨w644560 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [w927279, A.B.op_mul]
        exact (w296820 A ℓ _ (w741439 A ℓ _)).trans (hY v).1
      · rw [mul_comm, w927279, A.B.op_mul]
        exact (w296820 A ℓ _ (w741439 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.v132842 ℓ).T.w895721 _ (Finset.le_inf fun v _ => (hY v).2)

end w439130.w906888.w682013.v992012

end

end

noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961

namespace w488477

def w661471 {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem w267981 {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * w904492.w271316 α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, w904492.w271316, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end w488477

open w488477 in
theorem w599210 : w488477 := by
  intro R _ s Q e
  refine ⟨w661471 s Q e, ?_, ?_⟩
  · ext i k
    rw [w267981]
    simp only [w661471, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have w713276 : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right w713276, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have w713276 : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right w713276]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [w661471, ite_eq_left h]⟩
    · exact Or.inl (by simp only [w661471, ite_eq_right h])

end w439130.w906888.w682013.v992012

end
