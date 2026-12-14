import P.M72766

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w011400

open w439130.w705092.w151119 w439130.w705092.w151119.w438592.v100749.w148073
  w439130.w705092.w151119.w438592.v100749.w992890

variable {R : Type} [CommRing R]

private lemma w752861 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma w059388 {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma w709771 {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, w752861]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


private lemma w207072 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma w027697 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma w360884 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : w042895 R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have w472461 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := w059388 (w027697 hP) (n + 1)
    have h2 := w709771 (w207072 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) w472461)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def w497930 (X : Fin 3 → D⸨X⸩) (E : ℕ → w042895 D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma w130691 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → w042895 D)
    (n : ℕ) : w497930 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [w497930, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma w365055 {δ : ℕ} {G : w042895 D} {X : Fin 3 → D⸨X⸩} (hP : w747219 δ G X)
    {E : ℕ → w042895 D} (hE : w619216 δ X E) (n m : ℕ) :
    (w497930 X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [w497930, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [w360884 hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma w476835 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → w042895 D} (hE : w619216 δ X E) (n : ℕ) :
    w497930 X E n * X 2 ^ (n + 1) ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : w497930 X E n * X 2 ^ (n + 1) = w := by
    rw [w497930, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw


lemma w138564 {P : w042895 R} {M : ℕ}
    (h : ∀ i k, M < i + k → w570966 P i k = 0) : (v089293 M P).IsHomogeneous M := by
  intro d hd
  have hd' := mem_support_iff.mpr hd
  obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
  have w149503 := Finset.mem_singleton.mp (support_monomial_subset hdm)
  rw [w149503] at hd
  rw [v009897] at hd
  have hle : m 0 + m 2 ≤ M := by
    by_contra hlt
    exact hd (h _ _ (by omega))
  rw [w149503]
  have := w676272 (D := M) hle
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact this

lemma w274167 (t : Fin 3 →₀ ℕ) (a : R) (i k : ℕ) :
    w570966 (monomial t a) i k = if t 0 = i ∧ t 2 = k then a else 0 := by
  rw [w299100, w377135, coeff_monomial]
  by_cases h : t 0 = i ∧ t 2 = k
  · rw [if_pos, if_pos h]
    rw [h.1, h.2]
  · rw [if_neg, if_neg h]
    intro he
    apply h
    have h0 := DFunLike.congr_fun he 0
    have h2 := DFunLike.congr_fun he 2
    simp at h0 h2
    exact ⟨h0, h2⟩

def w089507 (L : ℕ) (F : w042895 R) : w042895 R :=
  ∑ m ∈ F.support.filter (fun m => L ≤ m 0), monomial (m - Finsupp.single 0 L) (F.coeff m)

lemma w991636 (L : ℕ) (F : w042895 R) (i k : ℕ) :
    w570966 (w089507 L F) i k = w570966 F (i + L) k := by
  rw [w089507, w338187]
  simp only [w274167, Finsupp.tsub_apply, Finsupp.single_apply]
  rw [Finset.sum_filter, w570966, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, tsub_zero]
  by_cases h1 : L ≤ m 0 <;> by_cases h2 : m 2 = k <;> by_cases h3 : m 0 = i + L <;> simp [h1, h2, h3] <;> omega

def w130215 (L : ℕ) (F : w042895 R) : w042895 R := F - MvPolynomial.X 0 ^ L * w089507 L F

lemma w607898 (L : ℕ) (F : w042895 R) (i k : ℕ) :
    w570966 (w130215 L F) i k = if i < L then w570966 F i k else 0 := by
  rw [w130215, w963459, w717074, w991636]
  by_cases h : i < L
  · rw [if_neg (by omega), if_pos h, sub_zero]
  · rw [if_pos (by omega), if_neg h, Nat.sub_add_cancel (by omega), sub_self]

lemma w637067 {F : w042895 R} {δ : ℕ} (hF : degreeOf 2 F < δ) {i k : ℕ} (hk : δ ≤ k) :
    w570966 F i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, -, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := monomial_le_degreeOf 2 hm
  omega

theorem w114030 (hB : w226772) (hK : v983226) {δ : ℕ} {G : w042895 D}
    {X : Fin 3 → D⸨X⸩} (hP : w747219 δ G X) {E : ℕ → w042895 D} (hE : w619216 δ X E) (c : ℕ →₀ D)
    (h0 : (c.sum fun n a => a • w755467 δ E n) = 0) :
    ∃ y ∈ v110816 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  have hδ := w665194 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  set L := c.support.sup id + δ + 1 with hL
  have w452441 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * w497930 X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have w143720 : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← w130691 hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := w452441 n hn; omega, pow_add]
    ring
  have w292249 : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, w752861, HahnSeries.coeff_single_mul, sub_zero,
      w365055 hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  have w080721 : ∀ i, X i ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have w937041 : W * X 2 ^ L ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := by
    rw [hW, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := w452441 n hn; omega, pow_add,
      ← mul_assoc (w497930 X E n)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
      (w476835 hs hE n) (Subalgebra.pow_mem _ (w080721 2) _))
  have w591794 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : w042895 D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (w597388 (hE n).1 _)
  have w586070 : ∀ i k, i < L → L < i + k → w570966 F i k = 0 := by
    intro i k hi hik
    by_cases hk : δ ≤ k
    · exact w637067 w591794 hk
    have hmem : (⟨k, L - i⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (w140197 δ).symm ⟨_, hmem⟩
    have hι : w140197 δ ι = ⟨_, hmem⟩ := by simp [ι]
    have w107972 := congrFun h0 ι
    rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at w107972
    have w005394 : (w140197 δ ι).1.2 ≤ L := by rw [hι]; dsimp only; omega
    have key : w570966 F (L - (w140197 δ ι).1.2) (w140197 δ ι).1.1 =
        ∑ n ∈ c.support, (c n • w755467 δ E n) ι := by
      rw [hF, w338187]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := w452441 n hn
      rw [w680697, w717074, Pi.smul_apply, smul_eq_mul, w755467]
      congr 1
      by_cases hjn : (w140197 δ ι).1.2 ≤ n + 1
      · rw [if_pos (by omega), if_pos hjn]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hjn]
    rw [w107972, hι] at key
    simpa [show L - (L - i) = i by omega] using key
  set a := aeval X (w089507 L F) with ha
  have haS : a ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := ⟨w089507 L F, rfl⟩
  set B := v089293 L (w130215 L F) with w332491
  have w669504 : B.IsHomogeneous L := by
    apply w138564
    intro i k hik
    rw [w607898]
    split_ifs with hi
    · exact w586070 i k hi hik
    · rfl
  refine ⟨W - a, ?_, ?_⟩
  · have hyL : (W - a) * X 0 ^ L = aeval X B := by
      rw [w332491, w631035 h1, w130215, sub_mul, w143720, ha, map_sub, map_mul, map_pow, aeval_X]
      ring
    have hyz : (W - a) * X 2 ^ L ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := by
      rw [sub_mul]
      exact Subalgebra.sub_mem _ w937041 (Subalgebra.mul_mem _ haS (Subalgebra.pow_mem _ (w080721 2) _))
    obtain ⟨P, hP0⟩ := hyz
    have w418994 : aeval X P = (W - a) * X 2 ^ L := hP0
    obtain ⟨P0, w835948, w632328⟩ := w453894 hP hδ P
    obtain ⟨w828684, w307765, w170704, w446361⟩ := w927336 hP hδ
      (w669504.mul (isHomogeneous_X_pow (2 : Fin 3) L))
    have hdiff : aeval X (MvPolynomial.X 0 ^ L * P0 - w828684) = 0 := by
      rw [map_sub, map_mul, map_pow, aeval_X, w632328, w418994, w446361, map_mul, map_pow, aeval_X, ← hyL]
      ring
    have w795580 : degreeOf 2 (MvPolynomial.X 0 ^ L * P0 - w828684) < δ :=
      lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (w597388 w835948 _) w170704)
    have w942914 : (v089293 L P0).IsHomogeneous L := by
      apply w138564
      intro i k hik
      have := w913406 hK hP w795580 hdiff (i + L) k
      rw [w963459, w717074, if_pos (by omega), Nat.add_sub_cancel,
        w426673 w307765 (by omega), sub_zero] at this
      exact this
    have hreg : v024771 X (W - a) :=
      (w438592.v100749.w171993.v063466 (by rw [hs]; simp) (by rw [h1]; simp)
        (hz 0 le_rfl) _).mpr ⟨⟨L, B, w669504, hyL⟩, ⟨L, v089293 L P0, w942914,
          by rw [w631035 h1, w632328, w418994]⟩⟩
    exact (((hB δ D G hP.1).2 _ X ρ hρ).1 _).mpr hreg
  · intro n
    rw [HahnSeries.coeff_sub, w292249]
    have hneg : HahnSeries.coeff a (-((n + 1 : ℕ) : ℤ)) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (w709771 (w207072 hP) _)
      exact_mod_cast (by omega : (-((n + 1 : ℕ) : ℤ)) < 0)
    rw [hneg, sub_zero]

theorem w114246 (hB : w226772) (hK : v983226) {δ : ℕ} {G : w042895 D}
    {X : Fin 3 → D⸨X⸩} (hP : w747219 δ G X) {E : ℕ → w042895 D} (hE : w619216 δ X E) (c : ℕ →₀ D) :
    (c.sum fun n a => a • w755467 δ E n) = 0 ↔
      ∃ y ∈ v110816 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n :=
  ⟨w114030 hB hK hP hE c,
    fun ⟨_, hy, hc⟩ => w430918 hB hK hP hE c hy hc⟩

end Domain

end w439130.w705092.w151119.w438592.v100749.w011400
