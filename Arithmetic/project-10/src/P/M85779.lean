import P.M43338

noncomputable section
namespace w439130.D
open NumberField Polynomial

section w154418
variable {F : Type} [Field F] [NumberField F]

theorem w315641 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem w782200 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem w537019 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem w643845 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem w882271 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem w351187 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

def w154556 (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem w179942 (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ w154556 p :=
  Finset.sum_nonneg fun _ _ => w315641 _

theorem w708981 (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)} (hs : p.support ⊆ s) :
    w154556 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold w154556
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, w782200]

theorem w312155 (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ w154556 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => w315641 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, w782200]
    exact w179942 p

theorem w309398 : w154556 (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [w154556]

theorem w056548 (m : Fin 2 →₀ ℕ) (c : 𝓞 F) : w154556 (MvPolynomial.monomial m c) = house (c : F) := by
  rw [w708981 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem w744816 : w154556 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, w056548]
  exact w537019

theorem w230402 (p q : MvPolynomial (Fin 2) (𝓞 F)) : w154556 (p + q) ≤ w154556 p + w154556 q := by
  rw [w708981 (p + q) MvPolynomial.support_add,
    w708981 p Finset.subset_union_left, w708981 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact w643845 _ _

theorem w233906 (p : MvPolynomial (Fin 2) (𝓞 F)) : w154556 (-p) = w154556 p := by
  unfold w154556
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, w351187]

theorem w628417 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    w154556 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w154556 (f i) :=
  Finset.le_sum_of_subadditive w154556 w309398.le w230402 s f

theorem w477822 (p q : MvPolynomial (Fin 2) (𝓞 F)) : w154556 (p * q) ≤ w154556 p * w154556 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc w154556 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, w154556 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        w628417 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F) : F) := by
        refine Finset.sum_le_sum fun a _ => (w628417 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [w056548]
        exact w882271 _ _
    _ = w154556 p * w154556 q := by
        unfold w154556
        rw [Finset.sum_mul_sum]

theorem w517848 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    w154556 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w154556 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w744816
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (w477822 _ _).trans (mul_le_mul_of_nonneg_left ih (w179942 _))

theorem w134720 (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) : w154556 (u • p) ≤ w154556 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, w233906])

end w154418

section w406757
variable {F : Type} [Field F] [NumberField F]

theorem w445458 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i j, w154556 (M i j) ≤ B)
    (k : ℕ) (i j : n) : w154556 ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact w744816
    · rw [w309398]
      exact zero_le_one
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hc : 0 ≤ (Fintype.card n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
    calc w154556 (∑ l, (M ^ k) i l * M l j) ≤ ∑ l, w154556 ((M ^ k) i l * M l j) := w628417 _ _
      _ ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B := Finset.sum_le_sum fun l _ =>
          (w477822 _ _).trans (mul_le_mul (ih i l) (hB l j) (w179942 _) (pow_nonneg hc _))
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

theorem w127875 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB : ∀ i j, w154556 (M i j) ≤ B) :
    w154556 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc w154556 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, w154556 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := w628417 _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (w134720 _ _).trans ?_
        refine (w517848 _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => w179942 _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem w239543 (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (hG : G.Monic)
    (p : (MvPolynomial (Fin 2) (𝓞 F))[X]) (i : Fin (AdjoinRoot.powerBasis' hG).dim) :
    (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G p) i = (p %ₘ G).coeff i := by
  show (AdjoinRoot.powerBasisAux' hG).repr (AdjoinRoot.mk G p) i = _
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG (AdjoinRoot.mk G p) i).trans
    (by rw [AdjoinRoot.modByMonicHom_mk])

theorem w366557 (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (hG : G.Monic) {k i : ℕ}
    (hk : k ≤ G.natDegree) (hi : i < G.natDegree) :
    w154556 ((X ^ k %ₘ G).coeff i) ≤ 1 + ∑ l ∈ Finset.range (G.natDegree + 1), w154556 (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), w154556 (G.coeff l) :=
    Finset.sum_nonneg fun l _ => w179942 _
  have w123109 : w154556 ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · exact w744816
    · rw [w309398]
      exact zero_le_one
  rcases lt_or_eq_of_le hk with hk | hk
  · rw [(Polynomial.modByMonic_eq_self_iff hG).2 (by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have w795580 : (X ^ k - G).degree < G.degree := by
      have h := Polynomial.degree_sub_lt (p := X ^ k) (q := G)
        (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hG.ne_zero, hk])
        (Polynomial.monic_X_pow k).ne_zero
        (by rw [(Polynomial.monic_X_pow k).leadingCoeff, hG.leadingCoeff])
      exact h.trans_eq (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hG.ne_zero, hk])
    have w245098 : X ^ k %ₘ G = X ^ k - G :=
      (Polynomial.div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, w795580⟩).2
    rw [w245098, Polynomial.coeff_sub, sub_eq_add_neg]
    refine (w230402 _ _).trans ?_
    rw [w233906]
    have w498175 : w154556 (G.coeff i) ≤ ∑ l ∈ Finset.range (G.natDegree + 1), w154556 (G.coeff l) :=
      Finset.single_le_sum (f := fun l => w154556 (G.coeff l)) (fun l _ => w179942 _)
        (Finset.mem_range.2 (by omega))
    linarith

theorem w664715 (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (hG : G.Monic)
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    w154556 (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), w154556 (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  have hi : (i : ℕ) < G.natDegree := i.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow, w239543]
  exact w366557 G hG hj hi

end w406757

section Size

theorem w977590.w145695 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w977590 a N G) (i : ℕ) : (G.coeff i).totalDegree ≤ a * N := by
  by_cases hi : i ≤ N
  · exact ((hG.hom i hi).totalDegree_le).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

variable {F : Type} [Field F] [NumberField F]

theorem w894566 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  have h : p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) (by
      intro m hm
      have h1 := (MvPolynomial.le_totalDegree hm).trans hp
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      omega) (by
      intro m _ m' _ h
      obtain ⟨h0, h1⟩ := Prod.mk.inj h
      ext i
      fin_cases i
      exacts [h0, h1])
  rw [Finset.card_product, Finset.card_range, sq] at *
  exact h

theorem w267072 {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left 1 x))).1 h)

theorem w772017 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ} (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    w154556 p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  unfold w154556
  calc ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F) ≤ ∑ _m ∈ p.support, Real.exp L :=
        Finset.sum_le_sum fun m _ => w267072 (hL m)
    _ = p.support.card * Real.exp L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast w894566 p hp)
        (Real.exp_pos L).le

end Size

theorem w992421 (N : ℕ) {s E B : ℝ} (hs : 1 ≤ s) (hE : 1 ≤ E) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * (s * E)) :
    ∑ k ∈ Finset.range (N + 1), s * E * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s * E) ^ (N + 1) := by
  have w036893 : 1 ≤ s * E := one_le_mul_of_one_le_of_one_le hs hE
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc1 : (1 : ℝ) ≤ (N + 1) * (N + 2) := by nlinarith
  have w094685 : 1 ≤ (N + 1) * (N + 2) * s * E := by
    rw [show ((N : ℝ) + 1) * (N + 2) * s * E = ((N + 1) * (N + 2)) * (s * E) by ring]
    exact one_le_mul_of_one_le_of_one_le hc1 w036893
  have hNB : N * B ≤ (N + 1) * (N + 2) * s * E := by
    have h1 : N * B ≤ N * (1 + (N + 1) * (s * E)) := mul_le_mul_of_nonneg_left hB hN
    have h2 : 2 * ((N : ℝ) + 1) * 1 ≤ 2 * ((N : ℝ) + 1) * (s * E) :=
      mul_le_mul_of_nonneg_left w036893 (by linarith)
    nlinarith
  have w220495 : ∀ k ∈ Finset.range (N + 1),
      s * E * (N * B) ^ k ≤ s * E * ((N + 1) * (N + 2) * s * E) ^ N := by
    intro k hk
    have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc (N * B) ^ k ≤ ((N + 1) * (N + 2) * s * E) ^ k := pow_le_pow_left₀ (mul_nonneg hN hB0) hNB k
      _ ≤ _ := pow_le_pow_right₀ w094685 hk'
  calc _ ≤ ∑ _k ∈ Finset.range (N + 1), s * E * ((N + 1) * (N + 2) * s * E) ^ N := Finset.sum_le_sum w220495
    _ = (N + 1) * (s * E) * ((N + 1) * (N + 2) * s * E) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s * E) * ((N + 1) * (N + 2) * s * E) ^ N := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
        nlinarith
    _ = _ := by ring

theorem w228725 {x L : ℝ} (K e : ℕ) (hK : 1 ≤ K) (hL : 0 ≤ L) (hx : x ≤ K * Real.exp L ^ e) :
    Real.log (max 1 x) ≤ ((K + e : ℕ) : ℝ) * (1 + L) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ K * Real.exp L ^ e := max_le (one_le_mul_of_one_le_of_one_le hK1 hE) hx
  have h2 : Real.log (max 1 x) ≤ Real.log K + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (K * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log K + e * L := by
          rw [Real.log_mul (lt_of_lt_of_le one_pos hK1).ne' (by positivity), Real.log_pow, Real.log_exp]
  have h3 : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hK1)
  have h4 : 0 ≤ (K : ℝ) * L := mul_nonneg (Nat.cast_nonneg K) hL
  have h5 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  push_cast
  nlinarith

def w579948 (a N _d : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

theorem w699479 : w452964 w579948 := by
  intro a N d F _ _ _ G H L hL hG hHN w403624 w932139 hHL m
  have w723505 : G.Monic := hG.monic
  have w495959 : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have w400209 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have w568790 : ∀ k, w154556 (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    w772017 _ (hG.w145695 k) (w932139 k)
  have w069535 : ∀ k, w154556 (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    w772017 _ (w403624 k) (hHL k)
  obtain ⟨B, w332491⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), w154556 (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [w332491]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => w179942 _)
  have w896707 : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => w568790 k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [w332491]
    linarith
  have hM : ∀ i j, w154556
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' w723505).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [w332491, ← w495959]
    exact w664715 G w723505 i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' w723505).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, w495959]
  have hP : ∀ i j, w154556
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' w723505).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (w628417 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (w477822 _ _).trans (mul_le_mul (w069535 k) ?_ (w179942 _) (by positivity))
    have h := w445458 _ hB0 hM k i j
    rwa [hcard] at h
  have w557112 : w154556 (w818123 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := w127875 _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := w992421 N hs1 w400209 hB0 w896707
  have hK : 1 ≤ N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) :=
    Nat.succ_le_of_lt (by positivity)
  refine w228725 _ (N * (N + 1)) hK hL ?_
  calc house (((w818123 G H).coeff m : 𝓞 F) : F) ≤ w154556 (w818123 G H) := w312155 _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := w557112
    _ ≤ N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        congr 1
        norm_cast

end w439130.D
