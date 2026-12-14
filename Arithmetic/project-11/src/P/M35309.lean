import P.M33178

section

noncomputable section

namespace w403962.w820376.w552837
open MvPolynomial
open scoped Matrix

namespace w468889

variable {R : Type} [CommRing R]

def w608015 (G : Polynomial R) : ℕ → Polynomial R
  | 0 => 1
  | m + 1 => Polynomial.X * w608015 G m - Polynomial.C ((w608015 G m).coeff (G.natDegree - 1)) * G

theorem w703369 {A : Type} [CommRing A] (φ : R →+* A) (G : Polynomial R) (y : A)
    (hy : G.eval₂ φ y = 0) (m : ℕ) : (w608015 G m).eval₂ φ y = y ^ m := by
  induction m with
  | zero => simp [w608015]
  | succ m ih =>
    simp [w608015, Polynomial.eval₂_sub, Polynomial.eval₂_mul, ih, hy, pow_succ, mul_comm]

theorem w558026 {G : Polynomial R} (hG : G.Monic) (h0 : 0 < G.natDegree) (m : ℕ) :
    (w608015 G m).natDegree < G.natDegree := by
  induction m with
  | zero => simpa [w608015] using h0
  | succ m ih =>
    have key : ∀ N, G.natDegree - 1 < N → (w608015 G (m + 1)).coeff N = 0 := by
      intro N hN
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      simp only [w608015, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge G.natDegree (N + 1) with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt h]
        ring
      · have hN : N = G.natDegree - 1 := by omega
        have hN1 : N + 1 = G.natDegree := by omega
        rw [hN1, hG.coeff_natDegree, hN]
        ring
    have := (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr key
    omega

theorem w484305 {σ : Type} {X b : ℕ} {G : Polynomial (MvPolynomial σ ℤ)}
    (hG : ∀ k, w759676.v721114 X b (G.coeff k)) (m k : ℕ) :
    ((w608015 G m).coeff k).totalDegree ≤ m * b ∧ w403962.w526300 ((w608015 G m).coeff k) ≤
        (1 + X ^ b) ^ m := by
  induction m generalizing k with
  | zero =>
    rw [w608015, Polynomial.coeff_one]
    split_ifs
    · exact ⟨by simp, by simp [w403962.w775602]⟩
    · exact ⟨by simp, by simp [w403962.w802252]⟩
  | succ m ih =>
    set q := w608015 G m
    have ha : ((Polynomial.X * q).coeff k).totalDegree ≤ m * b ∧
        w403962.w526300 ((Polynomial.X * q).coeff k) ≤ (1 + X ^ b) ^ m := by
      cases k with
      | zero => exact ⟨by simp, by simp [w403962.w802252]⟩
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih k
    have hc := ih (G.natDegree - 1)
    simp only [w608015, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
    · exact ha.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · refine (totalDegree_mul _ _).trans ?_
      have := (hG k).1
      nlinarith [hc.1]
    · rw [sub_eq_add_neg]
      refine (w403962.w187810 _ _).trans ?_
      rw [w403962.w423254]
      refine (Nat.add_le_add ha.2 ((w403962.w748342 _ _).trans
          (Nat.mul_le_mul hc.2 (hG k).2))).trans ?_
      rw [pow_succ]
      nlinarith

variable {s r : ℕ}

theorem w506757 {C A : Type} [CommRing C] [CommRing A] (φ : C →+* A)
    {q : Polynomial C} {n : ℕ}
    (hq : q.natDegree < n) (y : A) : ∑ j : Fin n, φ (q.coeff j) * y ^ (j : ℕ) = q.eval₂ φ y := by
  rw [Polynomial.eval₂_eq_sum_range' φ hq,
      Fin.sum_univ_eq_sum_range (fun j => φ (q.coeff j) * y ^ j) n]

abbrev v185394 (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)) : Type :=
  (i : Fin r) → Fin (G i).natDegree

def w852012 (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) :
    Matrix (v185394 G) (v185394 G) (MvPolynomial (Fin s) ℤ) := fun k k' =>
  ∑ f ∈ P.support, C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
    ∏ i, (w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i)

theorem v077529 {A : Type} [CommRing A] (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (t : Fin s → A)
    (y : Fin r → A) : aeval (Sum.elim t y) P = ∑ f ∈ P.support,
      aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∏ i, y i ^ f (Sum.inr i) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [map_prod, mul_assoc]

theorem w088050 {A : Type} [CommRing A] (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, (G i).Monic) (h0 : ∀ i, 0 < (G i).natDegree)
    (t : Fin s → A) (y : Fin r → A) (hy : ∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) :
    (w852012 G P).map (aeval t).toRingHom *ᵥ (fun k : v185394 G => ∏ i, y i ^ (k i : ℕ)) =
      aeval (Sum.elim t y) P • (fun k : v185394 G => ∏ i, y i ^ (k i : ℕ)) := by
  funext k
  have hsum : ∀ (f : Fin s ⊕ Fin r →₀ ℕ) (i : Fin r), ∑ j : Fin (G i).natDegree,
      (aeval t).toRingHom ((w608015 (G i) (f (Sum.inr i) + k i)).coeff j) * y i ^ (j : ℕ) =
        y i ^ (f (Sum.inr i) + k i) := fun f i => by
    rw [w506757 _ (w558026 (hG i) (h0 i) _), w703369 _ _ _ (hy i)]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, w852012]
  rw [v077529, Finset.sum_mul]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  calc ∑ k' : v185394 G, (aeval t).toRingHom (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
          ∏ i, (w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i)) * ∏ i, y i ^ (k' i : ℕ)
      = aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∑ k' : v185394 G, ∏ i,
          ((aeval t).toRingHom ((w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i)) * y
              i ^ (k' i : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.prod_mul_distrib, map_mul, map_prod]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
    _ = aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∏ i, y i ^ (f (Sum.inr i) + k i) := by
        simp_rw [← hsum]
        rw [Fintype.prod_sum]
    _ = _ := by simp only [pow_add, Finset.prod_mul_distrib]; ring

theorem w023541 {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A]
    (M : Matrix ι ι A)
    (v : ι → A) (p : A) (h : M *ᵥ v = p • v) (Q : Polynomial A) :
    Polynomial.aeval M Q *ᵥ v = Q.eval p • v := by
  have w462571 : ∀ n : ℕ, (M ^ n) *ᵥ v = p ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' => simp [Matrix.add_mulVec, hQ, hQ', add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, w462571, smul_smul]

theorem w680987 {A : Type} [CommRing A]
    (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, (G i).Monic) (t : Fin s → A) (y : Fin r → A)
    (hy : ∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) :
    (w852012 G P).charpoly.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0 := by
  by_cases h0 : ∀ i, 0 < (G i).natDegree
  · have h := w023541 _ _ _ (w088050 G P hG h0 t y hy)
      ((w852012 G P).charpoly.map (aeval t).toRingHom)
    have hc : Polynomial.aeval ((w852012 G P).map (aeval t).toRingHom)
        ((w852012 G P).charpoly.map (aeval t).toRingHom) = 0 := by
      rw [← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [hc, Matrix.zero_mulVec] at h
    have h' := congrFun h (fun i => ⟨0, h0 i⟩)
    rw [Pi.smul_apply, smul_eq_mul, Polynomial.eval_map] at h'
    simpa using h'.symm
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have h1 : G i = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hG i) (Nat.le_zero.mp hi)
    have h2 := hy i
    rw [h1, Polynomial.eval₂_one] at h2
    have := subsingleton_of_zero_eq_one h2.symm
    exact Subsingleton.elim _ _

theorem w592476 {σ : Type} (u : ℤˣ) (x : MvPolynomial σ ℤ) :
    (u • x).totalDegree = x.totalDegree ∧ w403962.w526300 (u • x) = w403962.w526300 x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def, totalDegree_neg, w403962.w423254]

theorem w784268 {σ ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℤ))
    {D L : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ w403962.w526300 (M i j) ≤ L) (τ : Equiv.Perm ι)
    (S : Finset ι)
    (k : ℕ) : ((∏ i ∈ S, M.charmatrix (τ i) i).coeff k).totalDegree ≤ S.card * D ∧
      w403962.w526300 ((∏ i ∈ S, M.charmatrix (τ i) i).coeff k) ≤ (L + 1) ^ S.card := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact ⟨by simp, by simp [w403962.w775602]⟩
    · exact ⟨by simp, by simp [w403962.w802252]⟩
  | insert a S ha ih =>
    set q := ∏ i ∈ S, M.charmatrix (τ i) i
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Matrix.charmatrix_apply, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hd : ((Matrix.diagonal (fun _ : ι => (Polynomial.X : Polynomial (MvPolynomial σ ℤ)))
        (τ a) a * q).coeff k).totalDegree ≤ S.card * D ∧
        w403962.w526300 ((Matrix.diagonal (fun _ : ι => (Polynomial.X : Polynomial (MvPolynomial σ ℤ)))
          (τ a) a * q).coeff k) ≤ (L + 1) ^ S.card := by
      rw [Matrix.diagonal_apply]
      split_ifs
      · cases k with
        | zero => exact ⟨by simp, by simp [w403962.w802252]⟩
        | succ k => rw [Polynomial.coeff_X_mul]; exact ih k
      · exact ⟨by simp, by simp [w403962.w802252]⟩
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
    · exact hd.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · refine (totalDegree_mul _ _).trans ?_
      have := (hM (τ a) a).1
      have := (ih k).1
      nlinarith
    · rw [sub_eq_add_neg]
      refine (w403962.w187810 _ _).trans ?_
      rw [w403962.w423254]
      refine (Nat.add_le_add hd.2 ((w403962.w748342 _ _).trans
        (Nat.mul_le_mul (hM (τ a) a).2 (ih k).2))).trans ?_
      rw [pow_succ]
      nlinarith

theorem w556280 {σ ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℤ))
    {D L : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ w403962.w526300 (M i j) ≤ L) (k : ℕ) :
    (M.charpoly.coeff k).totalDegree ≤ Fintype.card ι * D ∧
      w403962.w526300 (M.charpoly.coeff k) ≤ (Fintype.card ι).factorial * (L + 1) ^ Fintype.card ι := by
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  have h := fun τ : Equiv.Perm ι => w784268 M hM τ Finset.univ k
  simp only [Finset.card_univ] at h
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_), ?_⟩
  · rw [Polynomial.coeff_smul, (w592476 _ _).1]
    exact (h τ).1
  · refine (w403962.w856059 _ _).trans ?_
    calc ∑ τ : Equiv.Perm ι, w403962.w526300 ((Equiv.Perm.sign τ • ∏ i, M.charmatrix (τ i) i).coeff k)
        ≤ ∑ w354584 : Equiv.Perm ι, (L + 1) ^ Fintype.card ι := Finset.sum_le_sum fun τ _ => by
          rw [Polynomial.coeff_smul, (w592476 _ _).2]
          exact (h τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

theorem w363985 {σ : Type} [Fintype σ] (e : σ → ℕ) :
    w403962.w526300 (∏ j, (X j : MvPolynomial σ ℤ) ^ e j) ≤ 1 := by
  refine (w403962.w192587 _ _).trans (Finset.prod_le_one fun j _ => ?_)
  rw [X_pow_eq_monomial, w403962.w289370]
  simp

theorem w597525 {N b : ℕ} (hX : 2 ≤ N)
    (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, w759676.w901085 N b (G i)) (hP :
        w759676.v721114 N b P)
    (k k' : v185394 G) : (w852012 G P k k').totalDegree ≤ 2 * (r + 1) * (b + 1) ^ 2 ∧
      w403962.w526300 (w852012 G P k k') ≤ N ^ (2 * (r + 1) * (b + 1) ^ 2) := by
  have w795580 : ∀ f ∈ P.support, ∑ j, f (Sum.inl j) + ∑ i, f (Sum.inr i) ≤ b := by
    intro f hf
    have := le_totalDegree hf
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at this
    exact this.trans hP.1
  have w755456 : 1 + N ^ b ≤ N ^ (b + 1) := by
    have : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have hq : ∀ f ∈ P.support, ∀ i, ((w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree ≤
      2 * b * b ∧ w403962.w526300 ((w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i)) ≤
          N ^ (2 * b * (b + 1)) := by
    intro f hf i
    have hm : f (Sum.inr i) + k i ≤ 2 * b := by
      have h1 : f (Sum.inr i) ≤ ∑ i, f (Sum.inr i) :=
        Finset.single_le_sum (f := fun i => f (Sum.inr i)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
      have h2 := (k i).isLt
      have h3 := (hG i).1
      have h4 := w795580 f hf
      omega
    have hb := w484305 (hG i).2 (f (Sum.inr i) + k i) (k' i)
    refine ⟨hb.1.trans (Nat.mul_le_mul_right _ hm), hb.2.trans ?_⟩
    calc (1 + N ^ b) ^ (f (Sum.inr i) + k i) ≤ (N ^ (b + 1)) ^ (2 * b) :=
          (Nat.pow_le_pow_left w755456 _).trans (Nat.pow_le_pow_right (by positivity) hm)
      _ = N ^ (2 * b * (b + 1)) := by rw [← pow_mul]; ring_nf
  have w220495 : ∀ f ∈ P.support, (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
      ∏ i, (w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree ≤ b + r * (2 * b * b) ∧
      w403962.w526300 (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
      ∏ i, (w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i)) ≤
        (P.coeff f).natAbs * N ^ (r * (2 * b * (b + 1))) := by
    intro f hf
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_), ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ?_
      simp only [totalDegree_X_pow]
      have := w795580 f hf
      omega
    · refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i, ((w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree
          ≤ ∑ _i : Fin r, 2 * b * b := Finset.sum_le_sum fun i _ => (hq f hf i).1
        _ = r * (2 * b * b) := by simp
    · refine (w403962.w748342 _ _).trans (Nat.mul_le_mul ?_ ?_)
      · refine (w403962.w748342 _ _).trans ?_
        rw [C_apply, w403962.w289370]
        simpa using Nat.mul_le_mul_left (P.coeff f).natAbs
            (w363985 fun j => f (Sum.inl j))
      · refine (w403962.w192587 _ _).trans ?_
        calc ∏ i, w403962.w526300 ((w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i))
            ≤ ∏ _i : Fin r, N ^ (2 * b * (b + 1)) := Finset.prod_le_prod fun i _ => (hq f hf i).2
          _ = N ^ (r * (2 * b * (b + 1))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul, mul_comm]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun f hf => (w220495 f hf).1.trans ?_), ?_⟩
  · nlinarith
  · refine (w403962.w856059 _ _).trans ?_
    calc ∑ f ∈ P.support, w403962.w526300 (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
          ∏ i, (w608015 (G i) (f (Sum.inr i) + k i)).coeff (k' i))
        ≤ ∑ f ∈ P.support, (P.coeff f).natAbs * N ^ (r * (2 * b * (b + 1))) :=
          Finset.sum_le_sum fun f hf => (w220495 f hf).2
      _ = w403962.w526300 P * N ^ (r * (2 * b * (b + 1))) := by rw [← Finset.sum_mul]; rfl
      _ ≤ N ^ b * N ^ (r * (2 * b * (b + 1))) := Nat.mul_le_mul_right _ hP.2
      _ ≤ N ^ (2 * (r + 1) * (b + 1) ^ 2) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem w555639 {N b r K : ℕ} (hN : 2 ≤ N) (hK : K ≤ b ^ r) :
    K ≤ (b + 2) ^ 16 ^ (r + 1) ∧ K * (2 * (r + 1) * (b + 1) ^ 2) ≤ (b + 2) ^ 16 ^ (r + 1) ∧
      K.factorial * (N ^ (2 * (r + 1) * (b + 1) ^ 2) + 1) ^ K ≤ N ^ (b + 2) ^ 16 ^ (r + 1) := by
  set E := 2 * (r + 1) * (b + 1) ^ 2 with hE
  set T := (b + 2) ^ (r + 3) with hT
  have hc : 2 ≤ b + 2 := by omega
  have w040200 : K ≤ T := hK.trans ((Nat.pow_le_pow_left (by omega) r).trans
      (Nat.pow_le_pow_right (by omega)
    (by omega)))
  have w460386 : E ≤ T := by
    have hr : r < 2 ^ r := Nat.lt_two_pow_self
    have h1 : r + 1 ≤ (b + 2) ^ r := hr.trans_le (Nat.pow_le_pow_left hc r)
    have h2 : 2 * (b + 1) ^ 2 ≤ (b + 2) ^ 3 := by nlinarith
    calc E = (r + 1) * (2 * (b + 1) ^ 2) := by rw [hE]; ring
      _ ≤ (b + 2) ^ r * (b + 2) ^ 3 := Nat.mul_le_mul h1 h2
      _ = T := by rw [hT, ← pow_add]
  have w376869 : 8 ≤ T := (Nat.pow_le_pow_left hc 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have w703352 : T ^ 3 ≤ (b + 2) ^ 16 ^ (r + 1) := by
    rw [hT, ← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have : r < 16 ^ r := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]
    omega
  have w828013 : T * T + (T + 1) * T ≤ T ^ 3 := by nlinarith
  have hN1 : 1 ≤ N := by omega
  refine ⟨w040200.trans (le_trans (by nlinarith) w703352),
      (Nat.mul_le_mul w040200 w460386).trans (le_trans (by nlinarith) w703352), ?_⟩
  have hKN : K ≤ N ^ K := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hN K)
  have w986768 : N ^ E + 1 ≤ N ^ (E + 1) := by
    have : 1 ≤ N ^ E := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  calc K.factorial * (N ^ E + 1) ^ K ≤ (N ^ K) ^ K * (N ^ (E + 1)) ^ K :=
        Nat.mul_le_mul ((Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left hKN K))
            (Nat.pow_le_pow_left w986768 K)
    _ = N ^ (K * K + (E + 1) * K) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ N ^ (b + 2) ^ 16 ^ (r + 1) := by
        refine Nat.pow_le_pow_right hN1 ?_
        have : K * K + (E + 1) * K ≤ T * T + (T + 1) * T :=
          Nat.add_le_add (Nat.mul_le_mul w040200 w040200) (Nat.mul_le_mul (by omega) w040200)
        omega

end w468889

theorem w793842 : w468889 := by
  intro X b s r G P hX hG hP
  refine ⟨(w468889.w852012 G P).charpoly, Matrix.charpoly_monic _, ?_,
    fun A _ t y hy => w468889.w680987 G P (fun i => (hG i).1) t y hy⟩
  have hK : Fintype.card (w468889.v185394 G) ≤ b ^ r := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc ∏ i, (G i).natDegree ≤ ∏ _i : Fin r, b := Finset.prod_le_prod fun i _ => (hG i).2.1
      _ = b ^ r := by simp
  obtain ⟨h1, h2, h3⟩ := w468889.w555639 (N := X) hX hK
  have hc := w468889.w556280 (w468889.w852012 G P)
    (w468889.w597525 hX G P (fun i => (hG i).2) hP)
  refine ⟨?_, fun k => ⟨(hc k).1.trans h2, (hc k).2.trans h3⟩⟩
  rw [Matrix.charpoly_natDegree_eq_dim]
  exact h1

end w403962.w820376.w552837
