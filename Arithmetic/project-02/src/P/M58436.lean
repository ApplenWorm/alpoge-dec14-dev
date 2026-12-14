module
public import P.M31523

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

private lemma v013988 {K F : Type} [Field K] [Field F] (z : v294081 K F) (y : z.A) : z.val y =
    z.φ y := by
  simp [v294081.val]

private lemma v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  simpa using v013988 z 0

private lemma w722807 {K F : Type} [Field K] [Field F] (z : v294081 K F) {n : Type} [Fintype n]
    [DecidableEq n]
    (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]; rfl
  have h2 : M.map z.val = M'.map z.φ := by ext i j; exact v013988 z (M' i j)
  rw [h1, v013988, h2, RingHom.map_det]; rfl

private lemma w629212 {K F : Type} [Field K] [Field F] (z : v294081 K F) {κ : Type} [Fintype κ]
    (p q : κ → K)
    (hp : ∀ b, p b ∈ z.A) (hq : ∀ b, q b ∈ z.A) : z.val (∑ b, p b * q b) = ∑ b, z.val (p b) * z.val
        (q b) := by
  have h : ∑ b, p b * q b = ((∑ b, (⟨p b, hp b⟩ : z.A) * ⟨q b, hq b⟩ : z.A) : K) :=
      by push_cast; rfl
  rw [h, v013988, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ← v013988, ← v013988]

private lemma w328656 {K F : Type} [Field K] [Field F] (z : v294081 K F) {κ : Type} [Fintype κ]
    (c : κ → K)
    (e : κ → ℕ) (hc : ∀ o, c o ∈ z.A) : z.val (∏ o, c o ^ e o) = ∏ o, z.val (c o) ^ e o := by
  have h : ∏ o, c o ^ e o = ((∏ o, (⟨c o, hc o⟩ : z.A) ^ e o : z.A) : K) := by push_cast; rfl
  rw [h, v013988, map_prod]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [map_pow, ← v013988]

private lemma w651679 {F : Type} [Field F] (𝒢 : Germ F) {κ κ' ι : Type} [Fintype κ']
    (P : Matrix κ κ' 𝒢.K)
    (v : κ' → Derivation ℚ 𝒢.K 𝒢.K) (g : ι → 𝒢.K) (hP : ∀ i b, P i b ∈ 𝒢.z.A)
    (w573381 : ∀ b l, v b (g l) ∈ 𝒢.z.A) :
    𝒢.w581994 (fun i => ∑ b, P i b • v b) g = P.map 𝒢.z.val * 𝒢.w581994 v g := by
  ext i l
  have h : (∑ b, P i b • v b) (g l) = ∑ b, P i b * v b (g l) := by simp
  simp only [Germ.w581994, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h]
  exact w629212 _ _ _ (hP i) fun b => w573381 b l

private lemma w831576 {ι κ : Type} [Fintype κ] [DecidableEq κ] {x : ι → ℚ}
    {V : Matrix κ ι ℚ}
    {P : Matrix κ κ ℚ} {ε : ℝ} (hP : P.det ≠ 0) (h : w004977 x (P * V) ε) : w004977 x V ε := by
  obtain ⟨θ, hθ, hs⟩ := h
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  refine ⟨P⁻¹ *ᵥ θ, fun h0 => hθ ?_, fun w c hc => ?_⟩
  · calc θ = P *ᵥ (P⁻¹ *ᵥ θ) := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  · have h := hs w (c ᵥ* P⁻¹)
      (by rwa [vecMul_vecMul, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul])
    rwa [dotProduct_mulVec]

private lemma w230620 (N : ℕ) (c : ℚ) : logHeight (fun e : Fin N => c ^ (e : ℕ)) ≤
    N * logHeight₁ c := by
  classical
  have hc : (fun I : Fin N → Fin 2 => ∏ a, ![c, 1] (I a)) ∘
      (fun e : Fin N => fun a : Fin N => if a < e then (0 : Fin 2) else 1) = fun e : Fin N => c ^
          (e : ℕ) := by
    funext e
    simp only [Function.comp]
    rw [show (∏ a : Fin N, ![c, 1] (if a < e then 0 else 1)) = ∏ a : Fin N, if a < e then c else 1 by
      refine Finset.prod_congr rfl fun a _ => ?_
      split_ifs <;> rfl]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [← Fin.card_Iio e]
    congr 1
    ext a
    simp
  rw [← hc]
  refine (logHeight_comp_le _ _).trans ?_
  have hx : ∀ _a : Fin N, (![c, 1] : Fin 2 → ℚ) ≠ 0 := fun _ h => by
    have := congrFun h 1
    simp at this
  refine le_of_eq ?_
  rw [logHeight_fun_prod_eq (x := fun _ : Fin N => (![c, 1] : Fin 2 → ℚ)) hx]
  simp [logHeight₁_eq_logHeight]

private lemma w780356 {κ : Type} [Fintype κ] (N : ℕ) (c : κ → ℚ) :
    logHeight (fun m : κ → Fin N => ∏ o, c o ^ (m o : ℕ)) ≤ N * ∑ o, logHeight₁ (c o) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (κ → Fin 0) := inferInstance
    rw [logHeight_eq_zero_of_subsingleton]
    simp
  · have hx : ∀ o, (fun e : Fin N => c o ^ (e : ℕ)) ≠ 0 := fun o h => by
      have := congrFun h ⟨0, hN⟩
      simp at this
    refine (logHeight_fun_prod_eq (x := fun o (e : Fin N) => c o ^ (e : ℕ)) hx).trans_le ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun o _ => w230620 N (c o)

private def w165129 {γ κ : Type} [Fintype κ] [DecidableEq κ] (N : ℕ) (g : (κ → Fin N) → γ) :
    MvPolynomial (γ ⊕ κ) ℤ :=
  ∑ m : κ → Fin N, MvPolynomial.X (Sum.inl (g m)) * ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ)

private lemma w409478 {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ] (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (c : κ → K) :
    MvPolynomial.aeval (Sum.elim y c) (w165129 N g) = ∑ m, y (g m) * ∏ o, c o ^ (m o : ℕ) := by
  simp [w165129]

private lemma w437606 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w966260.w930355.w526300 (P + Q) ≤ w966260.w930355.w526300 P + w966260.w930355.w526300 Q := by
  classical
  unfold w966260.w930355.w526300
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at ha; simp [ha]
        · refine (Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at ha; simp [ha]

private lemma w334302 {σ α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) :
    w966260.w930355.w526300 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, w966260.w930355.w526300 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w966260.w930355.w526300]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w437606 _ _).trans (Nat.add_le_add_left ih _)

private lemma w407360 {σ : Type} (d : σ →₀ ℕ) :
    w966260.w930355.w526300 (MvPolynomial.monomial d (1 : ℤ)) = 1 := by
  classical
  unfold w966260.w930355.w526300
  rw [MvPolynomial.support_monomial]
  simp

private lemma v953531 {R κ : Type} [CommSemiring R] [Fintype κ] (e : κ → ℕ) :
    ∏ o, (MvPolynomial.X o : MvPolynomial κ R) ^ e o =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp

private lemma w664792 {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ]
    (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (hy : ∃ m, y (g m) ≠ 0) :
    w214750.v126221.subst y (w165129 N g) ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := hy
  let E : (κ → Fin N) → κ →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)
  have hE : ∀ m m', E m = E m' ↔ m = m' := fun m m' => by
    constructor
    · intro h; funext o; have := DFunLike.congr_fun h o; simp [E] at this; exact Fin.ext this
    · rintro rfl; rfl
  have hs : w214750.v126221.subst y (w165129 N g) =
      ∑ m, MvPolynomial.monomial (E m) (y (g m)) := by
    simp only [w214750.v126221.subst, w165129, map_sum, map_mul, map_prod, map_pow,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [v953531, MvPolynomial.C_mul_monomial, mul_one]
  intro h0
  have hc := congrArg (fun p : MvPolynomial κ K => p.coeff (E m₀)) h0
  simp only [hs] at hc
  simp [MvPolynomial.coeff_monomial, hE] at hc
  exact hm₀ hc


private lemma w460927 {γ κ : Type} [Fintype κ] [DecidableEq κ] (N b : ℕ)
    (g : (κ → Fin N) → γ)
    (hd : 1 + card κ * N ≤ b) (hn : N ^ card κ ≤ b) : v992012 b (w165129 N g) := by
  classical
  have hsum : ∀ m : κ → Fin N, ∑ o, (m o : ℕ) ≤ card κ * N := fun m => by
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    have h1 := MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun o => (MvPolynomial.X (Sum.inr o) : MvPolynomial (γ ⊕ κ) ℤ) ^ (m o : ℕ))
    simp only [MvPolynomial.totalDegree_X_pow] at h1
    have := hsum m
    omega
  · have w220495 : ∀ m : κ → Fin N, w966260.w930355.w526300 (MvPolynomial.X (Sum.inl (g m)) *
        ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ) : MvPolynomial (γ ⊕ κ) ℤ) = 1 := by
      intro m
      simp only [MvPolynomial.X_pow_eq_monomial]
      rw [← MvPolynomial.monomial_sum_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        w407360]
    have hl : w966260.w930355.w526300 (w165129 N g) ≤ N ^ card κ := by
      refine (w334302 _ _).trans ?_
      simp only [w220495, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_fin, le_refl]
    exact hl.trans (hn.trans (Nat.lt_two_pow_self).le)

private lemma w903585 {κ : Type} [Fintype κ] (X N M : ℕ) (m : κ → Fin N) (hX : 1 ≤ X)
    (hM : card κ * N ≤ M) :
    w966260.w930355.v721114 X M (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ o, (m o : ℕ) ≤ M
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
      _ ≤ M := hM
  · rw [w407360]; exact Nat.one_le_pow _ _ (by omega)

private lemma w260066 {K κ : Type} [Field K] [Fintype κ] {N : ℕ} (c : κ → K)
    (m : κ → Fin N) :
    MvPolynomial.aeval c (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) =
      ∏ o, c o ^ (m o : ℕ) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp

private lemma w226135 {a k r K h j₀ N : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hK : K = 2 * (4 * a * k + 1) ^ r) (hh : h = 2 * a * K) (hj : j₀ = 2 * h * k + 1)
        (hN : N = K ^ (r + 1)) :
    2 * j₀ ^ r ≤ N ∧ 2 * h * k < j₀ ∧ a + 16 * N ^ 6 * (h + 1) ≤ up r a ∧ a * N * (N * h + 1) ≤
        up r a ∧
      1 + (r + 1) * K ≤ up r a ∧ N ≤ up r a ∧ 1 ≤ K := by
  have e1 : 1 + (3 * r + 1) * (r + 1) + ((3 * r + 1) * (r + 1) + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 :=
      by
    nlinarith
  have e2 : r + (3 * r + 1) + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have w694113 : (3 * r + 1) * (r + 1) ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have e0 : 6 * ((3 * r + 1) * (r + 1)) + 3 * r + 5 + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have ha : 1 ≤ a := le_trans hk hka
  have hK1 : 1 ≤ K := by
    rw [hK]; have := Nat.one_le_pow r (4 * a * k + 1) (by omega); omega
  obtain ⟨A, w948971⟩ : ∃ A, A = a + 3 := ⟨_, rfl⟩
  have w974735 : up r a = A ^ (40 * (r + 1) ^ 2) := by rw [up, w948971]
  have hA : 4 ≤ A := by omega
  have hB : 4 * a * k + 1 ≤ A ^ 3 := by
    have h1 : 4 * a * k ≤ 4 * a * a := Nat.mul_le_mul_left _ hka
    have h2 : A ^ 3 = A * A * A := by ring
    rw [h2, w948971]; nlinarith
  have hKA : K ≤ A ^ (3 * r + 1) := by
    rw [hK, pow_succ, pow_mul, mul_comm 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hB r) (by omega)
  have w631487 : N ≤ A ^ ((3 * r + 1) * (r + 1)) := by
    rw [hN, pow_mul]; exact Nat.pow_le_pow_left hKA _
  have w147219 : h + 1 ≤ A ^ (3 * r + 3) := by
    have h1 : h + 1 ≤ (2 * a + 1) * K := by rw [hh]; nlinarith
    have h2 : 2 * a + 1 ≤ A ^ 2 := by rw [sq, w948971]; nlinarith
    calc h + 1 ≤ (2 * a + 1) * K := h1
      _ ≤ A ^ 2 * A ^ (3 * r + 1) := Nat.mul_le_mul h2 hKA
      _ = A ^ (3 * r + 3) := by rw [← pow_add]; ring_nf
  have hmono : ∀ m n, m ≤ n → A ^ m ≤ A ^ n := fun m n hmn => Nat.pow_le_pow_right (by omega) hmn
  have w010422 : ∀ m, a ≤ A ^ (m + 1) := fun m => by
    have := Nat.one_le_pow m A (by omega); rw [pow_succ]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = (3 * r + 1) * (r + 1) := ⟨_, rfl⟩
  rw [← hE] at w631487
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hK1⟩
  ·
    have w095346 : j₀ ≤ K * (4 * a * k + 1) := by
      rw [hj, hh]; nlinarith
    calc 2 * j₀ ^ r ≤ 2 * (K * (4 * a * k + 1)) ^ r :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w095346 r)
      _ = K ^ r * (2 * (4 * a * k + 1) ^ r) := by rw [mul_pow]; ring
      _ = N := by rw [hN, ← hK, pow_succ]
  · omega
  · have w306891 : 16 ≤ A ^ 2 := by nlinarith
    have h1 : 16 * N ^ 6 * (h + 1)   ≤ A ^ (6 * E + 3 * r + 5) := by
      calc 16 * N ^ 6 * (h + 1) ≤    A ^ 2 * (A ^ E) ^ 6 * A ^ (3 * r + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul w306891 (Nat.pow_le_pow_left w631487 6)) w147219
        _ = A ^ (6 * E + 3 * r +     5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have h2 := w010422 (6 * E + 3 *  r + 5)
    have h3 : A ^ (6 * E + 3 * r     + 5 + 1) = A ^ (6 * E + 3 * r + 5) * A := pow_succ _ _
    have h4 : A ^ (6 * E + 3 * r     + 5 + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _
        (by rw [hE]; exact e0)
    rw [w974735]
    have h5 : a ≤ A ^ (6 * E + 3     * r + 5) := le_trans (by omega) (w010422 (6 * E + 3 * r + 4))
    have w911673 : 2 * A ^ (6 * E + 3 * r + 5) ≤ A ^ (6 * E + 3 * r + 5) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have h1 : N * h + 1 ≤ A ^ (E + (3 * r + 3)) := by
      have := Nat.mul_le_mul w631487 w147219
      rw [← pow_add] at this
      have h' : N * h + 1 ≤ N * (h + 1) := by rw [mul_add, mul_one]; omega
      exact h'.trans this
    have h2 : a * N * (N * h + 1) ≤ A * A ^ E * A ^ (E + (3 * r + 3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) w631487) h1
    have h3 : A * A ^ E * A ^ (E + (3 * r + 3)) = A ^ (E + 1 + (E + (3 * r + 3))) := by
      rw [← pow_succ', ← pow_add]
    have h4 : E + 1 + (E + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 := by
      have := e1; rw [← hE] at this; omega
    rw [w974735]; exact h2.trans (h3.le.trans (hmono _ _ h4))
  · have h1 : r + 1 ≤ A ^ r := by
      have : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
      exact this.trans (Nat.pow_le_pow_left (by omega) r)
    have h2 : (r + 1) * K ≤ A ^ r * A ^ (3 * r + 1) := Nat.mul_le_mul h1 hKA
    rw [← pow_add] at h2
    have h3 := Nat.one_le_pow (r + (3 * r + 1)) A (by omega)
    have h4 : A ^ (r + (3 * r + 1) + 1) = A ^ (r + (3 * r + 1)) * A := pow_succ _ _
    have h5 : A ^ (r + (3 * r + 1) + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _ e2
    have w911673 : 2 * A ^ (r + (3 * r + 1)) ≤ A ^ (r + (3 * r + 1)) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    rw [w974735]; omega
  · rw [w974735]; exact w631487.trans (hmono _ _ (by rw [hE]; exact w694113))

private lemma w810049 {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R)
    (g : κ → R) : ∑ b, g b • M.row b = g ᵥ* M := by
  ext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row]

private lemma w223678 {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R) :
    LinearIndependent R M.row ↔ ∀ g : κ → R, g ᵥ* M = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [w810049]
  exact ⟨fun h g hg => funext (h g hg), fun h g hg => congrFun (h g hg)⟩

private lemma w105291 (w064394 : w311652) (w149453 : w573378) (𝒢 : Germ ℚ) {a X L : ℕ} {κ ι : Type}
    [Finite κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hR : 𝒢.w131981 a X L 2)
    (w573381 : 𝒢.v810589 X L v) (hf : ∀ l, 𝒢.w799124 X L (f l)) (hD : LinearIndependent ℚ (𝒢.w581994 𝒢.D f).row) :
    LinearIndependent ℚ (𝒢.w581994 v f).row := by
  have := Fintype.ofFinite κ
  classical
  have w333706 := w064394 ℚ 𝒢 a X L
  have hsa := hR.1
  have hX := hR.2.2.1
  have w708459 := (w333706.2.1 hX).1
  have w354342 := w333706.2.2.1
  let M : Matrix κ (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => v b (𝒢.T i)
  have w230514 : v = fun b => ∑ i, M b i • 𝒢.D i := funext fun b => w354342 (v b)
  have w091560 : ∀ b i, M b i ∈ 𝒢.z.A := fun b i => (w573381.2 b i).1
  have hDA : ∀ i l, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i l =>
    (w333706.2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) (w708459.2 i)).1
  have hrows : 𝒢.w581994 v f = M.map 𝒢.z.val * 𝒢.w581994 𝒢.D f := by
    conv_lhs => rw [w230514]
    exact w651679 𝒢 M 𝒢.D f w091560 hDA
  have w549137 : LinearIndependent 𝒢.K M.row := by
    rw [w223678]
    intro g hg
    have hd : (∑ b, g b • v b) = 0 := by
      rw [w354342 (∑ b, g b • v b)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hg i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      rw [show (∑ b, g b • v b) (𝒢.T i) = 0 by simpa [M] using this, zero_smul]
    have := Fintype.linearIndependent_iff.mp w573381.1 g hd
    exact funext this
  have w426012 : M.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact ((linearIndependent_iff_card_eq_finrank_span).mp w549137).symm
  have hrank := (w149453 ℚ 𝒢 a X L hR).1 κ (Fin 𝒢.s) M (by simpa using hsa)
    fun b i => w573381.2 b i
  rw [w426012] at hrank
  have w959378 : LinearIndependent ℚ (M.map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    exact hrank.symm.trans (Matrix.rank_eq_finrank_span_row _)
  rw [hrows, w223678]
  intro g hg
  rw [← Matrix.vecMul_vecMul] at hg
  have h1 := (w223678 _).mp hD _ hg
  exact (w223678 _).mp w959378 g h1

private lemma w011117 {α γ : Type} [Fintype α] [Fintype γ] {I : α → γ}
    (hI : Function.Injective I) {g : γ → ℝ} (hg : ∀ x, 0 ≤ g x) : ∑ i, g (I i) ≤ ∑ x, g x := by
  classical
  rw [← Finset.sum_image (fun i _ j _ h => hI h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg x

private lemma w799129 {κ ι : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ}
    {V : Matrix κ ι ℚ} (hM : M.det ≠ 0) (hV : LinearIndependent ℚ V.row) :
    LinearIndependent ℚ (M * V).row := by
  rw [w223678] at hV ⊢
  intro g hg
  rw [← vecMul_vecMul] at hg
  exact Matrix.eq_zero_of_vecMul_eq_zero hM (hV _ hg)

theorem w630557 : w407811 := by
  intro w842139 w064394 w149453 w241891 w313416 𝒢 a a' k X L r J ι β _ _ f v u hk hka w974735 w390116 w813786
  classical
  obtain ⟨w397415, w623903, ⟨w778397, hcard⟩, hInv⟩ := w813786
  have hD := w390116
  obtain ⟨w861954, w437825, w262360, hX, -⟩ := hD
  have w833170 : ∀ i ≤ 6, w353121 a' i ≤ w353121 a' 6 := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have w704080 : 4 * w353121 a' 6 ≤ w353121 a' 7 := by
    unfold w353121
    rw [pow_succ _ 6, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 := w833170 1 (by norm_num)
  have w009678 := w833170 2 (by norm_num)
  have hc3 := w833170 3 (by norm_num)
  have w858042 := (w064394 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ w390116
  have w345303 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have w513829 : 0 ≤ J := le_trans (by positivity) w858042.1
  have w262821 : ∀ L₀ k₀, L ≤ L₀ → L₀ + w353121 a' k₀ ≤ L + w353121 a' 7 → 𝒢.w131981 a' X L₀ k₀ :=
      fun L₀ k₀ h1 h2 =>
    (w858042.2 a' L₀ 0 w861954 (by omega) (by omega)).2.1 k₀ h2
  have w291717 : ∀ L₀ L₀', L ≤ L₀ → L₀' ≤ L + w353121 a' 7 → 𝒢.w262278 a' X L₀ L₀' J :=
      fun L₀ L₀' h1 h2 =>
    (w858042.2 a' L₀ L₀' w861954 (by omega) (by omega)).1 h2
  have hmono : ∀ {L₀ L₁ : ℕ} {g : 𝒢.K}, L₀ ≤ L₁ → 𝒢.w799124 X L₀ g → 𝒢.w799124 X L₁ g := fun h hg =>
    (w064394 ℚ 𝒢 a' X _).1 X _ _ (by omega) le_rfl h hg
  have w197245 : ∀ L₀ (g : 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K), L ≤ L₀ → L₀ + w353121 a' 2 ≤ L + w353121 a' 7 →
      𝒢.w799124 X L₀ g → (∀ i, 𝒢.w799124 X L₀ (d (𝒢.T i))) → 𝒢.w799124 X (L₀ + w353121 a' 2) (d g) :=
    fun L₀ g d h1 h2 hg hd => (w064394 ℚ 𝒢 a' X L₀).2.2.2.2.2.1 g d (w262821 L₀ 2 h1 h2) hg hd
  have hfx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (w397415.1.2 l).2
  have w713276 : ∀ {g : 𝒢.K}, 𝒢.z.val g ≠ 0 → g ≠ 0 := fun h h0 => h (by rw [h0, v767216])
  have w271097 : 𝒢.v810589 X L v :=
    ⟨w778397.1.comp Sum.inl Sum.inl_injective, fun b i => w778397.2 (Sum.inl b) i⟩
  have hrs : r ≤ a' := by simp at hcard; omega
  have w445904 : LinearIndependent ℚ (𝒢.w581994 v f).row :=
    w105291 w064394 w149453 𝒢 v f (w262821 L 2 le_rfl (by omega)) w271097 (fun l => (w397415.1.2 l).1) w623903
  obtain ⟨I, w965598, -⟩ := w842139 ℚ ι (Fin r) AbsoluteValue.trivial (𝒢.z.val ∘ f) (𝒢.w581994 v f) hfx w445904
  set t : Fin r → 𝒢.K := f ∘ I with ht
  have w664885 : Function.Injective I := by
    intro i j hij
    by_contra hne'
    exact w965598 (Matrix.det_zero_of_column_eq hne' fun a => by simp [w544777, hij])
  have hvt : ∀ a i, 𝒢.w799124 X (L + w353121 a' 2) (v a (t i)) := fun a i =>
    w197245 L _ _ le_rfl (by omega) (w397415.1.2 (I i)).1 (w271097.2 a)
  have w758730 : w693344 v t ≠ 0 := by
    let M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun a i => v a (t i)
    have w975856 : 𝒢.z.val M.det = (𝒢.w581994 v t).det := w722807 _ M fun a i => (hvt a i).1
    have w944725 : w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I =
        Matrix.of fun a b => (𝒢.z.val (t b))⁻¹ * 𝒢.w581994 v t a b := by
      ext a b; simp [w544777, Germ.w581994, div_eq_inv_mul, t]
    rw [w944725, det_mul_row] at w965598
    have w646646 : M.det ≠ 0 := fun h0 => by
      rw [h0, v767216] at w975856
      exact w965598 (by rw [← w975856, mul_zero])
    have hJ' : w693344 v t = (∏ i, (t i)⁻¹) * M.det := by
      rw [← det_mul_row]; unfold w693344; congr 1; ext a i; simp [M, div_eq_inv_mul]
    rw [hJ']
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (w713276 (hfx (I i)))) w646646
  obtain ⟨P, w267102, w081837, w550683, w353871, w637352, hcomm⟩ := w241891 ℚ 𝒢 a' X L (Fin r) t v
    (w262821 L 3 le_rfl (by omega)) ⟨by simpa using hrs, fun i => w397415.1.2 (I i)⟩ w271097 w758730
  have hcomm' := hcomm hInv
  set v' : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, P i b • v b with hv'
  have w098539 : (P.map 𝒢.z.val).det ≠ 0 := by
    rw [w081837, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero w550683
  have w331359 : P.det ≠ 0 := fun h0 => w098539 (by
    rw [← w722807 _ P fun i b => (w267102 i b).1, h0, v767216])
  have w403307 : ∀ {μ : Type} (g : μ → 𝒢.K) L₀, L ≤ L₀ → L₀ + w353121 a' 2 ≤ L + w353121 a' 7 →
      (∀ l, 𝒢.w799124 X L₀ (g l)) → 𝒢.w581994 v' g = P.map 𝒢.z.val * 𝒢.w581994 v g := fun g L₀ h1 h2 hg =>
    w651679 𝒢 P v g (fun i b => (w267102 i b).1)
      fun b l => (w197245 L₀ _ _ h1 h2 (hg l) fun i => hmono h1 (w271097.2 b i)).1
  have w598593 : LinearIndependent ℚ (𝒢.w581994 v' f).row := by
    rw [w403307 f L le_rfl (by omega) fun l => (w397415.1.2 l).1]
    exact w799129 w098539 w445904
  set K := 2 * (4 * a * k + 1) ^ r with hK
  set h := 2 * a * K with hh
  set j₀ := 2 * h * k + 1 with hj
  obtain ⟨n1, w570428, w074350, w809400, w888237, w539055, w892391⟩ := w226135 (N := K ^ (r + 1)) hk hka hK hh hj rfl
  have hν : card (Option (Fin r) → Fin K) = K ^ (r + 1) := by simp
  set L₁ := L + w353121 a' 3 with hL₁
  have w071522 : w353121 a' 1 ≤ w353121 a' 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w202651 : L ≤ size L :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
  let c : ι → Option (Fin r) → 𝒢.K := fun l o => o.elim (f l) t
  let Ψ : ι → (Option (Fin r) → Fin K) → 𝒢.K := fun l m => ∏ o, c l o ^ (m o : ℕ)
  have w897669 : ∀ l o, 𝒢.w799124 X L (c l o) ∧ 𝒢.z.val (c l o) ≠ 0 := fun l o => by
    cases o with
    | none => exact w397415.1.2 l
    | some i => exact w397415.1.2 (I i)
  have w175480 : ∀ l, 𝒢.z.val ∘ Ψ l = fun m => ∏ o, 𝒢.z.val (c l o) ^ (m o : ℕ) := fun l => by
    funext m; exact w328656 _ _ _ fun o => (w897669 l o).1.1
  have hΨ : ∀ l, 𝒢.v502187 a' X L₁ (Ψ l) := fun l => by
    refine ⟨by rw [hν]; exact le_trans w539055 w974735, fun m => ⟨?_, ?_⟩⟩
    · have := (w064394 ℚ 𝒢 a' X L).2.2.2.1 (Option (Fin r)) (c l) _ w861954 w437825 hX
        (by simp; exact le_trans (Nat.succ_le_succ hrs) Nat.lt_two_pow_self)
            (fun o => (w897669 l o).1)
        (w903585 X K (size L) m (by omega) (by
          simp only [Fintype.card_option, Fintype.card_fin]; linarith))
      rw [w260066] at this
      exact hmono (by omega) this
    · rw [show 𝒢.z.val (Ψ l m) = (𝒢.z.val ∘ Ψ l) m from rfl, w175480]
      exact Finset.prod_ne_zero_iff.mpr fun o _ => pow_ne_zero _ (w897669 l o).2
  have hsum := w397415.2
  have w774704 : ∀ l, Height.logHeight (𝒢.z.val ∘ Ψ l) ≤ (h : ℕ) * J := fun l => by
    rw [w175480]
    refine (w780356 K (fun o => 𝒢.z.val (c l o))).trans ?_
    have h1 : logHeight₁ (𝒢.z.val (f l)) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      Finset.single_le_sum (f := fun l' => logHeight₁ (𝒢.z.val (f l')))
          (fun _ _ => zero_le_logHeight₁ _)
        (Finset.mem_univ l)
    have h2 : ∑ i, logHeight₁ (𝒢.z.val (f (I i))) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      w011117 w664885 (g := fun l' => logHeight₁ (𝒢.z.val (f l'))) fun _ => zero_le_logHeight₁ _
    have h3 : ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ 2 * a * J := by
      rw [Fintype.sum_option]
      simp only [c, Option.elim, t, Function.comp]
      linarith
    calc (K : ℝ) * ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ K * (2 * a * J) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((h : ℕ) : ℝ) * J := by rw [hh]; push_cast; ring
  have w018617 : 𝒢.v752461 a X L₁ J f :=
      ⟨⟨w397415.1.1, fun l => ⟨hmono (by omega) (w397415.1.2 l).1, (w397415.1.2 l).2⟩⟩, w397415.2⟩
  have w701176 : ∀ l, 𝒢.w430408 a' X (L₁ + w353121 a' 6) J f v' (J / k) ∨
      ∃ y : (Option (Fin r) → Fin K) → 𝒢.K, y ≠ 0 ∧ ∑ m, y m * Ψ l m = 0 ∧ ∀ m, 𝒢.w799124 X
          (L₁ + w353121 a' 6) (y m) ∧
        logHeight₁ (𝒢.z.val (y m)) ≤ (card (Option (Fin r) → Fin K) * h + 1 : ℕ) * J ∧ ∀ i, v' i
            (y m) = 0 :=
    fun l => w313416 𝒢 a a' k h j₀ X L₁ r J ι (Option (Fin r) → Fin K) f v' (Ψ l) hk hka
      (by rw [hν]; exact w074350.trans w974735) (by rw [hν]; exact n1) w570428
      (w291717 L₁ _ (by omega) (by omega)) w018617 w353871 w598593 hcomm' (hΨ l) (w774704 l)
  by_cases hS : ∃ l : ι, 𝒢.w430408 a' X (L₁ + w353121 a' 6) J f v' (J / (k : ℝ))
  · left
    obtain ⟨l, n, f', w980278, w045178⟩ := hS
    refine ⟨n, f', ⟨⟨w980278.1.1, fun q => ⟨hmono (by omega) (w980278.1.2 q).1, (w980278.1.2 q).2⟩⟩, w980278.2⟩, ?_⟩
    rw [w403307 _ (L₁ + w353121 a' 6) (by omega) (by omega) fun q => (w980278.1.2 q).1] at w045178
    exact w831576 w098539 w045178
  · right
    simp only [not_exists] at hS
    have hrel := fun l => (w701176 l).resolve_left (hS l)
    choose Y w597482 w657156 w983480 using hrel
    let e := Fintype.equivFin (ι × (Option (Fin r) → Fin K))
    let y : Fin (card (ι × (Option (Fin r) → Fin K))) → 𝒢.K := fun q => Y (e.symm q).1 (e.symm q).2
    have w179842 := w397415.1.1
    have hB : card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) ≤ a' :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w179842)) (w809400.trans w974735)
    refine ⟨I, card (ι × (Option (Fin r) → Fin K)), y, w758730, ?_, fun q => ?_, ?_, fun l => ?_⟩
    · rw [Fintype.card_prod, hν]
      exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) hB
    · obtain ⟨hr, -, w961853⟩ := w983480 (e.symm q).1 (e.symm q).2
      refine ⟨hmono (by omega) hr, fun i => ?_⟩
      have hw : P *ᵥ (fun b => v b (y q)) = 0 := by
        funext i'
        have := w961853 i'
        simpa [v', Matrix.mulVec, dotProduct] using this
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero w331359 hw) i
    · calc ∑ q, logHeight₁ (𝒢.z.val (y q))
          = ∑ p : ι × (Option (Fin r) → Fin K), logHeight₁ (𝒢.z.val (Y p.1 p.2)) :=
            e.symm.sum_comp (fun p => logHeight₁ (𝒢.z.val (Y p.1 p.2)))
        _ ≤ ∑ p : ι × (Option (Fin r) → Fin K),
            ((card (Option (Fin r) → Fin K) * h + 1 : ℕ) : ℝ) * J :=
            Finset.sum_le_sum fun p _ => (w983480 p.1 p.2).2.1
        _ = ((card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) : ℕ) : ℝ) * J := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, hν]; push_cast; ring
        _ ≤ a' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) w513829
    · refine ⟨w165129 K (fun m => e (l, m)), w460927 K a' _ ?_ ?_, ?_, ?_⟩
      · simp only [Fintype.card_option, Fintype.card_fin]; exact w888237.trans w974735
      · simp only [Fintype.card_option, Fintype.card_fin]; exact w539055.trans w974735
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp (w597482 l)
        exact w664792 K _ y ⟨m, by simpa [y] using hm⟩
      · rw [w409478]
        simpa [y, Ψ, c, t, Fintype.prod_option] using w657156 l

end w439130.V.w121505
