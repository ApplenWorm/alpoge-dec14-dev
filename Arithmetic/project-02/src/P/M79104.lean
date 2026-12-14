module

public import P.M31523

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open w439130.w966260.w930355 (v721114 w526300)
open Fintype (card)

private theorem v013988 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) (y : z.A) :
    z.val y = z.φ y := by
  simp [w439130.V.v294081.val]

private theorem w724681 {K F α β : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)
    (P : Matrix α β z.A) : (P.map z.A.subtype).map z.val = P.map z.φ := by
  ext i k
  exact v013988 z (P i k)

private theorem w307300 {K F α β γ : Type} [Field K] [Field F] [Fintype β]
    (z : w439130.V.v294081 K F) (M : Matrix α β K) (N : Matrix β γ K) (hM : ∀ i k, M i k ∈ z.A)
    (hN : ∀ k l, N k l ∈ z.A) :
    (M * N).map z.val = M.map z.val * N.map z.val := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α β z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  obtain ⟨N', rfl⟩ : ∃ N' : Matrix β γ z.A, N'.map z.A.subtype = N :=
    ⟨Matrix.of fun i k => ⟨N i k, hN i k⟩, rfl⟩
  rw [← Matrix.map_mul, w724681, w724681, w724681, Matrix.map_mul]

private theorem w722807 {K F α : Type} [Field K] [Field F] [Fintype α] [DecidableEq α]
    (z : w439130.V.v294081 K F) (M : Matrix α α K) (hM : ∀ i k, M i k ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α α z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  have h1 : (M'.map z.A.subtype).det = z.A.subtype M'.det := (RingHom.map_det _ _).symm
  rw [h1, w724681]
  exact (v013988 z _).trans (RingHom.map_det _ _)

private theorem w635405 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) (c : ℤ) :
    z.val (c : K) = c := by
  have h := v013988 z (c : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem v767216 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) :
    z.val (0 : K) = 0 := by
  simpa using w635405 z 0

private theorem w176047 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {x : K}
    (hx : x ∈ z.A) (c : ℤ) : z.val (x + c) = z.val x + c := by
  have h := v013988 z (⟨x, hx⟩ + c)
  rw [map_add, map_intCast, ← v013988 z ⟨x, hx⟩] at h
  simpa using h

private theorem w335867 {σ : Type} (P R : MvPolynomial σ ℤ) :
    w526300 (P + R) ≤ w526300 P + w526300 R := by
  classical
  unfold w526300
  calc ∑ d ∈ (P + R).support, ((P + R).coeff d).natAbs
      ≤ ∑ d ∈ P.support ∪ R.support, ((P + R).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ d ∈ P.support ∪ R.support, ((P.coeff d).natAbs + (R.coeff d).natAbs) :=
        Finset.sum_le_sum fun d _ => by simpa using Int.natAbs_add_le (P.coeff d) (R.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]
        · refine (Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]

private theorem w084643 {σ τ : Type} (s : Finset τ) (P : τ → MvPolynomial σ ℤ) :
    w526300 (∑ t ∈ s, P t) ≤ ∑ t ∈ s, w526300 (P t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [w526300]
  · intro t s ht ih
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (w335867 _ _).trans (Nat.add_le_add_left ih _)

private theorem w289370 {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    w526300 (MvPolynomial.monomial d c) ≤ c.natAbs := by
  classical
  unfold w526300
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial]
    simp [hc]

private theorem w218220 {σ : Type} (i : σ) (c : ℤ) :
    w526300 (MvPolynomial.C c * MvPolynomial.X i) ≤ c.natAbs := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.C_mul_X_pow_eq_monomial]
  exact w289370 _ _

private theorem w912487 {σ : Type} (i k : σ) :
    w526300 (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial σ ℤ) ≤ 1 := by
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact w289370 _ _

private theorem w162380 {σ : Type} (c : ℤ) :
    w526300 (MvPolynomial.C c : MvPolynomial σ ℤ) ≤ c.natAbs := by
  rw [MvPolynomial.C_apply]
  exact w289370 _ _

private theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem w162049 {t L X : ℕ} (ht : t ≤ L) (hX : 2 ≤ X) : 2 ^ t ≤ X ^ size L := by
  have h1 : L ≤ size L := by
    unfold size
    exact ((Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le)
  exact (Nat.pow_le_pow_right two_pos (ht.trans h1)).trans (Nat.pow_le_pow_left hX _)

private theorem w366709 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)

private theorem w594278 (𝒢 : Germ ℚ) {a X L L' k k' : ℕ} (h : 𝒢.w131981 a X L k) (hL : a ≤ L')
    (hle : L' + w353121 a k' ≤ L + w353121 a k) : 𝒢.w131981 a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, hL, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (w666759 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (w666759 hle))⟩⟩

private theorem w232662 (a : ℕ) : w353121 a 3 + w353121 a 1 + w353121 a 2 + w353121 a 1 ≤ w353121 a 5 := by
  unfold w353121
  set c := 1000 * (a + 1)
  have hc : 4 ≤ c := by omega
  have h2 : 4 ≤ c ^ 2 := hc.trans (Nat.le_self_pow (by norm_num) c)
  have h13 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have h23 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : c ^ 5 = c ^ 2 * c ^ 3 := by ring
  rw [e, pow_one]
  nlinarith

private theorem w874242 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : w353121 a k ≤ w353121 a k' :=
  Nat.pow_le_pow_right (by positivity) h

private theorem w781718 (w064394 : w311652) (𝒢 : Germ ℚ) {X L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X)
    (hL : L ≤ L') (h : 𝒢.w799124 X L f) : 𝒢.w799124 X L' f :=
  (w064394 ℚ 𝒢 0 X L).1 X L' f hX le_rfl hL h

private theorem w510420 (w064394 : w311652) (𝒢 : Germ ℚ) {a X L : ℕ} {ι : Type} [Fintype ι]
    (y : ι → 𝒢.K) (c : ι → ℤ) (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) (hcard : card ι ≤ 2 ^ a)
    (hy : ∀ i, 𝒢.w799124 X L (y i)) (hc : ∑ i, (c i).natAbs ≤ 2 ^ L) :
    𝒢.w799124 X (L + w353121 a 1) (∑ i, y i * (c i : 𝒢.K)) := by
  have hS : v721114 X (size L) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) := by
    refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
    · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans
        ((by norm_num : 1 ≤ 2).trans (w366709 L))
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · exact (w084643 _ _).trans ((Finset.sum_le_sum fun i _ => w218220 i (c i)).trans
        (hc.trans (w162049 le_rfl hX)))
  have h := (w064394 ℚ 𝒢 a X L).2.2.2.1 ι y _ hs w073567 hX hcard hy hS
  simpa [mul_comm] using h

private theorem w665878 (w064394 : w311652) (𝒢 : Germ ℚ) {a X L : ℕ} {μ : Type} [Fintype μ]
    (y z : μ → 𝒢.K) (c : ℤ) (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) (hcard : 2 * card μ ≤ 2 ^ a)
    (hy : ∀ k, 𝒢.w799124 X L (y k)) (hz : ∀ k, 𝒢.w799124 X L (z k)) (hc : card μ + c.natAbs ≤ 2 ^ L) :
    𝒢.w799124 X (L + w353121 a 1) (∑ k, y k * z k + c) := by
  have hS : v721114 X (size L) (∑ k, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) +
      MvPolynomial.C c : MvPolynomial (μ ⊕ μ) ℤ) := by
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (w366709 L)
      simp
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · refine (w335867 _ _).trans (le_trans ?_ (hc.trans (w162049 le_rfl hX)))
      refine Nat.add_le_add ((w084643 _ _).trans ?_) (w162380 c)
      refine (Finset.sum_le_sum fun k _ => w912487 _ _).trans ?_
      simp
  have hyz : ∀ i, 𝒢.w799124 X L (Sum.elim y z i) := fun i => by cases i <;> simp [hy, hz]
  have h := (w064394 ℚ 𝒢 a X L).2.2.2.1 (μ ⊕ μ) (Sum.elim y z) _ hs w073567 hX
    (by simpa [Fintype.card_sum, two_mul] using hcard) hyz hS
  simpa using h

theorem w454172 : w382028 := by
  intro w064394 w149453 w194125 w828635 𝒢 a X L j h κ ν _ _ v Ψ w743911 ha hj w736018 hΨ hH
  obtain ⟨m, B, w711618, w148938, w081617⟩ := hH
  have w462571 : card ν ≤ card ν ^ 2 ∧ card ν ^ 2 ≤ card ν ^ 4 := by
    rcases Nat.eq_zero_or_pos (card ν) with h0 | h0
    · simp [h0]
    · exact ⟨Nat.le_self_pow (by norm_num) _, Nat.pow_le_pow_right h0 (by norm_num)⟩
  have hna : card ν ≤ a := by linarith [w462571.1, w462571.2]
  have w158765 : a < 2 ^ a := Nat.lt_two_pow_self
  have hs : 𝒢.s ≤ a := w743911.1
  have w073567 : a ≤ L := w743911.2.1
  have hX : 2 ≤ X := w743911.2.2.1
  have w128125 := w232662 a
  have w840424 : 𝒢.w131981 a X L 4 :=
    w594278 𝒢 w743911 w073567 (Nat.add_le_add_left (w874242 a (by norm_num)) L)
  have w870891 : 𝒢.w131981 a X (L + w353121 a 3 + w353121 a 1) 2 := w594278 𝒢 w743911 (by omega) (by omega)
  obtain ⟨w165912, m', ℓ, hlen, w349019, hli, w477261⟩ := w828635 𝒢 a X L j κ ν v Ψ w840424 hna hj w736018 hΨ
  have hmm : m' = m := by
    have e1 := finrank_span_eq_card hli
    have e2 := finrank_span_eq_card w711618
    rw [w477261] at e1
    rw [w148938] at e2
    simpa using e1.symm.trans e2
  subst hmm
  have hmn : m' ≤ card ν := by simpa using w711618.fintype_card_le_finrank
  set R : Matrix (Fin m') ν 𝒢.K := Matrix.of fun i l => w415962 v (ℓ i) (Ψ l) with w726349
  have w445707 : ∀ i l, 𝒢.w799124 X (L + w353121 a 3) (R i l) := fun i l => w165912 (ℓ i) (hlen i).le l
  have hRA : ∀ i l, R i l ∈ 𝒢.z.A := fun i l => (w445707 i l).1
  obtain ⟨T, hRT⟩ : ∃ T : Matrix (Fin m') (Fin m') ℚ, R.map 𝒢.z.val = T * B := by
    have hc : ∀ i, ∃ c : Fin m' → ℚ, ∑ k, c k • B.row k = (R.map 𝒢.z.val) i := fun i => by
      rw [← Submodule.mem_span_range_iff_exists_fun, w148938, ← w477261]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using hc
    refine ⟨Matrix.of c, ?_⟩
    ext i l
    rw [← hc i]
    simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
  have w105281 : T.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, w251034⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    have h1 : c ᵥ* R.map 𝒢.z.val = 0 := by
      rw [hRT, ← Matrix.vecMul_vecMul, w251034, Matrix.zero_vecMul]
    rw [← h1]
    ext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, w726349]
  obtain ⟨𝒬, w954316, w384668, hw⟩ := w194125 ν m' B w711618
  have w630996 : card ν ≤ 2 ^ a := by omega
  have key : ∀ Q ∈ 𝒬, IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det ∧ ∀ i l,
      ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l ∈ 𝒢.z.A ∧
      𝒢.z.val (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l) = ((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l ∧
      ∀ c : ℤ, c.natAbs ≤ 1 →
        𝒢.w799124 X (L + w353121 a 5) (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l + c) := by
    intro Q hQ
    obtain ⟨hQb, w166718, -⟩ := w384668 Q hQ
    have hsum : ∀ k, ∑ l, (Q l k).natAbs ≤ 2 ^ (L + w353121 a 3) := fun k => by
      calc ∑ l, (Q l k).natAbs ≤ ∑ _l : ν, 2 ^ (3 * card ν ^ 2) :=
            Finset.sum_le_sum fun l _ => by
              have h1 := hQb l k
              rw [Int.abs_eq_natAbs] at h1
              exact_mod_cast h1
        _ = card ν * 2 ^ (3 * card ν ^ 2) := by simp
        _ ≤ 2 ^ card ν * 2 ^ (3 * card ν ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (card ν + 3 * card ν ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (L + w353121 a 3) := Nat.pow_le_pow_right two_pos (by linarith [w462571.1, w462571.2])
    have w015760 : ∀ i k, 𝒢.w799124 X (L + w353121 a 3 + w353121 a 1) ((R * Q.map ((↑) : ℤ → 𝒢.K)) i k) :=
      fun i k => by
        have h1 := w510420 w064394 𝒢 (R i) (fun l => Q l k) hs (by omega) hX w630996
          (fun l => w445707 i l) (hsum k)
        simpa [Matrix.mul_apply] using h1
    obtain ⟨-, w352500, w922688⟩ :=
      (w149453 ℚ 𝒢 a X _ w870891).2.1 (Fin m') _ (by simpa using hmn.trans hna) w015760
    have w091560 : ∀ i k, (R * Q.map ((↑) : ℤ → 𝒢.K)) i k ∈ 𝒢.z.A := fun i k => (w015760 i k).1
    have w573474 : (R * Q.map ((↑) : ℤ → 𝒢.K)).map 𝒢.z.val =
        R.map 𝒢.z.val * Q.map ((↑) : ℤ → ℚ) := by
      rw [w307300 𝒢.z R (Q.map ((↑) : ℤ → 𝒢.K)) hRA (fun l k => intCast_mem _ _)]
      congr 1
      ext l k
      simp [w635405]
    have w557112 : IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have h1 := w722807 𝒢.z _ w091560
      rw [h0, v767216, w573474, hRT, Matrix.mul_assoc, Matrix.det_mul] at h1
      exact mul_ne_zero w105281 w166718 h1.symm
    have w741248 : ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R).map 𝒢.z.val =
        (B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B := by
      rw [w307300 _ _ _ (fun i k => (w352500 i k).1) hRA, w922688, w573474, hRT,
        Matrix.mul_assoc T B, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 w105281)]
    refine ⟨w557112, fun i l => ⟨?_, congrFun (congrFun w741248 i) l, fun c hc => ?_⟩⟩
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (w352500 i k).1 (hRA k l)
    · have w672386 : card (Fin m') + c.natAbs ≤ 2 ^ (L + w353121 a 3 + w353121 a 1 + w353121 a 2) := by
        have h1 : card ν + 1 ≤ 2 ^ card ν := Nat.lt_two_pow_self
        have h2 : 2 ^ card ν ≤ 2 ^ (L + w353121 a 3 + w353121 a 1 + w353121 a 2) :=
          Nat.pow_le_pow_right two_pos (by omega)
        simp only [Fintype.card_fin]
        omega
      have h1 := w665878 w064394 𝒢 (fun k => (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ i k)
        (fun k => R k l) c hs (by omega) hX
        (by simp only [Fintype.card_fin]; linarith [w462571.1, w462571.2]) (fun k => w352500 i k)
        (fun k => w781718 w064394 𝒢 (by omega) (by omega) (w445707 k l)) w672386
      rw [Matrix.mul_apply]
      exact w781718 w064394 𝒢 (by omega) (by omega) h1
  let e : 𝒬 × Fin m' × ν → ℚ := fun t => ((B * t.1.1.map ((↑) : ℤ → ℚ))⁻¹ * B) t.2.1 t.2.2
  let c : 𝒬 × Fin m' × ν → ℤ := fun t => if e t = 0 then 1 else 0
  let g : 𝒬 × Fin m' × ν → 𝒢.K :=
    fun t => ((R * t.1.1.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) t.2.1 t.2.2 + c t
  have w617295 : ∀ t, 𝒢.z.val (g t) = if e t = 0 then 1 else e t := by
    intro t
    obtain ⟨-, w023342⟩ := key t.1.1 t.1.2
    rw [w176047 _ (w023342 _ _).1, (w023342 _ _).2.1]
    change e t + ((c t : ℤ) : ℚ) = _
    by_cases he : e t = 0 <;> simp [c, he]
  have hc1 : ∀ t, (c t).natAbs ≤ 1 := fun t => by
    simp only [c]
    split_ifs <;> simp
  have w346771 : 0 ≤ w495671 B := logHeight_nonneg _
  refine ⟨card (𝒬 × Fin m' × ν), g ∘ (Fintype.equivFin _).symm, ⟨?_, fun k => ⟨?_, ?_⟩⟩,
    fun k => ?_, fun w => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    have h1 : 𝒬.card * (m' * card ν) ≤ (2 * card ν ^ 2 + 2) * (card ν * card ν) :=
      Nat.mul_le_mul w954316 (Nat.mul_le_mul_right _ hmn)
    nlinarith [w462571.1, w462571.2]
  · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
    exact ((key t.1.1 t.1.2).2 t.2.1 t.2.2).2.2 (c t) (hc1 t)
  · rw [Function.comp_apply, w617295]
    split_ifs with he
    · exact one_ne_zero
    · exact he
  · rw [Function.comp_apply, w617295]
    split_ifs with he
    · rw [logHeight₁_one]
      have h5 : (0 : ℝ) ≤ 5 * (card ν : ℝ) ^ 3 := by positivity
      linarith [w346771.trans w081617]
    · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
      exact ((w384668 t.1.1 t.1.2).2.2 t.2.1 t.2.2).trans (by linarith)
  · obtain ⟨Q, hQ, w662433, w722611⟩ := hw w
    obtain ⟨w557112, w023342⟩ := key Q hQ
    refine ⟨m', (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R, Q, hmn, fun x hx => ?_, fun i => ?_,
      fun i l => ?_, w722611⟩
    · rw [← w349019, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨d, rfl⟩ := hx
      have hd : (∑ i, d i • (w415962 v (ℓ i) ∘ Ψ)) = d ᵥ* R := by
        ext l
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, w726349]
      rw [hd, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc R,
        Matrix.mul_nonsing_inv_cancel_left _ _ w557112]
    · rw [← w148938, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => (B * Q.map ((↑) : ℤ → ℚ))⁻¹ i k, ?_⟩
      ext l
      rw [Function.comp_apply, (w023342 i l).2.1]
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
    · refine ⟨Fintype.equivFin _ (⟨Q, hQ⟩, i, l), c (⟨Q, hQ⟩, i, l), by simp [g], ?_⟩
      rw [Function.comp_apply, Equiv.symm_apply_apply, w617295]
      split_ifs with he
      · cases w <;> simp [w440787]
      · exact w662433 i l

end w439130.V.w121505
