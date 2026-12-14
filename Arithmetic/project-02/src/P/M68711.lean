module
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w430892.w067768
open MvPolynomial w439130.V.w618655

section Count
variable {σ : Type} [Fintype σ] {e : ℕ}

private def v454453 (v : σ → Fin (e + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => v i

private theorem w482652 {H : MvPolynomial σ ℤ} (hH : v992012 e H) {a : σ →₀ ℕ} (ha : a ∈ H.support) :
    ∃ v : σ → Fin (e + 1), v454453 v = a :=
  ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
    Finsupp.ext fun i => by simp [v454453]⟩

private theorem w775949 {H : MvPolynomial σ ℤ} (hH : v992012 e H) (a : σ →₀ ℕ) :
    (H.coeff a).natAbs ≤ 2 ^ e := by
  by_cases ha : a ∈ H.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
  · simp [notMem_support_iff.1 ha]

private theorem w467161 {H H' : MvPolynomial σ ℤ} (hH : v992012 e H) (w837062 : v992012 e H')
    (h : ∀ v : σ → Fin (e + 1), H.coeff (v454453 v) = H'.coeff (v454453 v)) : H = H' := by
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := w482652 hH ha
    exact h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := w482652 w837062 ha'
    exact h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem w846641 {H : MvPolynomial σ ℤ} (hH : v992012 e H) (v : σ → Fin (e + 1)) :
    H.coeff (v454453 v) ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have := w775949 hH (v454453 v)
  exact Finset.mem_Icc.2 (abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this))

private theorem w998951 (σ : Type) [Fintype σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | v992012 e H}.Finite :=
  Set.Finite.of_injOn (f := fun H v => H.coeff (v454453 v))
    (t := Set.univ.pi fun _ : σ → Fin (e + 1) => (Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) : Set ℤ))
    (fun H hH v _ => w846641 hH v) (fun H hH H' w837062 h => w467161 hH w837062 (congrFun h))
    (Set.Finite.pi fun _ => Finset.finite_toSet _)

private theorem w979340 :
    (w998951 σ e).toFinset.card ≤ (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  calc (w998951 σ e).toFinset.card
      ≤ (Fintype.piFinset fun _ : σ → Fin (e + 1) => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).card := by
        refine Finset.card_le_card_of_injOn (fun H v => H.coeff (v454453 v)) (fun H hH => ?_)
          (fun H hH H' w837062 h => ?_)
        · exact Fintype.mem_piFinset.2 fun v => w846641 ((Set.Finite.mem_toFinset (w998951 σ e)).1 hH) v
        · exact w467161 ((Set.Finite.mem_toFinset (w998951 σ e)).1 hH) ((Set.Finite.mem_toFinset (w998951 σ e)).1 w837062)
            (congrFun h)
    _ = (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Int.card_Icc]
        congr 1
        have h : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
        rw [h]
        omega

end Count

section Roots
variable {τ K : Type} [Fintype τ] [Field K]

private def w809924 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  Polynomial.map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom (optionEquivLeft ℤ τ H)

private theorem w229728 (y : τ → K) (x : K) (H : MvPolynomial (Option τ) ℤ) :
    (w809924 y H).eval x = aeval (fun o : Option τ => o.elim x y) H := by
  have : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom
      (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom).comp (optionEquivLeft ℤ τ).toAlgHom.toRingHom) =
      (aeval fun o : Option τ => o.elim x y).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun o => ?_
    cases o <;> simp
  exact RingHom.congr_fun this H

private theorem w878682 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) :
    (w809924 y H).natDegree ≤ H.totalDegree :=
  Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft (p := H)).trans_le (degreeOf_le_totalDegree H none))

private theorem w593318 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option τ) ℤ} (hH : H ≠ 0) : w809924 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.1 (hy.restrictScalars (RingHom.injective_int (algebraMap ℤ ℚ)))
  exact (Polynomial.map_ne_zero_iff hinj).2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 hH)

end Roots

private theorem v708517 {G : ℕ → ℕ} (hG : w767388 G) {c m : ℕ} (hc : c ≤ m) :
    (2 * 2 ^ m + 1) ^ (m + 1) ^ (c + 1) * m ≤ G^[3] m := by
  set a := G m
  have h1 : (m + 2) ^ (m + 2) ≤ a := hG.2 m
  have hbase : 2 * 2 ^ m + 1 ≤ a := by
    have : 2 ^ (m + 2) ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_left (by omega) _
    have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    have h5 : 0 < 2 ^ m := by positivity
    omega
  have w354342 : (m + 1) ^ (c + 1) ≤ a :=
    ((Nat.pow_le_pow_right (by omega) (by omega : c + 1 ≤ m + 2)).trans
      (Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) _)).trans h1
  have hm : m ≤ a := ((Nat.le_self_pow (by omega : m + 2 ≠ 0) (m + 2)).trans' (by omega : m ≤ m + 2)).trans h1
  have hpos : 0 < a := by omega
  have w547274 : ∀ b, b ≤ G b := fun b =>
    ((Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans' (by omega : b ≤ b + 2)).trans (hG.2 b)
  calc (2 * 2 ^ m + 1) ^ (m + 1) ^ (c + 1) * m ≤ a ^ a * a :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hpos w354342)) hm
    _ = a ^ (a + 1) := by rw [pow_succ]
    _ ≤ (a + 2) ^ (a + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G a := hG.2 a
    _ ≤ G (G a) := w547274 _
    _ = G^[3] m := rfl

theorem w744959 {G : ℕ → ℕ} (hG : w767388 G) {τ K : Type} [Fintype τ] [Field K] [CharZero K]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hτ : Fintype.card τ ≤ m) :
    ∃ S : Finset K, S.card ≤ G^[3] m ∧ ∀ x, w854558 m y x → x ∈ S := by
  classical
  set B := (w998951 (Option τ) m).toFinset
  refine ⟨B.biUnion fun H => (w809924 y H).roots.toFinset, ?_, ?_⟩
  · calc (B.biUnion fun H => (w809924 y H).roots.toFinset).card
        ≤ ∑ H ∈ B, (w809924 y H).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ B, m := Finset.sum_le_sum fun H hH =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            ((w878682 y H).trans ((Set.Finite.mem_toFinset (w998951 (Option τ) m)).1 hH).1))
      _ = B.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * 2 ^ m + 1) ^ (m + 1) ^ (Fintype.card τ + 1) * m := by
          refine Nat.mul_le_mul_right _ ?_
          simpa [Fintype.card_option] using w979340 (σ := Option τ) (e := m)
      _ ≤ G^[3] m := v708517 hG hτ
  · rintro x ⟨H, w713276, hb, w000881⟩
    refine Finset.mem_biUnion.2 ⟨H, (Set.Finite.mem_toFinset (w998951 (Option τ) m)).2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (w593318 hy w713276), Polynomial.IsRoot,
      w229728]
    exact w000881

end w387988.w430892.w067768
