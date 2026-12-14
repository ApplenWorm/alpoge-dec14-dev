module
public import P.M43285
public import P.M34407

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

private theorem w584920 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (B : Subalgebra R S) {x : S} (hx : x ∈ B) : IsIntegral B x := by
  simpa using isIntegral_algebraMap (R := B) (A := S) (x := ⟨x, hx⟩)

private theorem w598587 {F K : Type} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) {κ : Type} [Finite κ] (a : κ → K) (ha : ∀ k, a k ∈ A) {y : K} (hy : y ∈ A)
    (hy0 : y ≠ 0) {N : ℕ} (C : MvPolynomial (κ ⊕ Unit) F) (hC : C.totalDegree ≤ N) :
    y ^ N * aeval (Sum.elim a fun _ => y⁻¹) C ∈ A := by
  classical
  cases nonempty_fintype κ
  rw [C.as_sum, map_sum, Finset.mul_sum]
  refine A.sum_mem fun m hm => ?_
  have hmN : m (Sum.inr ()) ≤ N :=
    (Finsupp.le_degree (Sum.inr ()) m).trans ((le_totalDegree hm).trans hC)
  have w462571 : y ^ N * y⁻¹ ^ m (Sum.inr ()) = y ^ (N - m (Sum.inr ())) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hy0, one_pow,
      one_mul]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [show (∏ u : Unit, y⁻¹ ^ m (Sum.inr u)) = y⁻¹ ^ m (Sum.inr ()) from Fintype.prod_unique _]
  have hmul : y ^ N * (algebraMap F K (C.coeff m) *
        ((∏ k, a k ^ m (Sum.inl k)) * y⁻¹ ^ m (Sum.inr ()))) =
      algebraMap F K (C.coeff m) * (∏ k, a k ^ m (Sum.inl k)) * (y ^ N * y⁻¹ ^ m (Sum.inr ())) := by
    ring
  rw [hmul, w462571]
  exact A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.prod_mem fun k _ => A.pow_mem (ha k) _))
    (A.pow_mem hy _)

private theorem w591833 {F K : Type} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) {κ : Type} [Finite κ] (a : κ → K) (ha : ∀ k, a k ∈ A) {y : K} (hy : y ∈ A)
    (hy0 : y ≠ 0) {x : K} {N : ℕ} (W : Polynomial (MvPolynomial (κ ⊕ Unit) F)) (w939007 : W.Monic)
    (w292249 : ∀ j, (W.coeff j).totalDegree ≤ N)
    (hW : W.eval₂ (aeval (Sum.elim a fun _ => y⁻¹)).toRingHom x = 0) :
    IsIntegral A (y ^ N * x) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Polynomial K, P = W.map (aeval (Sum.elim a fun _ => y⁻¹)).toRingHom :=
    ⟨_, rfl⟩
  have w022361 : P.Monic := hP ▸ w939007.map _
  have hPx : P.eval x = 0 := by rw [hP, Polynomial.eval_map]; exact hW
  have w544475 : (P.scaleRoots (y ^ N)).Monic := (Polynomial.monic_scaleRoots_iff _).mpr w022361
  have hQ : (P.scaleRoots (y ^ N)).eval (y ^ N * x) = 0 := by
    rw [Polynomial.scaleRoots_eval_mul, hPx, mul_zero]
  have hlift : P.scaleRoots (y ^ N) ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    suffices h : (P.scaleRoots (y ^ N)).coeff j ∈ A from ⟨⟨_, h⟩, rfl⟩
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge j P.natDegree with hj | hj
    · obtain ⟨e, he⟩ : ∃ e, P.natDegree - j = e + 1 := ⟨P.natDegree - j - 1, by omega⟩
      have h1 : P.coeff j * (y ^ N) ^ (P.natDegree - j) = (y ^ N) ^ e * (y ^ N * P.coeff j) := by
        rw [he]; ring
      have h2 : y ^ N * P.coeff j ∈ A := by
        rw [hP, Polynomial.coeff_map]
        exact w598587 A a ha hy hy0 (W.coeff j) (w292249 j)
      rw [h1]
      exact A.mul_mem (A.pow_mem (A.pow_mem hy N) e) h2
    · rw [Nat.sub_eq_zero_of_le hj, pow_zero, mul_one]
      rcases hj.eq_or_lt with hj | hj
      · rw [← hj, w022361.coeff_natDegree]
        exact A.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
        exact A.zero_mem
  obtain ⟨q, w157193, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift w544475
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, w157193, hQ]⟩

theorem w045771 {G : ℕ → ℕ} (hint : v074912.Integral G) (E : w198150) (g : ℕ)
    {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.w889322 g c)
    (ha : E.w889322 g a) (hcard : Fintype.card κ + 1 ≤ g) {n g' : ℕ}
    (D : Basis (Fin (n + 1)) E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin (n + 1) → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (w029106 : f ≠ 0)
    (w557112 : ∀ I : Fin (n + 1) → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (w257099 : ∀ J : Fin n → Fin g', (Matrix.of (Fin.cons (fun i => D i s / s) fun i => w (J i) :
      Fin (n + 1) → Fin (n + 1) → E.K)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (w240261 : w854558 g E.y s⁻¹)
    (hyz : ∀ I : Fin (n + 1) → Fin g', w854558 g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹) :
    ∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ ∀ I : Fin (n + 1) → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  classical
  have hG : 0 < G g := by
    have hz : E.w889322 g (Sum.elim a fun _ : Unit => s⁻¹) :=
      ⟨hc.1, by rw [Fintype.card_sum, Fintype.card_unit]; exact hcard,
        by rintro (k | _); exacts [ha.2.2 k, w240261]⟩
    obtain ⟨W, w939007, w040182, -, hW⟩ := hint E g γ (κ ⊕ Unit) c _ s⁻¹ hc hz w240261
      (w584920 _ (Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩))
    refine lt_of_lt_of_le (Nat.pos_of_ne_zero fun h0 => ?_) w040182
    rw [Polynomial.eq_one_of_monic_natDegree_zero w939007 h0, Polynomial.eval₂_one] at hW
    exact one_ne_zero hW
  have hw' : ∀ j, ∃ (m : ℕ) (r u : Fin m → E.K), (∀ i, r i ∈ Algebra.adjoin (gen c) (Set.range a)) ∧
      (∀ i, u i ∈ Algebra.adjoin (gen c) (Set.range a)) ∧ w j = ∑ i, r i • fun l => D l (u i) := by
    intro j
    obtain ⟨m, r, v, w573381⟩ := Submodule.mem_span_set'.mp (hw j)
    choose u hu huv using fun i => (v i).2
    refine ⟨m, fun i => r i, u, fun i => (r i).2, hu, ?_⟩
    rw [← w573381]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← huv i]
    rfl
  choose m r u hr hu w830558 using hw'
  let S : Set E.K := Set.range c ∪ Set.range a ∪ {s} ∪
    Set.range (fun I : Fin (n + 1) → Fin g' => (Matrix.of fun i => w (I i)).det / f) ∪
    Set.range (fun J : Fin n → Fin g' =>
      (Matrix.of (Fin.cons (fun i => D i s / s) fun i => w (J i) :
        Fin (n + 1) → Fin (n + 1) → E.K)).det / f) ∪
    Set.range (fun p : (j : Fin g') × Fin (m j) => r p.1 p.2) ∪
    Set.range (fun p : (j : Fin g') × Fin (m j) => u p.1 p.2)
  have w704948 : S.Finite := by
    simp only [S]
    exact ((((((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_singleton _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)
  have hSA : ∀ x ∈ S, x ∈ Algebra.adjoin (gen c) (Set.range a) := by
    rintro x ((((((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl) | ⟨I, rfl⟩) | ⟨J, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · exact Subalgebra.algebraMap_mem _
        (⟨c i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : gen c)
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
    · exact hs
    · exact w557112 I
    · exact w257099 J
    · exact hr p.1 p.2
    · exact hu p.1 p.2
  have w292845 : Algebra.adjoin ℚ S ≤ (Algebra.adjoin (gen c) (Set.range a)).restrictScalars ℚ :=
    Algebra.adjoin_le fun x hx => (Subalgebra.mem_restrictScalars _).mpr (hSA x hx)
  have hFG : (Algebra.adjoin ℚ S).FG := Subalgebra.fg_def.mpr ⟨S, w704948, rfl⟩
  have w358665 : Algebra.adjoin ℚ (Set.range c ∪ Set.range a) ≤ Algebra.adjoin ℚ S :=
    Algebra.adjoin_mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have w748681 : ∀ x ∈ Algebra.adjoin (gen c) (Set.range a),
      x ∈ IntermediateField.adjoin ℚ (Set.range c ∪ Set.range a) := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
    | algebraMap q => exact IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left q.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hK' : ∀ x : E.K, ∃ p ∈ Algebra.adjoin ℚ S, ∃ q ∈ Algebra.adjoin ℚ S, x = p / q := by
    intro x
    obtain ⟨p, hp, q, hq, rfl⟩ := hK x
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (w748681 p hp)
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (w748681 q hq)
    exact ⟨p₁ * q₂, mul_mem (w358665 hp₁) (w358665 hq₂), p₂ * q₁, mul_mem (w358665 hp₂) (w358665 hq₁),
      div_div_div_eq _ _ _ _⟩
  have w945463 : ∀ j, w j ∈ Submodule.span (Algebra.adjoin ℚ S)
      {y | ∃ u ∈ Algebra.adjoin ℚ S, y = fun i => D i u} := by
    intro j
    rw [w830558 j]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hri : r j i ∈ Algebra.adjoin ℚ S := Algebra.subset_adjoin (Or.inl (Or.inr ⟨⟨j, i⟩, rfl⟩))
    have hui : u j i ∈ Algebra.adjoin ℚ S := Algebra.subset_adjoin (Or.inr ⟨⟨j, i⟩, rfl⟩)
    exact Submodule.smul_mem _ (⟨r j i, hri⟩ : Algebra.adjoin ℚ S)
      (Submodule.subset_span ⟨u j i, hui, rfl⟩)
  obtain ⟨N₀, -, hN₀⟩ := w469155 E.K n g' D (Algebra.adjoin ℚ S) hFG hK' w s f w945463
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))) hs0 w029106
    (fun I => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inr ⟨I, rfl⟩)))))
    (fun J => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨J, rfl⟩))))
  refine ⟨G g, hG, le_rfl, fun I => ?_⟩
  by_cases hy0 : (Matrix.of fun i => w (I i)).det / f = 0
  · rw [hy0, zero_pow hG.ne', zero_div]
    exact isIntegral_zero
  have hz : E.w889322 g (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹) :=
    ⟨hc.1, by rw [Fintype.card_sum, Fintype.card_unit]; exact hcard,
      by rintro (k | _); exacts [ha.2.2 k, hyz I]⟩
  have hAB : ∀ x ∈ Algebra.adjoin (gen c) (Set.range a),
      x ∈ Algebra.adjoin (gen c)
        (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹)) :=
    fun x hx => Algebra.adjoin_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩) hx
  have hint' : IsIntegral (Algebra.adjoin (gen c)
      (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹))) s⁻¹ := by
    let φ : Algebra.adjoin ℚ S →+* Algebra.adjoin (gen c)
        (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹)) :=
      { toFun := fun x => ⟨x, hAB _ (w292845 x.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h1 : IsIntegral (Algebra.adjoin (gen c)
        (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹)))
        (((Matrix.of fun i => w (I i)).det / f) ^ N₀ / s) := by
      obtain ⟨p, w527694, hp⟩ := hN₀ I
      refine ⟨p.map φ, w527694.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp
    have h2 : s⁻¹ = ((Matrix.of fun i => w (I i)).det / f)⁻¹ ^ N₀ *
        (((Matrix.of fun i => w (I i)).det / f) ^ N₀ / s) := by
      have key : ∀ t : E.K, t ≠ 0 → s⁻¹ = t⁻¹ ^ N₀ * (t ^ N₀ / s) := fun t ht => by
        rw [div_eq_mul_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, one_mul]
      exact key _ hy0
    rw [h2]
    have w310462 : ((Matrix.of fun i => w (I i)).det / f)⁻¹ ∈ Algebra.adjoin (gen c)
        (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹)) :=
      Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩
    exact ((w584920 _ w310462).pow _).mul h1
  obtain ⟨W, w939007, -, w292249, hW⟩ := hint E g γ (κ ⊕ Unit) c _ s⁻¹ hc hz w240261 hint'
  rw [div_eq_mul_inv]
  exact w591833 (Algebra.adjoin (gen c) (Set.range a)) a
    (fun k => Algebra.subset_adjoin ⟨k, rfl⟩) (w557112 I) hy0 W w939007
    (fun j => (w292249 j).1) hW

end w618655

end w387988.w607049
