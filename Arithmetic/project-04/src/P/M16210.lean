module
public import P.M63776
public import P.M60172
public import P.M06258
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328
open Polynomial w439130.V.w618655 w439130.V.v651840

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w450958.w586498 h hb, he⟩

private theorem w966798 {M : Type} [Field M] (p : M[X]) (a : M) (j : ℕ) :
    (p.comp (X + C a)).coeff j =
      ∑ k ∈ Finset.range (p.natDegree + 1), (k.choose j : M) * p.coeff k * a ^ (k - j) := by
  rw [← taylor_apply, taylor_coeff, hasseDeriv_apply, Polynomial.sum_over_range]
  · simp [eval_finsetSum, mul_comm]
  · simp

private def w556628 (n j : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j)

private theorem w152654 (n j : ℕ) : v992012 (3 * n + 2) (w556628 n j) := by
  have h : ∀ k ∈ Finset.range (n + 1), v992012 (2 * n + 1)
      (MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j) :
        MvPolynomial (Option ℕ) ℤ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : v992012 n (MvPolynomial.C (k.choose j : ℤ) : MvPolynomial (Option ℕ) ℤ) :=
      w450958.w191211 (by simpa using (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right two_pos hk'))
    have h1 := w450958.w248387 (w450958.w248387 hc (w450958.w721313 (some k)))
      (w450958.w266155 (w450958.w721313 (σ := Option ℕ) none) (k - j))
    exact w450958.w586498 (by omega) h1
  have := w450958.w418337 _ _ h
  exact w450958.w586498 (by simp; omega) this

private theorem w355295 {M : Type} [Field M] [CharZero M] (p : M[X]) (a : M) (j : ℕ) :
    MvPolynomial.aeval (fun o : Option ℕ => o.elim a p.coeff) (w556628 p.natDegree j) = (p.comp (X + C a)).coeff j := by
  rw [w966798, w556628, map_sum]
  simp [mul_comm, mul_left_comm]

private theorem w590140 {E : w198150} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g') (hw : E.w889322 g w) :
    E.w889322 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => w968506 h (hw.2.2 l)⟩

private theorem w501722 {G : ℕ → ℕ} (hG : w767388 G) (hA : v074912.w353828 G) {E : w198150} {g : ℕ} {u v : E.K}
    (hu : w854558 g E.y u) (w573381 : w854558 g E.y v) : w854558 (G (G g)) E.y (u / v) := by
  rw [div_eq_mul_inv]
  exact (hA E (G g) u v⁻¹ (w968506 (hG.v269580 g).le hu) (hA E g v v w573381 w573381).2.2.2.1).2.1

private theorem w452826 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 3 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 3 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w554707 {M : Type} [Field M] [CharZero M] {K₀ : IntermediateField ℚ M} {a c : M} {N : ℕ}
    (hai : IsIntegral K₀ a) (w795580 : (minpoly K₀ a).natDegree < N) (hc : c ∈ IntermediateField.adjoin K₀ {a}) :
    IsIntegral K₀ c ∧ (minpoly K₀ c).natDegree < N := by
  have : FiniteDimensional K₀ (IntermediateField.adjoin K₀ {a}) := IntermediateField.adjoin.finiteDimensional hai
  have : Module.Free K₀ (IntermediateField.adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  refine ⟨(IntermediateField.isIntegral_iff (x := (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _), ?_⟩
  calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a})).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank K₀ (IntermediateField.adjoin K₀ {a}) := minpoly.natDegree_le _
    _ < N := (IntermediateField.adjoin.finrank hai).trans_lt w795580

private theorem w034037 {E : w198150} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L : Set E.K} {b b' : ℕ} (h : b ≤ b') (hD : w014991 E O strict D L b') : w014991 E O strict D L b :=
  fun f hf hs => hD f hf (w968506 h hs)

private theorem w917049 (simple : w157996) (w560302 : w691154) (w305471 : w878579) {G : ℕ → ℕ}
    (hG : w767388 G) (w727006 : v074912.v602443 G) (w432456 : w810085 G) (w159613 : w761419 G) (E : w198150) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (hO : ∀ q : ℚ, (q : E.K) ∈ O) {g : ℕ} {γ : Type} [Fintype γ] (c : γ → E.K)
    (hc : E.w889322 g c) (strict : Prop) (D : Derivation ℚ E.K E.K) (n : ℕ) :
    ∀ b, g ≤ b → w014991 E O strict D (gen c) ((G^[5])^[n] b) → ∀ x, w854558 b E.y x → IsIntegral (gen c) x →
      (minpoly (gen c) x).natDegree ≤ n → w352120 O strict D x := by
  classical
  induction n with
  | zero =>
    intro b _ _ x _ hxi hN
    have := minpoly.natDegree_pos hxi
    omega
  | succ n ih =>
  intro b hb hD x hxb hxi hN
  have hL : ∀ k ≤ 5, ∀ f ∈ gen c, w854558 (G^[k] b) E.y f → w352120 O strict D f := by
    intro k hk
    refine w034037 ?_ hD
    rw [← Function.iterate_mul]
    exact hG.w324033 (by nlinarith) le_rfl
  have hD' : w014991 E O strict D (gen c) ((G^[5])^[n] (G^[5] b)) := by
    rwa [← Function.iterate_succ_apply]
  have w957859 : g ≤ G^[5] b := hb.trans (hG.w016201 5 b)
  obtain ⟨w285842, hcoeff⟩ := w159613 E b γ c x (w590140 hb hc) hxb hxi.isAlgebraic
  by_cases hx0 : x = 0
  · exact hx0 ▸ w112430 O strict D
  set K₀ := gen c with hK₀
  set F := (minpoly K₀ x).map (algebraMap K₀ E.K) with hF
  have hFc : ∀ k, w854558 (G b) E.y (F.coeff k) := fun k => by
    rw [hF, coeff_map]
    exact hcoeff k
  have w379302 : ∀ k, F.coeff k ∈ K₀ := fun k => by
    rw [hF, coeff_map]
    exact Subtype.prop _
  have w295639 : F.Monic := (minpoly.monic hxi).map _
  have w591794 : F.natDegree = (minpoly K₀ x).natDegree := natDegree_map _
  have w833937 : x ∈ F.roots :=
    (mem_roots w295639.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, w845738⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase w833937).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ E.K))
    rw [← hF, w845738] at h
    exact (Multiset.nodup_cons.1 h).1
  have w736285 : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic w295639
    rwa [w845738, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases w965006 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine w797133 simple w560302 O strict D x R hx0 hxR w965006 fun i j => ?_
    rw [← w736285]
    exact w503132 O strict D F i j fun _ _ =>
      hL 3 (by norm_num) _ (K₀.div_mem (w379302 i) (w379302 j)) (w501722 hG w727006.1 (hFc i) (hFc j))
  simp only [not_forall, not_le] at w965006
  obtain ⟨y₁, w585051, hy₁⟩ := w965006
  obtain ⟨y₀, w849833, w068668⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 w585051⟩
  rw [Multiset.mem_toFinset] at w849833
  have w855199 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => w068668 y (Multiset.mem_toFinset.2 hy)
  have w179607 : y₀ ≠ x := fun h => hxR (h ▸ w849833)
  have hlt : O.valuation (x - y₀) < O.valuation x := (w855199 y₁ w585051).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := w305471 E.K O hO x y₀ R w849833 w179607 w855199
  rw [← w736285] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have w579870 : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hsa : w854558 (G^[4] b) E.y a := by
    have hP0 : derivative F ≠ 0 := by
      rw [hF, derivative_map]
      exact (Polynomial.map_ne_zero_iff (algebraMap K₀ E.K).injective).2 w579870
    have hPc : ∀ k, w854558 (G^[3] b) E.y ((derivative F).coeff k) := by
      intro k
      rw [coeff_derivative]
      by_cases hk : F.coeff (k + 1) = 0
      · rw [hk, zero_mul]
        exact w968506 (hG.w324033 (i := 1) (by norm_num) le_rfl) (hk ▸ hFc (k + 1))
      have w844260 : k + 1 ≤ G b := (le_natDegree_of_ne_zero hk).trans (w591794 ▸ w285842)
      have hm := (w727006.1 E (G b) _ _ (hFc 0) (hFc 0)).2.2.2.2.2 ((k : ℤ) + 1)
        (by have := Nat.lt_two_pow_self (n := G b); omega)
      push_cast at hm
      exact (w727006.1 E (G (G b)) _ _ (w968506 (hG.v269580 _).le (hFc (k + 1))) hm).2.1
    refine w432456 E (G^[3] b) _ a ?_ hP0 ?_ hPc ha
    · exact hc.1.trans (hb.trans (hG.w016201 3 b))
    · calc (derivative F).natDegree ≤ F.natDegree := natDegree_derivative_le F |>.trans (Nat.sub_le _ _)
        _ ≤ G^[3] b := w591794 ▸ w285842.trans (hG.w324033 (i := 1) (by norm_num) le_rfl)
  rw [hF, derivative_map, eval_map_algebraMap] at ha
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, w579870, ha⟩
  have w506986 : (minpoly K₀ a).natDegree < (minpoly K₀ x).natDegree :=
    (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) w579870).trans_lt (natDegree_derivative_lt hf1)
  have w594274 : w352120 O strict D a :=
    ih (G^[5] b) w957859 hD' a (w968506 (hG.w324033 (by norm_num) le_rfl) hsa) hai (by omega)
  set w413139 := F.comp (X + C a) with w391614
  have w904951 : w413139 = (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
    rw [w391614, w736285, w067854]
  have w932139 : ∀ i, w413139.coeff i ∈ IntermediateField.adjoin K₀ {a} := by
    intro i
    have e : w413139 = (((minpoly K₀ x).map (algebraMap K₀ (IntermediateField.adjoin K₀ {a}))).comp
        (X + C (⟨a, IntermediateField.mem_adjoin_simple_self K₀ a⟩ : IntermediateField.adjoin K₀ {a}))).map
          (algebraMap (IntermediateField.adjoin K₀ {a}) E.K) := by
      rw [w391614, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hsr : ∀ i j, w413139.coeff j ≠ 0 → w854558 (G^[5] b) E.y (w413139.coeff i / w413139.coeff j) := by
    intro i j hj
    have hw : ∀ l, w854558 (G^[4] b) E.y ((fun o : Option ℕ => o.elim a F.coeff) l) := by
      rintro (_ | k)
      · exact hsa
      · exact w968506 (hG.w324033 (i := 1) (by norm_num) le_rfl) (hFc k)
    have w700477 : ∀ k, v992012 (G^[4] b) (w556628 F.natDegree k) := by
      intro k
      refine w450958.w586498 ?_ (w152654 _ k)
      calc 3 * F.natDegree + 2 ≤ 3 * G b + 2 := by rw [w591794]; omega
        _ ≤ G (G b) := w452826 hG _
        _ ≤ G^[4] b := hG.w324033 (i := 2) (by norm_num) le_rfl
    refine (w727006.2.1 E (G^[4] b) (Option ℕ)).1 _ _ hw ⟨_, _, w700477 i, w700477 j, ?_, ?_⟩
    · rw [w355295]
      exact hj
    · rw [w355295, w355295, mul_div_cancel₀ _ hj]
  have w737398 : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 w179607.symm ((Valuation.zero_iff _).1 hva.symm)
  refine w971993 O strict D x a hx0 (hva.trans_lt hlt) ?_ w594274
  refine w797133 simple w560302 O strict D (x - a) (R.map fun y => y - a) w737398 ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact w855199 y hy
  · rw [← w904951]
    refine w503132 O strict D w413139 i j fun _ hj => ?_
    have hmem := (IntermediateField.adjoin K₀ {a}).div_mem (w932139 i) (w932139 j)
    obtain ⟨hri, w547085⟩ := w554707 hai w506986 hmem
    exact ih (G^[5] b) w957859 hD' _ (hsr i j (mem_support_iff.1 hj)) hri (by omega)

theorem w414279 : w372726 := by
  intro simple w560302 w305471 G G' w513829 w727006 w432456 w159613 E _ O g γ _ c hO hc strict D hD x hx hxs
  have hG : w767388 G := w513829.1
  have hxi : IsIntegral (gen c) x := hx.isIntegral
  have hN := (w159613 E g γ c x hc hxs hx).1
  refine w917049 simple w560302 w305471 hG w727006 w432456 w159613 E O hO c hc strict D (G g) g le_rfl
    (w034037 ?_ hD) x hxs hxi hN
  rw [← Function.iterate_mul]
  calc G^[5 * G g] g ≤ w126701 G g := by
        refine hG.w519721 ?_
        refine hG.up (hG.v904578 (i := 2) (le_trans (by norm_num) (hG.w397981 g))
          (hG.w324033 (i := 1) (by norm_num) le_rfl)) (by norm_num)
    _ ≤ G' g := by simpa using w513829.2 g

end w439130.V.w214750.v518328
