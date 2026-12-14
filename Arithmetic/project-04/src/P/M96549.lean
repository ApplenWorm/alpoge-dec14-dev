module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma w340199 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (S : Finset ℂ) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ ∀ s ∈ S, ∃ x : M, ιM x = s := by
  classical
  set P : Polynomial ℚ := ∏ s ∈ S, minpoly ℚ s with w799076
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => minpoly.ne_zero (hS s hs).isIntegral
  set q : Polynomial L := P.map (algebraMap ℚ L) with w072005
  let : Algebra L ℂ := ι.toAlgebra
  have : NumberField q.SplittingField := NumberField.of_module_finite L q.SplittingField
  have : Algebra.IsAlgebraic L q.SplittingField := Algebra.IsAlgebraic.of_finite _ _
  let f : q.SplittingField →ₐ[L] ℂ := IsAlgClosed.lift
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, f.toRingHom, ?_,
    fun s hs => ?_⟩
  · ext x
    exact f.commutes x
  · have w713276 : q.map (algebraMap L q.SplittingField) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.map_ne_zero hP)
    obtain ⟨x, hx⟩ := (Polynomial.SplittingField.splits q).mem_range_of_isRoot w713276 (i := f.toRingHom)
      (x := s) (by
        have key : (f.toRingHom.comp (algebraMap L q.SplittingField)).comp (algebraMap ℚ L) =
            algebraMap ℚ ℂ := RingHom.ext_rat _ _
        change Polynomial.eval s (Polynomial.map f.toRingHom (Polynomial.map
          (algebraMap L q.SplittingField) (P.map (algebraMap ℚ L)))) = 0
        rw [Polynomial.map_map, Polynomial.map_map, key, Polynomial.eval_map,
          ← Polynomial.aeval_def, w799076, map_prod]
        exact Finset.prod_eq_zero hs (minpoly.aeval ℚ s))
    exact ⟨x, hx⟩

private lemma w790822 (p : ℕ) [Fact p.Prime] : IsAlgebraic ℚ (w996617 p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [w996617, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private lemma w080688 (p : ℕ) [Fact p.Prime] :
    ∀ x ∈ w012249 p, x ∈ algebraicClosure ℚ ℂ := by
  intro x hx
  have hζ : IsAlgebraic ℚ ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) := w790822 p
  have hle : w012249 p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [w012249, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 hζ
  exact hle hx

private lemma w156390 {p : ℕ} (g h : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec v) =
      ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  have := (Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))).symm
  simpa using this

private lemma w051441 {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : g.1 * (g⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, g.2, one_smul]
  rw [w156390]
  change ((g.1 * (g⁻¹).1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma w576744 {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : (g⁻¹).1 * g.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, g.2, one_smul]
  rw [w156390]
  change (((g⁻¹).1 * g.1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma w163017 (hT : w434199) (p : ℕ) [Fact p.Prime] (k : Fin 3)
    (v : Fin 2 → ZMod p) (w573381 : v ≠ 0) (τ : ℍ) (hj : IsAlgebraic ℚ (w949631 τ)) :
    IsAlgebraic ℚ ((w258430 k p : ℂ) * w709496 k p v τ) := by
  classical
  set E := algebraicClosure ℚ ℂ
  let ι' := {w : Fin 2 → ZMod p // w ≠ 0}
  let F : ι' → ℍ → ℂ := fun i σ => (w258430 k p : ℂ) * w709496 k p i.1 σ
  have w354342 := fun i : ι' => hT.w596854 k p i.1 i.2
  choose β w408032 w878922 using w354342
  let c : ι' → ℕ → E := fun i n => ⟨β i n, w080688 p _ (w408032 i n)⟩
  have hact : ∀ (g : SL(2, ℤ)) (w : Fin 2 → ZMod p), w ≠ 0 →
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec w ≠ 0 := by
    intro g w hw h0
    apply hw
    rw [← w576744 g w, h0, Matrix.mulVec_zero]
  have w063764 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι', ∀ i (σ : ℍ), F i (γ • σ) = F (e i) σ := by
    intro γ
    refine ⟨⟨fun i => ⟨((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩,
      fun i => ⟨(γ.1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩, fun i => ?_,
      fun i => ?_⟩, fun i σ => ?_⟩
    · ext1
      exact w051441 γ i.1
    · ext1
      exact w576744 γ i.1
    · simp only [F, Equiv.coe_fn_mk]
      rw [← hT.w958072 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1) σ,
        w051441]
  have hsum : ∀ i (σ : ℍ), HasSum (fun n => algebraMap E ℂ (c i n) *
      Function.Periodic.qParam p σ ^ n) (Function.Periodic.qParam p σ ^ p * F i σ) :=
    fun i σ => (w878922 i).2 σ
  have hesymm : ∀ n, (Finset.univ.val.map fun i => F i τ).esymm n ∈ E := by
    intro n
    obtain ⟨P, -, -, hP⟩ := hT.w816061 E ⊤ ι' F p p c (Fact.out : p.Prime).pos w063764
      (fun _ _ => Submodule.mem_top) hsum n
    rw [hP τ]
    have w618255 : w949631 τ = algebraMap E ℂ ⟨w949631 τ, mem_algebraicClosure_iff.2 hj⟩ := rfl
    rw [w618255, Polynomial.aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  set s := Finset.univ.val.map fun i => F i τ
  set Q := (s.map fun t => Polynomial.X - Polynomial.C t).prod
  have w499871 : Q ∈ Polynomial.lifts (algebraMap E ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hn]
      exact ⟨⟨(-1) ^ (Multiset.card s - n) * s.esymm (Multiset.card s - n),
        mul_mem (pow_mem (neg_mem (one_mem E)) (Multiset.card s - n)) (hesymm _)⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q', hQ'⟩ := Polynomial.mem_lifts Q |>.1 w499871
  have hy : F ⟨v, w573381⟩ τ ∈ Q.roots := by
    rw [Polynomial.roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  obtain ⟨w307765, w432456⟩ := Polynomial.mem_roots'.1 hy
  have halg : IsAlgebraic E (F ⟨v, w573381⟩ τ) := by
    refine ⟨Q', fun h => w307765 ?_, ?_⟩
    · rw [← hQ', h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ']
      exact w432456
  exact halg.restrictScalars ℚ

private lemma w164742 {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ} {l : ℕ}
    (hl : 0 < l) (w557112 : A.det = l) (hA : w891620 A τ₀ τ₀) :
    ∃ x ∈ w927908 l, ∃ g : SL(2, ℤ),
      ((g • τ₀ : ℍ) : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
  obtain ⟨-, hfix⟩ := hA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdet' : a * d - b * c = l := by rw [← w557112, Matrix.det_fin_two]
  set w586492 : ℤ := (Int.gcd a c : ℤ) with hg0
  have w432484 : w586492 ≠ 0 := by
    intro h
    have h' : Int.gcd a c = 0 := by omega
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.1 h'
    rw [ha, hc] at hdet'
    simp at hdet'
    omega
  have w844310 : 0 < w586492 := lt_of_le_of_ne (by positivity) (Ne.symm w432484)
  obtain ⟨α, hα⟩ : w586492 ∣ a := Int.gcd_dvd_left ..
  obtain ⟨w427198, hγ⟩ : w586492 ∣ c := Int.gcd_dvd_right ..
  set s := Int.gcdA a c
  set t' := Int.gcdB a c
  have w358853 : w586492 = a * s + c * t' := Int.gcd_eq_gcd_ab a c
  have hunit : α * s + w427198 * t' = 1 := by
    apply mul_left_cancel₀ w432484
    linear_combination -w358853 - s * hα - t' * hγ
  set e := α * d - b * w427198
  have hle : (l : ℤ) = w586492 * e := by rw [← hdet', hα, hγ]; ring
  have w022898 : 0 < e := by
    have : (0 : ℤ) < w586492 * e := by rw [← hle]; exact_mod_cast hl
    exact pos_of_mul_pos_right this w844310.le
  set m := s * b + t' * d
  set t := -(m / e)
  set r := m % e
  have hr : r = m + t * e := by rw [show r = m % e from rfl, Int.emod_def]; ring
  have hr0 : 0 ≤ r := Int.emod_nonneg _ w022898.ne'
  have w795422 : r < e := Int.emod_lt_of_pos _ w022898
  let g : SL(2, ℤ) := ⟨!![s - t * w427198, t' + t * α; -w427198, α], by
    rw [Matrix.det_fin_two_of]; linear_combination hunit⟩
  have heN : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg w022898.le
  have hrN : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmul : Int.gcd a c * e.toNat = l := by
    have : ((Int.gcd a c * e.toNat : ℕ) : ℤ) = l := by
      push_cast
      rw [heN, hle]
    exact_mod_cast this
  refine ⟨(Int.gcd a c, r.toNat, e.toNat), ?_, g, ?_⟩
  · have h1 : Int.gcd a c ≤ l := Nat.le_of_dvd hl ⟨_, hmul.symm⟩
    have h2 : e.toNat ≤ l := Nat.le_of_dvd hl ⟨_, by rw [mul_comm] at hmul; exact hmul.symm⟩
    have h3 : r.toNat < e.toNat := by omega
    simp only [w927908, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hmul, h3⟩
  · rw [coe_specialLinearGroup_apply]
    have w513125 : (a : ℂ) = w586492 * α := by exact_mod_cast hα
    have w097362 : (c : ℂ) = w586492 * w427198 := by exact_mod_cast hγ
    have w612994 : (w586492 : ℂ) = a * s + c * t' := by exact_mod_cast w358853
    have w045884 : (r : ℂ) = (s * b + t' * d : ℤ) + t * (α * d - b * w427198 : ℤ) := by exact_mod_cast hr
    have w427986 : (α : ℂ) * s + w427198 * t' = 1 := by exact_mod_cast hunit
    have heC : ((e.toNat : ℕ) : ℂ) = (α * d - b * w427198 : ℤ) := by
      rw [← Int.cast_natCast, heN]
    have w112960 : ((r.toNat : ℕ) : ℂ) = (r : ℂ) := by rw [← Int.cast_natCast, hrN]
    have w822889 : ((Int.gcd a c : ℕ) : ℂ) = (w586492 : ℂ) := by rw [hg0, Int.cast_natCast]
    have w072345 : (a : ℂ) * τ₀ + b = (c * τ₀ + d) * τ₀ := hfix
    simp only [g, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [heC, w112960, w822889, w045884]
    push_cast
    have w476556 : ((α : ℂ) * d - b * w427198) = (c * τ₀ + d) * (-w427198 * τ₀ + α) := by
      linear_combination (-(w427198 : ℂ)) * w072345 + (τ₀ : ℂ) * w427198 * w513125 - (τ₀ : ℂ) * α * w097362
    have w493838 : (e : ℂ) = α * d - b * w427198 := by simp only [e]; push_cast; ring
    have w681963 : (e : ℂ) ≠ 0 := by exact_mod_cast w022898.ne'
    have hden : (-(w427198 : ℂ)) * τ₀ + α ≠ 0 := by
      intro h0
      apply w681963
      rw [w493838, w476556, h0, mul_zero]
    have w284824 : ((α : ℂ) * d - b * w427198) ≠ 0 := by rw [← w493838]; exact w681963
    rw [div_eq_div_iff hden w284824]
    have w424001 : (w586492 : ℂ) * τ₀ + ((s * b + t' * d) + t * (α * d - b * w427198)) =
        (c * τ₀ + d) * ((s - t * w427198) * τ₀ + (t' + t * α)) := by
      linear_combination (s - t * (w427198 : ℂ)) * w072345 + (τ₀ : ℂ) * w612994 + t * τ₀ * w427198 * w513125
        - t * τ₀ * α * w097362
    linear_combination ((s - t * (w427198 : ℂ)) * τ₀ + (t' + t * α)) * w476556 - (-(w427198 : ℂ) * τ₀ + α) * w424001

theorem w248295 (hT : w434199) {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ (∃ z : M, ιM z = w996617 p) ∧
      ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l →
        w891620 A τ₀ τ₀ → (∃ x : M, ιM x = w949631 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
          ∃ x : M, ιM x = w258430 k p * w709496 k p v τ₀ := by
  classical
  obtain ⟨F, -, w789591, -, w732133⟩ := hT.w688432 l hl
  have hF0 : F.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int]
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at w789591
    exact absurd w789591 (by norm_num)
  set w196953 := (F.map (Int.castRingHom ℂ)).roots.toFinset
  have w430087 : ∀ z ∈ w196953, IsAlgebraic ℚ z := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot] at hz
    have w512847 : IsAlgebraic ℤ z := by
      refine ⟨F, fun h => hF0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]
      exact hz
    exact w512847.extendScalars (algebraMap ℤ ℚ).injective_int
  have hj : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → w891620 A τ₀ τ₀ →
      w949631 τ₀ ∈ w196953 := by
    intro τ₀ A w557112 hA
    obtain ⟨x₀, hx₀, g, hg⟩ := w164742 hl.pos w557112 hA
    let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ₀ + x.2.1) / x.2.2)
    have w167635 : ∀ x ∈ w927908 l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
      intro x hx
      simp only [w927908, Finset.mem_filter] at hx
      have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hx; exact hl.ne_zero hx.2.1.symm
      have hd : 0 < x.2.2 := by omega
      have w588651 : 0 < ((x.1 * τ₀ + x.2.1) / x.2.2 : ℂ).im := by
        rw [Complex.div_natCast_im]
        simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, coe_im]
        positivity
      simp only [pt, ofComplex_apply_of_im_pos w588651]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot, w732133 τ₀ pt w167635]
    refine Finset.prod_eq_zero hx₀ ?_
    have : pt x₀ = g • τ₀ := UpperHalfPlane.ext (by rw [w167635 x₀ hx₀, hg])
    rw [this, sub_eq_zero]
    exact (hT.w084097.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩
  choose τr w709234 using hT.w084097.1
  set W : Finset ℂ := ((w196953 ×ˢ (Finset.univ : Finset (Fin 3 × (Fin 2 → ZMod p)))).filter
    (fun t => t.2.2 ≠ 0)).image
      (fun t => (w258430 t.2.1 p : ℂ) * w709496 t.2.1 p t.2.2 (τr t.1))
  have w527081 : ∀ z ∈ W, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨w038255, w342257⟩ := Finset.mem_filter.1 ht
    refine w163017 hT p t.2.1 t.2.2 w342257 _ ?_
    rw [w709234]
    exact w430087 _ (Finset.mem_product.1 w038255).1
  obtain ⟨M, hM, w509288, w944725, ιM, w976501, hS⟩ := w340199 ι
    (insert (w996617 p) (w196953 ∪ W)) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact w790822 p
    rcases Finset.mem_union.1 hz with hz | hz
    · exact w430087 z hz
    · exact w527081 z hz)
  refine ⟨M, hM, w509288, w944725, ιM, w976501, hS _ (Finset.mem_insert_self _ _),
    fun τ₀ A w557112 hA => ⟨hS _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (hj τ₀ A w557112 hA))), fun k v w573381 => hS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ ?_))⟩⟩
  obtain ⟨g, hg⟩ := (hT.w084097.2 (τr (w949631 τ₀)) τ₀).1 (w709234 _)
  have w713276 : ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
    intro h0
    apply w573381
    rw [← w051441 g v, h0, Matrix.mulVec_zero]
  refine Finset.mem_image.2 ⟨(w949631 τ₀, k, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj τ₀ A w557112 hA, Finset.mem_univ _⟩, w713276⟩, ?_⟩
  simp only
  rw [← hT.w958072 k p g (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) (τr (w949631 τ₀)),
    w051441, hg]

end w387988
