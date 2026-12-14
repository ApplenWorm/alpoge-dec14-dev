import P.M18148
set_option autoImplicit false

noncomputable section
open MvPolynomial Set

namespace w675311.W.w882381
variable {N c : ℕ}

theorem v918387 {k α : Type} [Field k] (u : α → Fin c → k) (h : ∀ v : Fin c → k, (∀ a, ∑ j, u a j * v j = 0) → v = 0) :
    ∃ ι : Fin c → α, (Matrix.of fun i j => u (ι i) j).det ≠ 0 := by
  have t : Submodule.span k (range u) = ⊤ := by
    by_contra n
    obtain ⟨f, w085608, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e := fun y => f.pi_apply_eq_sum_univ y
    have z := h (fun j => f fun i => if j = i then 1 else 0) fun a => (e (u a)).symm.trans (le (Submodule.subset_span ⟨a, rfl⟩))
    exact w085608 (LinearMap.ext fun y => (e y).trans (Finset.sum_eq_zero fun j _ => by rw [congrFun z j, Pi.zero_apply, smul_zero]))
  obtain ⟨f, m, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq k (range u)
  have e : c = Module.finrank k (Submodule.span k (range u)) := by rw [t, finrank_top, Module.finrank_fin_fun]
  choose ι hι using m
  refine ⟨ι ∘ Fin.cast e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
  convert li.comp _ (Fin.cast_injective e) using 1
  exact funext fun i => hι _

theorem ext {k : Type} [Field k] {κ : Fin c → Fin N} (i : κ.Injective) (v : Fin c → k) :
    ∃ y : Fin N → k, (∀ l ∉ range κ, y l = 0) ∧ (y = 0 → v = 0) ∧ ∀ a : Fin N → k, ∑ l, a l * y l = ∑ j, a (κ j) * v j :=
  have z : ∀ l ∉ range κ, Function.extend κ v 0 l = 0 := fun _ m => Function.extend_apply' _ _ _ m
  ⟨Function.extend κ v 0, z, fun e => funext fun j => (i.extend_apply v 0 j).symm.trans (congrFun e _), fun a =>
    (Fintype.sum_of_injective κ i _ _ (fun l m => by rw [z l m, mul_zero]) fun j => by rw [i.extend_apply]).symm⟩

theorem v207764 {k : Type} [Field k] [Infinite k] {U : Set (Fin N → k)} (f : U.Finite) : ∃ t : Fin N → k, ∀ u ∈ U, ∑ i, t i * u i = 0 → u = 0 := by
  have := (f.subset (sdiff_subset (t := {0}))).to_subtype
  obtain ⟨t, h⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun u : ↥(U \ {0}) => Fintype.linearCombination k u.1) fun u => by
    obtain ⟨i, n⟩ := Function.ne_iff.1 u.2.2
    exact ⟨Pi.single i 1, by simpa using n⟩
  exact ⟨t, fun u m z => by_contra fun n => h ⟨u, m, n⟩ z⟩

theorem w873302 {k : Type} [Field k] [Infinite k] {U : Set (Fin N → k)} (f : U.Finite) {κ : Fin c → Fin N} (i : κ.Injective) :
    ∃ t : Fin c → Fin N → k, (∀ a, ∀ u ∈ U, ∑ i, t a i * u i = 0 → u = 0) ∧ (Matrix.of fun a j => t a (κ j)).det ≠ 0 := by
  obtain ⟨ι, h⟩ := v918387 (fun (t : {t : Fin N → k // ∀ u ∈ U, ∑ i, t i * u i = 0 → u = 0}) j => t.1 (κ j)) fun v h => by
    obtain ⟨y, -, a, b⟩ := ext i v
    obtain ⟨t, ht⟩ := v207764 (f.insert y)
    exact a (ht y (mem_insert _ _) ((b t).trans (h ⟨t, fun u m => ht u (mem_insert_of_mem _ m)⟩)))
  exact ⟨fun a => (ι a).1, fun a => (ι a).2, h⟩

theorem w594809 {A k : Type} [CommRing A] [Field k] (φ : A →+* k) (x : Fin N → k) (S : Set (v288669 N A)) {κ : Fin c → Fin N} (i : κ.Injective)
    (h : ∀ v : Fin N → k, (∀ f ∈ S, ∑ l, eval₂ φ x (pderiv l f) * v l = 0) → (∀ l ∉ range κ, v l = 0) → v = 0) :
    ∃ G : Fin c → v288669 N A, (∀ j, G j ∈ S) ∧ eval₂ φ x (v015178 G id κ) ≠ 0 := by
  obtain ⟨ι, d⟩ := v918387 (fun (f : S) j => eval₂ φ x (pderiv (κ j) f.1)) fun v z => by
    obtain ⟨y, p, a, b⟩ := ext i v
    exact a (h y (fun f m => (b _).trans (z ⟨f, m⟩)) p)
  exact ⟨fun j => (ι j).1, fun j => (ι j).2, ((eval₂Hom φ x).map_det _).trans_ne d⟩

theorem v456095 (w107538 : w723644) (w015032 : w341306.w752521) {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] {ξ : Fin N → L} {κ : Fin c → Fin N} (i : κ.Injective)
    (w902116 : IntermediateField.adjoin K (range ξ) = ⊤) {m : ℕ} (e : c + m = N) {w : Fin m → Fin N → L} (li : LinearIndependent L w)
    (T : ∀ v ∈ Submodule.span L (range w), ∀ f : v288669 N K, aeval ξ f = 0 → ∑ l, aeval ξ (pderiv l f) * v l = 0)
    (al : ∀ l, IsAlgebraic (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) (ξ l)) :
    (∀ v ∈ Submodule.span L (range w), (∀ l ∉ range κ, v l = 0) → v = 0) ∧ AlgebraicIndependent K fun l : {l // l ∉ range κ} => ξ l := by
  classical
  have D : ∀ v ∈ Submodule.span L (range w), ∃ D : Derivation K L L, ∀ l, D (ξ l) = v l := fun v h => w107538 N K L ξ v w902116 (T v h)
  have a : ∀ v ∈ Submodule.span L (range w), (∀ l ∉ range κ, v l = 0) → v = 0 := fun v h z => funext fun l => by
    obtain ⟨D, d⟩ := D v h
    exact (d l).symm.trans ((((w015032 K L).1 _ _).1 (al l)) D (forall_mem_image.2 fun j n => (d j).trans (z j n)))
  have mem : ∀ y, Fintype.linearCombination L w y ∈ Submodule.span L (range w) := fun y => Fintype.range_linearCombination L w ▸ ⟨y, rfl⟩
  have s : Function.Surjective (LinearMap.funLeft L L (Subtype.val : {l // l ∉ range κ} → Fin N) ∘ₗ Fintype.linearCombination L w) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, card_range_of_injective i, Fintype.card_fin, Fintype.card_fin]
      omega)).1 ((injective_iff_map_eq_zero _).2 fun y z => funext (Fintype.linearIndependent_iff.1 li y (a _ (mem y) fun l n => congrFun z ⟨l, n⟩)))
  refine ⟨a, algebraicIndependent_of_finite_type' (algebraMap K L).injective fun t _ _ l n h => ?_⟩
  obtain ⟨y, hy⟩ := s (Pi.single l 1)
  obtain ⟨D, d⟩ := D _ (mem y)
  have q : ∀ j : {l // l ∉ range κ}, D (ξ j) = (Pi.single l 1 : _ → L) j := fun j => (d j).trans (congrFun hy j)
  have := ((w015032 K L).1 _ _).1 (IntermediateField.isAlgebraic_adjoin_iff.2 h) D (forall_mem_image.2 fun j p => (q j).trans (Pi.single_eq_of_ne (fun r : j = l => n (r ▸ p)) _))
  simpa using (q l).symm.trans this

theorem v384309 {K L : Type} [Field K] [Field L] [Algebra K L] (F : IntermediateField K L) {ξ : Fin N → L} {κ : Fin c → Fin N} (i : κ.Injective)
    (hF : ∀ l ∉ range κ, ξ l ∈ F) : ∃ θ : v288669 N K →ₐ[K] v288669 c F, ∀ f, aeval (ξ ∘ κ) (θ f) = aeval ξ f ∧ (θ f).totalDegree ≤ f.totalDegree ∧
      ∀ j, pderiv j (θ f) = θ (pderiv (κ j) f) := by
  classical
  have h : ∀ l, ∃ s : v288669 c F, aeval (ξ ∘ κ) s = ξ l ∧ s.totalDegree ≤ 1 ∧ ∀ j, pderiv j s = if l = κ j then 1 else 0 := fun l => by
    by_cases m : l ∈ range κ
    · obtain ⟨j, rfl⟩ := m
      exact ⟨X j, aeval_X _ _, (totalDegree_X j).le, fun j' => by simp [Pi.single_apply, i.eq_iff]⟩
    · exact ⟨C ⟨ξ l, hF l m⟩, aeval_C _ _, by simp, fun j => by rw [pderiv_C, ite_eq_right fun e => m ⟨j, e.symm⟩]⟩
  choose s s1 s2 w624511 using h
  refine ⟨aeval s, fun f => ⟨?_, ?_, fun j => ?_⟩⟩
  · induction f using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_apply]
    | add p q a b => simp only [map_add, a, b]
    | mul_X p l a => simp only [map_mul, aeval_X, a, s1]
  · rw [aeval_def, eval₂_eq]
    refine totalDegree_finsetSum_le fun d m => (totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans ?_) (le_totalDegree m))
    exact mul_le_of_le_one_right' (s2 l)
  · induction f using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_apply]
    | add p q a b => simp only [map_add, a, b]
    | mul_X p l a => simp only [map_mul, map_add, aeval_X, pderiv_mul, a, w624511, pderiv_X, Pi.single_apply, apply_ite (aeval s), map_one, map_zero]

theorem w312980 {A L k : Type} [CommRing A] [CommRing L] [Nontrivial L] [Field k] [IsAlgClosed k] (ι : A →+* L) (ρ : A →+* k) {ξ : Fin N → L} {S : Set (Fin N)} (x : Fin N → k)
    (h : ∀ l, IsIntegral (Subring.closure (range ι ∪ ξ '' S)) (ξ l)) : ∃ Z : Set (Fin N → k), Z.Finite ∧ ∀ (k' : Type) [Field k'] (φ : k →+* k') (z : Fin N → k'),
      (∀ f, eval₂ ι ξ f = 0 → eval₂ (φ.comp ρ) z f = 0) → (∀ l ∈ S, z l = φ (x l)) → ∃ y ∈ Z, z = φ ∘ y := by
  classical
  have ev : ∀ {B : Type} [CommRing B] (ψ : A →+* B) (y : Fin N → B) (P : Polynomial (MvPolynomial S A)) l,
      eval₂ ψ y (P.eval₂ (rename Subtype.val).toRingHom (X l)) = P.eval₂ (eval₂Hom ψ (y ∘ Subtype.val)) (y l) := fun ψ y P l => by
    have := Polynomial.hom_eval₂ P (rename Subtype.val).toRingHom (eval₂Hom ψ y) (X l)
    rw [eval₂Hom_X', show (eval₂Hom ψ y).comp (rename Subtype.val).toRingHom = eval₂Hom ψ (y ∘ (Subtype.val : S → Fin N)) from
      RingHom.ext fun a => eval₂Hom_rename ..] at this
    exact this
  have le : Subring.closure (range ι ∪ ξ '' S) ≤ (eval₂Hom ι (ξ ∘ (Subtype.val : S → Fin N))).range := Subring.closure_le.2 (union_subset
    (range_subset_iff.2 fun a => ⟨C a, eval₂Hom_C ..⟩) (image_subset_iff.2 fun l m => ⟨X ⟨l, m⟩, eval₂Hom_X' ..⟩))
  have w456038 : ∀ l, ∃ P : Polynomial (MvPolynomial S A), P.Monic ∧ P.eval₂ (eval₂Hom ι (ξ ∘ Subtype.val)) (ξ l) = 0 := fun l => by
    obtain ⟨p, m, z⟩ := h l
    obtain ⟨P, a, -, b⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := eval₂Hom ι (ξ ∘ (Subtype.val : S → Fin N))) _).2
      fun n => by rw [Polynomial.coeff_map]; exact le (p.coeff n).2) (m.map (algebraMap _ L))
    exact ⟨P, b, by rw [← Polynomial.eval_map, a, Polynomial.eval_map, z]⟩
  choose P m z using w456038
  refine ⟨univ.pi fun l => ((P l).map (eval₂Hom ρ (x ∘ Subtype.val))).roots.toFinset, .pi fun l => Finset.finite_toSet _, fun k' _ φ y a b => ?_⟩
  have r : ∀ l, ∃ s ∈ ((P l).map (eval₂Hom ρ (x ∘ Subtype.val))).roots, φ s = y l := fun l => by
    have := a _ ((ev ι ξ (P l) l).trans (z l))
    rw [ev, show eval₂Hom (φ.comp ρ) (y ∘ (Subtype.val : S → Fin N)) = φ.comp (eval₂Hom ρ (x ∘ Subtype.val)) from
      ringHom_ext (fun a => by simp) fun j => by simp [b j j.2], ← Polynomial.eval_map, ← Polynomial.map_map] at this
    rw [← Multiset.mem_map, ← (IsAlgClosed.splits _).roots_map]
    exact (Polynomial.mem_roots (((m l).map _).map φ).ne_zero).2 this
  choose s s1 s2 using r
  exact ⟨s, fun l _ => Multiset.mem_toFinset.2 (s1 l), funext fun l => (s2 l).symm⟩

theorem w440814 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (f : v288669 N A) (m : ℕ) : map ψ (homogeneousComponent m f) = homogeneousComponent m (map ψ f) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent, apply_ite ψ, map_zero]

theorem v417229 {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (IsLocalRing.ResidueField O) :=
  .of_exists_root _ fun p m i => by
    obtain ⟨P, rfl, d, b⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective _ IsLocalRing.residue_surjective p) m
    obtain ⟨r, h⟩ := IsAlgClosed.exists_aeval_eq_zero K P (d.trans_ne (Polynomial.degree_pos_of_irreducible i).ne')
    obtain ⟨s, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨P, b, h⟩ : IsIntegral O r)
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (IsFractionRing.injective O K)] at h
    exact ⟨IsLocalRing.residue O s, by rw [Polynomial.eval_map_apply, h, map_zero]⟩

theorem w630204 {K : Type} [Field K] (I : Ideal (v288669 N K)) [I.IsPrime] : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (ξ : Fin N → L),
    IntermediateField.adjoin K (range ξ) = ⊤ ∧ ∀ f, f ∈ I ↔ aeval ξ f = 0 := by
  let ψ := (IsScalarTower.toAlgHom K (v288669 N K ⧸ I) (FractionRing (v288669 N K ⧸ I))).comp (Ideal.Quotient.mkₐ K I)
  have e : ∀ f, aeval (fun i => ψ (X i)) f = algebraMap _ _ (Ideal.Quotient.mk I f) := fun f => (DFunLike.congr_fun (aeval_unique ψ) f).symm
  refine ⟨_, inferInstance, inferInstance, fun i => ψ (X i), top_unique fun a _ => ?_, fun f => by
    rw [e, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := v288669 N K ⧸ I) a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (IntermediateField.mem_adjoin_range_iff K _ _).2 ⟨p, q, by rw [e, e]⟩

theorem lift {A : Type} [CommRing A] [IsLocalRing A] (g : GL (Fin N) (IsLocalRing.ResidueField A)) :
    ∃ h : GL (Fin N) A, Matrix.GeneralLinearGroup.map (IsLocalRing.residue A) h = g := by
  choose M hM using fun i j => IsLocalRing.residue_surjective (g.val i j)
  have e : (Matrix.of M).map (IsLocalRing.residue A) = g.val := Matrix.ext hM
  have u : IsUnit (Matrix.of M) := (Matrix.isUnit_iff_isUnit_det _).2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e]
    exact g.det_ne_zero))
  exact ⟨u.unit, Units.ext e⟩
end w675311.W.w882381
