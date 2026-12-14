import Mathlib

set_option autoImplicit false
open MvPolynomial
open Module (finrank Basis finrank_eq_nat_card_basis)

namespace w675311.w617733
variable {N : ℕ} {A : Type} [CommRing A]

theorem lead [IsDomain A] (m : MonomialOrder (Fin N)) (I : Ideal (MvPolynomial (Fin N) A))
    (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) : ∃ u : A, u ≠ 0 ∧ ∀ α, (∃ f ∈ I, f ≠ 0 ∧ m.degree f = α) →
      ∃ g ∈ I, g.IsHomogeneous α.degree ∧ g.coeff α ∣ u ∧ ∀ β ∈ g.support, m.toSyn β ≤ m.toSyn α := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : (Fin N →₀ ℕ) → Prop, ∀ α, P α ↔ ∃ f ∈ I, f ≠ 0 ∧ m.degree f = α := ⟨_, fun _ => Iff.rfl⟩
  have fin : {α | Minimal P α}.Finite :=
    (setOfPred_minimal_antichain P).finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)
  choose! b w747348 w583709 w462446 using fun α => (hP α).1
  refine ⟨∏ t ∈ fin.toFinset, (b t).coeff t, Finset.prod_ne_zero_iff.2 fun t ht => ?_, fun α h => ?_⟩
  · have p := (fin.mem_toFinset.1 ht).prop
    have := (m.coeff_degree_ne_zero_iff (f := b t)).2 (w583709 t p)
    rwa [w462446 t p] at this
  obtain ⟨t, le, ht⟩ := exists_minimal_le_of_wellFoundedLT P α ((hP α).2 h)
  obtain ⟨s, rfl⟩ := exists_add_of_le le
  refine ⟨homogeneousComponent _ (b t * monomial s 1), hI _ (I.mul_mem_right _ (w747348 t ht.prop)) _,
    homogeneousComponent_isHomogeneous _ _, ?_, fun β hβ => ?_⟩
  · rw [coeff_homogeneousComponent, ite_eq_left rfl, coeff_mul_monomial, mul_one]
    exact Finset.dvd_prod_of_mem (fun t => (b t).coeff t) (fin.mem_toFinset.2 ht)
  · have : β ∈ (b t * monomial s 1).support := by
      rw [mem_support_iff, coeff_homogeneousComponent] at hβ
      exact mem_support_iff.2 fun z => hβ (by rw [z, ite_self])
    refine (m.le_degree this).trans (m.degree_mul_le.trans ?_)
    rw [w462446 t ht.prop, map_add, map_add]
    exact add_le_add le_rfl (m.degree_monomial_le _)

theorem w881442 {L ι : Type} [Field L] (m : MonomialOrder (Fin N)) (a : ι → Fin N →₀ ℕ) (ha : Function.Injective a)
    (v : ι → MvPolynomial (Fin N) L) (h0 : ∀ i, (v i).coeff (a i) ≠ 0)
    (h1 : ∀ i, ∀ β ∈ (v i).support, m.toSyn β ≤ m.toSyn (a i)) : LinearIndependent L v := by
  classical
  refine linearIndependent_iff'.2 fun s c hc i hi => by_contra fun ci => ?_
  obtain ⟨j, hj, w382937⟩ := (s.filter fun j => c j ≠ 0).exists_max_image (fun j => m.toSyn (a j))
    ⟨i, Finset.mem_filter.2 ⟨hi, ci⟩⟩
  rw [Finset.mem_filter] at hj
  have e : (∑ i ∈ s, c i • v i).coeff (a j) = 0 := by rw [hc]; rfl
  rw [coeff_sum, Finset.sum_eq_single_of_mem j hj.1, coeff_smul, smul_eq_mul] at e
  · exact mul_ne_zero hj.2 (h0 j) e
  intro l hl ne
  rw [coeff_smul, smul_eq_mul]
  refine by_contra fun z => ne (ha (m.toSyn.injective (le_antisymm
    (w382937 l (Finset.mem_filter.2 ⟨hl, left_ne_zero_of_mul z⟩)) (h1 l _ (mem_support_iff.2 (right_ne_zero_of_mul z))))))

theorem ext {L : Type} [Field L] (φ : A →+* L) (I : Ideal (MvPolynomial (Fin N) A))
    (W : Submodule L (MvPolynomial (Fin N) L)) (h : ∀ f ∈ I, map φ f ∈ W) : ∀ w ∈ I.map (map φ), w ∈ W := by
  have a : ∀ q : MvPolynomial (Fin N) L, ∀ f ∈ I, q * map φ f ∈ W := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c => exact fun f m => by rw [C_mul']; exact W.smul_mem c (h f m)
    | add p q hp hq => exact fun f m => by rw [add_mul]; exact W.add_mem (hp f m) (hq f m)
    | mul_X p i hp =>
      intro f m
      have := hp _ (I.mul_mem_left (X i) m)
      rwa [map_mul, map_X, ← mul_assoc] at this
  intro w hw
  have b : ∀ q, q * w ∈ W := by
    refine Submodule.span_induction (p := fun w _ => ∀ q, q * w ∈ W) ?_ (fun q => ?_) (fun x y _ _ hx hy q => ?_)
      (fun c x _ hx q => ?_) hw
    · rintro _ ⟨f, m, rfl⟩ q
      exact a q f m
    · rw [mul_zero]; exact W.zero_mem
    · rw [mul_add]; exact W.add_mem (hx q) (hy q)
    · rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using b 1

theorem v044035 [IsDomain A] (I : Ideal (MvPolynomial (Fin N) A)) (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) :
    ∃ (u : A) (n : ℕ → ℕ), u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → ∀ k,
      finrank L ↥((I.map (map φ)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) = n k := by
  classical
  obtain ⟨m⟩ : Nonempty (MonomialOrder (Fin N)) := ⟨MonomialOrder.lex⟩
  obtain ⟨u, u0, h⟩ := lead m I hI
  obtain ⟨P, hP⟩ : ∃ P : (Fin N →₀ ℕ) → Prop, ∀ α, P α ↔ ∃ f ∈ I, f ≠ 0 ∧ m.degree f = α := ⟨_, fun _ => Iff.rfl⟩
  choose! g g1 g2 w731638 w969539 using fun α (p : P α) => h α ((hP α).1 p)
  refine ⟨u, fun k => Nat.card {α // P α ∧ α.degree = k}, u0, fun L _ φ hφ k => ?_⟩
  have c0 : ∀ α, P α → φ ((g α).coeff α) ≠ 0 := fun α h z => by
    obtain ⟨c, hc⟩ := w731638 α h
    exact hφ (by rw [hc, map_mul, z, zero_mul])
  have li : LinearIndependent L fun α : {α // P α ∧ α.degree = k} => map φ (g α.1) :=
    w881442 m _ Subtype.val_injective _ (fun α => by rw [coeff_map]; exact c0 _ α.2.1)
      fun α β b => w969539 _ α.2.1 β (support_map_subset _ _ b)
  show _ = Nat.card {α // P α ∧ α.degree = k}
  rw [← finrank_eq_nat_card_basis (Basis.span li)]
  generalize hW : Submodule.span L (Set.range fun α : {α // P α ∧ α.degree = k} => map φ (g α.1)) = W
  have sp : ∀ (a : m.syn), ∀ f ∈ I, f.IsHomogeneous k → m.toSyn (m.degree f) = a → map φ f ∈ W := fun a => by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    rintro f hf hk rfl
    by_cases w085608 : f = 0
    · rw [w085608, map_zero]; exact W.zero_mem
    obtain ⟨α, hα⟩ : ∃ α, m.degree f = α := ⟨_, rfl⟩
    have p : P α := (hP α).2 ⟨f, hf, w085608, hα⟩
    have w614456 : α.degree = k := by_contra fun z =>
      (m.coeff_degree_ne_zero_iff (f := f)).2 w085608 (by rw [hα]; exact hk.coeff_eq_zero z)
    have w327204 : map φ (g α) ∈ W := hW ▸ Submodule.subset_span ⟨⟨α, p, w614456⟩, rfl⟩
    obtain ⟨f', e⟩ : ∃ f', f' = C ((g α).coeff α) * f - C (f.coeff α) * g α := ⟨_, rfl⟩
    have w : map φ f' ∈ W := by
      by_cases z : f' = 0
      · rw [z, map_zero]; exact W.zero_mem
      have nz := (m.coeff_degree_ne_zero_iff (f := f')).2 z
      refine ih _ ?_ f' (e ▸ I.sub_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ (g1 α p)))
        (e ▸ (hk.C_mul _).sub ((w614456 ▸ g2 α p).C_mul _)) rfl
      generalize m.degree f' = β at nz
      rw [e, coeff_sub, coeff_C_mul, coeff_C_mul] at nz
      refine lt_of_le_of_ne (by_contra fun y => nz ?_) fun y => nz ?_
      · rw [notMem_support_iff.1 fun x => y (m.le_degree x), notMem_support_iff.1 fun x => y (hα ▸ w969539 α p β x),
          mul_zero, mul_zero, sub_zero]
      · rw [m.toSyn.injective y, hα, mul_comm, sub_self]
    rw [e, map_sub, map_mul, map_mul, map_C, map_C, C_mul', C_mul'] at w
    exact (W.smul_mem_iff (c0 α p)).1 ((W.sub_mem_iff_left (W.smul_mem _ w327204)).1 w)
  refine congrArg (fun V : Submodule L (MvPolynomial (Fin N) L) => finrank L V) (le_antisymm (fun w hw => ?_) ?_)
  · have := ext φ I (W.comap (homogeneousComponent k)) (fun f hf => ?_) w hw.1
    · rwa [Submodule.mem_comap, homogeneousComponent_of_mem hw.2, ite_eq_left rfl] at this
    · have e : homogeneousComponent k (map φ f) = map φ (homogeneousComponent k f) := by
        ext β
        rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map, apply_ite φ, map_zero]
      rw [Submodule.mem_comap, e]
      exact sp _ _ (hI f hf k) (homogeneousComponent_isHomogeneous _ _) rfl
  · rw [← hW, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact ⟨Ideal.mem_map_of_mem _ (g1 _ α.2.1), (α.2.2 ▸ g2 _ α.2.1).map φ⟩

end w675311.w617733
