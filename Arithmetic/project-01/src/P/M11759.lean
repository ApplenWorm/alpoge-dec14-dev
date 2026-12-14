import Mathlib
import P.M62595
import P.M78230
import P.M37629

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.Z.w190411

open w099071 (w528275 w974330 w340002)

noncomputable section

abbrev w053979 (K0 : IntermediateField ℚ ℂ) : Algebra K0 (v895175 ℂ) :=
  (w260469.comp (algebraMap K0 ℂ)).toAlgebra

theorem w690566 (K0 : IntermediateField ℚ ℂ) (s : Set (v895175 ℂ)) :
    w981450 K0 s = @w211692.v857391 K0 (v895175 ℂ) _ _ (w053979 K0) s := rfl

theorem w275392 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    @MvPolynomial.aeval K0 (v895175 ℂ) (Fin n) _ _ (w053979 K0) (w141639 x) F =
      ((fun m => MvPolynomial.aeval (x m) F : ℕ → ℂ) : v895175 ℂ) := by
  letI : Algebra K0 (v895175 ℂ) := w053979 K0
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

theorem w121173 (f : ℕ → ℂ) : ((f : v895175 ℂ) = 0) ↔ ∀ᶠ m in hyp, f m = 0 :=
  Filter.Germ.coe_eq

theorem w129130 (w590216 : w211692.S.w385055) {n : ℕ} (K0 : IntermediateField ℚ ℂ)
    (x y : ℕ → Fin n → ℂ) (h : w546887 K0 x = w546887 K0 y) :
    w981450 K0 (Set.range (w141639 x)) = w981450 K0 (Set.range (w141639 y)) := by
  rw [w690566, w690566]
  letI : Algebra K0 (v895175 ℂ) := w053979 K0
  have hxy : ∀ p : MvPolynomial (Fin n) K0,
      MvPolynomial.aeval (w141639 x) p = 0 ↔ MvPolynomial.aeval (w141639 y) p = 0 := by
    intro p
    rw [w275392, w275392, w121173, w121173]
    exact Set.ext_iff.1 h p
  have := w590216 K0 (v895175 ℂ) (v895175 ℂ) (Fin n) (w141639 x) (w141639 y) hxy Set.univ
  rwa [Set.image_univ, Set.image_univ] at this

theorem w046667 {β : Type} [Finite β] (f : ℕ → β) : ∃ b, ∀ᶠ m in hyp, f m = b := by
  by_contra h
  have h' : ∀ b, ∀ᶠ m in hyp, f m ≠ b := fun b =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hb => h ⟨b, hb⟩)
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h').exists
  exact hm (f m) rfl

theorem w712734 {F : Type} [Field F] [Algebra F ℂ] [Countable F] (S : Set ℂ)
    (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap F ℂ) ∪ S)
  have h2 : Cardinal.mk ↥(Set.range (algebraMap F ℂ) ∪ S) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ((Set.countable_range _).union hS).to_subtype
  have h3 := Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  exact h3

theorem w543161 {C C' F : Type} [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F]
    [Algebra C F] [IsScalarTower C C' F] (A B : Set F)
    (hB : AlgebraicIndependent C ((↑) : B → F)) (hBA : B ⊆ A)
    (w816854 : B ⊆ Set.range (algebraMap C' F)) :
    w211692.v857391 C' A + B.encard ≤ w211692.v857391 C A := by
  obtain ⟨J, w513829⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  have hJi : AlgebraicIndependent C' ((↑) : J → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp w513829.indep
  have hU := hB.sumElim_of_tower (by rw [Subtype.range_coe]; exact w816854) hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : B → F)) = J ∪ B := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J B := by
    rw [Set.disjoint_left]
    intro z hzJ w552476
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : B → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : B → F) (Sum.inr ⟨z, w552476⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ B) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h1 := hind.encard_le_eRk_of_subset (Set.union_subset w513829.subset hBA)
  rw [Set.encard_union_eq hdisj, w513829.encard_eq_eRk] at h1
  exact h1

theorem w326847 {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F)
    (h : w211692.v857391 C A = 0) (a : F) (ha : a ∈ A) : IsAlgebraic C a := by
  by_contra hna
  have hind : (AlgebraicIndependent.matroid C F).Indep {a} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact algebraicIndependent_unique_type_iff.mpr hna
  have h1 := hind.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 ha)
  rw [Set.encard_singleton] at h1
  have h2 : (1 : ℕ∞) ≤ 0 := h1.trans h.le
  exact absurd h2 (by norm_num)

theorem w564633 (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    w211692.v857391 K0 (σ '' s) ≤ w211692.v857391 K0 s := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨J, w513829⟩ := (AlgebraicIndependent.matroid K0 ℂ).exists_isBasis' (σ '' s)
  have w989827 : σ '' (s ∩ σ ⁻¹' J) = J := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := w513829.subset hz
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hJi : AlgebraicIndependent K0 ((↑) : J → ℂ) :=
    AlgebraicIndependent.matroid_indep_iff.mp w513829.indep
  rw [← w989827] at hJi
  have h1 : AlgebraicIndependent K0 (fun y : ↥(s ∩ σ ⁻¹' J) => σ (y : ℂ)) :=
    (algebraicIndependent_image hinj.injOn).2 hJi
  have h2 : AlgebraicIndependent K0 ((↑) : ↥(s ∩ σ ⁻¹' J) → ℂ) :=
    AlgebraicIndependent.of_comp σ h1
  have h3 : (AlgebraicIndependent.matroid K0 ℂ).Indep (s ∩ σ ⁻¹' J) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h2
  show (AlgebraicIndependent.matroid K0 ℂ).eRk (σ '' s) ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk s
  rw [← w513829.encard_eq_eRk, ← w989827, hinj.encard_image]
  exact h3.encard_le_eRk_of_subset Set.inter_subset_left

theorem w700986 {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AlgebraicIndependent K0 (fun i : I => y i) := by
  have h := hb.indep
  rw [Matroid.comap_indep_iff] at h
  exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)

theorem w276075 {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    w211692.v857391 K0 (Set.range y) = I.encard := by
  rw [hb.encard_eq_eRk, Matroid.eRk_comap, Set.image_univ]
  rfl

theorem w484661 (w489200 : w617873) (w619406 : w614822) (K0 : IntermediateField ℚ ℂ) [Countable K0]
    {n : ℕ} (y : Fin n → ℂ) (I : Set (Fin n)) (hI : AlgebraicIndependent K0 (fun i : I => y i))
    (t : I → ℂ) (ht : AlgebraicIndependent K0 t) :
    ∃ σ : ℂ →ₐ[K0] ℂ, ∀ i : I, σ (y i) = t i := by
  let L : IntermediateField K0 ℂ := IntermediateField.adjoin K0 (y '' I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let b : Fin (Nat.card I) → L := fun j =>
    ⟨y (e.symm j), IntermediateField.subset_adjoin K0 _ ⟨_, (e.symm j).2, rfl⟩⟩
  have hb : AlgebraicIndependent K0 b :=
    AlgebraicIndependent.of_comp L.val (hI.comp e.symm e.symm.injective)
  have hrange : L.val '' Set.range b = y '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e.symm j, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨b (e ⟨i, hi⟩), ⟨_, rfl⟩, ?_⟩
      show y ((e.symm (e ⟨i, hi⟩)) : Fin n) = y i
      rw [Equiv.symm_apply_apply]
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K0 (Set.range b)) L := by
    constructor
    intro a
    have ha : (a : ℂ) ∈ (IntermediateField.adjoin K0 (Set.range b)).map L.val := by
      rw [IntermediateField.adjoin_map, hrange]
      exact a.2
    obtain ⟨c, hc, hca⟩ := ha
    have w466561 : c = a := Subtype.ext hca
    rw [← w466561]
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : IntermediateField.adjoin K0 (Set.range b))
  have hL : Countable L := by
    have h := w712734 (F := K0) (y '' I) ((Set.toFinite _).image y).countable
    exact h
  obtain ⟨ι, hι⟩ := w489200 K0 L (Nat.card I) b hb halg (t ∘ e.symm) (ht.comp e.symm e.symm.injective)
  obtain ⟨σ, -, hσ, -⟩ := w619406 K0 L hL ι
  let σ' : ℂ →ₐ[K0] ℂ :=
    { σ with
      commutes' := fun c => by
        have h1 := hσ (algebraMap K0 L c)
        rw [ι.commutes] at h1
        exact h1 }
  refine ⟨σ', fun i => ?_⟩
  have h2 := hσ (b (e i))
  rw [hι (e i)] at h2
  have h3 : ((b (e i) : L) : ℂ) = y i := by
    show y ((e.symm (e i)) : Fin n) = y i
    rw [Equiv.symm_apply_apply]
  rw [h3] at h2
  show σ (y i) = t i
  rw [h2]
  show t (e.symm (e i)) = t i
  rw [Equiv.symm_apply_apply]

theorem w423534 (w590216 : w211692.S.w385055) (w882881 : w574342) (w489200 : w617873) (w619406 : w614822) (w802989 : w801694) : v575289 := by
  intro n hAlg K0 hFG x r w hC
  obtain ⟨S, hS⟩ := hFG
  have w056709 : Countable K0 := by
    rw [← hS]
    exact w712734 _ S.countable_toSet
  have w156263 : ∀ m, ∃ I : Set (Fin n),
      ((AlgebraicIndependent.matroid K0 ℂ).comap (x m)).IsBasis' I Set.univ :=
    fun m => Matroid.exists_isBasis' _ _
  choose bas w156263 using w156263
  obtain ⟨I, hI⟩ := w046667 bas
  obtain ⟨tt, w654578⟩ := w882881 K0 w056709 (Nat.card I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let t : I → ℂ := tt ∘ e
  have ht : AlgebraicIndependent K0 t := w654578.comp e e.injective
  have w399197 : ∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, bas m = I → ∀ i : I, σ (x m i) = t i := by
    intro m
    by_cases hm : bas m = I
    · have hb := w156263 m
      rw [hm] at hb
      obtain ⟨σ, hσ⟩ := w484661 w489200 w619406 K0 (x m) I (w700986 hb) t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgHom.id K0 ℂ, fun h => absurd h hm⟩
  choose σ hσ using w399197
  obtain ⟨hC', w759487⟩ := w802989 n K0 x r w σ
  have hC'' := hC' hC
  let x' : ℕ → Fin n → ℂ := fun m i => σ m (x m i)
  let w057195 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((S : Set ℂ) ∪ Set.range t)
  have hle : K0 ≤ w057195 := by
    rw [← hS]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have w259076 : w057195.FG := by
    refine ⟨S ∪ (Set.finite_range t).toFinset, ?_⟩
    simp only [w057195, Finset.coe_union, Set.Finite.coe_toFinset]
  letI : Algebra K0 w057195 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K0 w057195 ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have w351931 : ∀ i : I, t i ∈ w057195 := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have w858620 : Set.range t ⊆ Set.range (algebraMap w057195 ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, w351931 i⟩, rfl⟩
  have hBt : AlgebraicIndependent K0 ((↑) : Set.range t → ℂ) := ht.to_subtype_range
  have w547944 : Function.Injective t := ht.injective
  have w084016 : (Set.range t).encard = I.encard := by
    rw [← Set.image_univ, w547944.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
  have halg : ∀ᶠ m in hyp, ∀ i, IsAlgebraic w057195 (x' m i) := by
    filter_upwards [hI] with m hm
    intro i
    apply w326847 (Set.range (x' m)) _ _ ⟨i, rfl⟩
    have hsub : Set.range t ⊆ Set.range (x' m) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, hσ m hm j⟩
    have h1 := w543161 (C := K0) (C' := w057195) (Set.range (x' m)) (Set.range t) hBt hsub w858620
    have hb := w156263 m
    rw [hm] at hb
    have h2 : w211692.v857391 K0 (Set.range (x' m)) ≤ I.encard := by
      have hr : Set.range (x' m) = σ m '' Set.range (x m) := (Set.range_comp _ _)
      rw [hr, ← w276075 hb]
      exact w564633 K0 (σ m) _
    rw [w084016] at h1
    have h3 := h1.trans h2
    generalize w211692.v857391 w057195 (Set.range (x' m)) = a at h3 ⊢
    generalize I.encard = k at h3 hIfin
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at h3; exact (hIfin (top_le_iff.1 h3)).elim
    | coe a =>
      induction k using ENat.recTopCoe with
      | top => exact absurd rfl hIfin
      | coe k =>
        norm_cast at h3 ⊢
        omega
  have w238380 : w981562 w057195 x' r 0 :=
    ⟨by filter_upwards [hC''.1] with m hm; exact ⟨hm.1, by simp⟩, hC''.2⟩
  have w137697 := hAlg w057195 w259076 x' r w238380 halg
  have hrk := w129130 w590216 K0 x' x w759487
  rw [← hrk]
  rw [w690566] at w137697 ⊢
  letI iK : Algebra K0 (v895175 ℂ) := w053979 K0
  letI iK' : Algebra w057195 (v895175 ℂ) := w053979 w057195
  have w600426 := @IsScalarTower.of_algebraMap_eq K0 w057195 (v895175 ℂ) _ _ _ _ (w053979 w057195) (w053979 K0)
    (fun _ => rfl)
  let w067778 : ℂ →ₐ[K0] v895175 ℂ := { w260469 with commutes' := fun _ => rfl }
  have w927477 : Function.Injective w067778 := w067778.toRingHom.injective
  have hBs : AlgebraicIndependent K0 ((↑) : Set.range (w067778 ∘ t) → v895175 ℂ) :=
    (ht.map' w927477).to_subtype_range
  have hBA : Set.range (w067778 ∘ t) ⊆ Set.range (w141639 x') := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    show (Filter.Germ.ofFun (fun m => x' m i) : v895175 ℂ) = (((fun _ => t i) : ℕ → ℂ) : v895175 ℂ)
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hI] with m hm
    exact hσ m hm i
  have w816854 : Set.range (w067778 ∘ t) ⊆ Set.range (algebraMap w057195 (v895175 ℂ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, w351931 i⟩, rfl⟩
  have w254445 := @w543161 K0 w057195 (v895175 ℂ) _ _ _ _ (w053979 w057195) (w053979 K0) w600426
    (Set.range (w141639 x')) _ hBs hBA w816854
  have w195419 : (Set.range (w067778 ∘ t)).encard = I.encard := by
    rw [← Set.image_univ, (w927477.comp w547944).encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  rw [w195419] at w254445
  have hw : (w : ℕ∞) ≤ I.encard := by
    obtain ⟨m, hm1, w304552⟩ := (hI.and hC.1).exists
    have hb := w156263 m
    rw [hm1] at hb
    rw [← w276075 hb]
    exact w304552.2
  calc ((n : ℕ) : ℕ∞) + w ≤ (r + w211692.v857391 w057195 (Set.range (w141639 x'))) + I.encard :=
        add_le_add w137697 hw
    _ = r + (w211692.v857391 w057195 (Set.range (w141639 x')) + I.encard) := add_assoc _ _ _
    _ ≤ r + w211692.v857391 K0 (Set.range (w141639 x')) := add_le_add le_rfl w254445

open Filter Topology

def w250660 (s : w091487) : w964983 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : w091487 => ℂ) s).comp w964983.val

theorem w566758 (s : w091487) (f : w964983) : w250660 s f = (f : w091487 → ℂ) s := rfl

theorem w645928 (f : w964983) : f = 0 ↔ ∀ s, (f : w091487 → ℂ) s = 0 := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact Subtype.ext (funext h)

theorem w969173 {σ : Type} (f : σ → w964983) (H : MvPolynomial σ ℂ) (s : w091487) :
    (MvPolynomial.aeval f H : w091487 → ℂ) s = MvPolynomial.eval (fun j => (f j : w091487 → ℂ) s) H := by
  have h := MvPolynomial.comp_aeval_apply f (w250660 s) H
  rw [w566758] at h
  rw [h]
  rfl

theorem w288089 [IsDomain w964983] {σ : Type} (f : σ → w964983) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap w964983 (FractionRing w964983) (f j)) H =
      algebraMap w964983 (FractionRing w964983) (MvPolynomial.aeval f H) :=
  (MvPolynomial.comp_aeval_apply f (IsScalarTower.toAlgHom ℂ w964983 (FractionRing w964983)) H).symm

theorem w153070 [IsDomain w964983] {σ : Type} (f : σ → w964983) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap w964983 (FractionRing w964983) (f j)) H = 0 ↔
      ∀ s : w091487, MvPolynomial.eval (fun j => (f j : w091487 → ℂ) s) H = 0 := by
  rw [w288089, map_eq_zero_iff _ (IsFractionRing.injective w964983 (FractionRing w964983)), w645928]
  simp only [w969173]

theorem w023532 {β : Type} (u v : β) (f : Fin 2 → β) (w029106 : f 0 = u) (hf1 : f 1 = v) :
    f = ![u, v] := by
  funext j
  fin_cases j
  · exact w029106
  · exact hf1

theorem w205089 [IsDomain w964983] (f1 f2 : w964983) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![algebraMap w964983 (FractionRing w964983) f1, algebraMap w964983 (FractionRing w964983) f2] H = 0 ↔
      ∀ s : w091487, MvPolynomial.eval ![(f1 : w091487 → ℂ) s, (f2 : w091487 → ℂ) s] H = 0 := by
  have h := w153070 ![f1, f2] H
  have e1 : (fun j => algebraMap w964983 (FractionRing w964983) (![f1, f2] j)) =
      ![algebraMap w964983 (FractionRing w964983) f1, algebraMap w964983 (FractionRing w964983) f2] :=
    w023532 _ _ _ rfl rfl
  rw [e1] at h
  rw [h]
  refine forall_congr' fun s => ?_
  have e2 : (fun j => ((![f1, f2] j : w964983) : w091487 → ℂ) s) = ![(f1 : w091487 → ℂ) s, (f2 : w091487 → ℂ) s] :=
    w023532 _ _ _ rfl rfl
  rw [e2]

theorem w863272 (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    (fun s : w091487 => f s) ∈ w964983 := by
  show ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : w091487, (fun s : w091487 => f s) t = F t
  exact ⟨f, hf, fun _ => rfl⟩

theorem w864345 {w : ℂ} (hw : 0 < w.im) : w211692.w478872 w = w099071.w478872 w := by
  unfold w211692.w478872 w099071.w478872
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem w080650 {w : ℂ} (hw : 0 < w.im) : w211692.w478872 w = w099071.w796585 ⟨w, hw⟩ := by
  unfold w211692.w478872
  rw [dif_pos hw]

theorem w150428 {w : ℂ} (hw : 0 < w.im) : w528275 1 (w211692.w478872 w) (w211692.w478872 w) := by
  rw [w080650 hw]
  exact w099071.w652070 _

theorem w231840 (hJ1 : w099071.P.w585370) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ w211692.w478872 w := by
  have hopen : IsOpen w099071.v017302 := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : w099071.v017302 ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ w099071.w478872 w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (w864345 hu).symm

theorem w957783 (hJ1 : w099071.P.w585370) (f : ℝ → ℂ) (t : ℝ) (hf : AnalyticAt ℝ f t)
    (hw : 0 < (f t).im) : AnalyticAt ℝ (fun s => w211692.w478872 (f s)) t :=
  ((w231840 hJ1 hw).restrictScalars (𝕜 := ℝ)).comp hf

theorem w966948 (hJ1 : w099071.P.w585370) (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (w588651 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).im) :
    ContinuousOn (fun t => w211692.w478872 (f t)) (Set.Icc 0 1) :=
  fun t ht => ((w231840 hJ1 (w588651 t ht)).continuousAt).comp_continuousWithinAt (hf t ht)

theorem w134595 {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.subset

theorem w287469 (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => p.evalEval z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => (Polynomial.monomial n a).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [Polynomial.evalEval, Polynomial.eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem w582453 (w620031 : w099071.J.w108132) (N : ℕ) (f g : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, w528275 N (f t) (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, w528275 N (f t) (g t) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (h (1 / 2) ⟨by norm_num, by norm_num⟩) (w099071.w684496 _ _)
    · exact h0
  obtain ⟨Φ, -, hΦ⟩ := w620031 N hN
  have hc : ContinuousOn (fun t => Φ.evalEval (f t) (g t)) (Set.Icc 0 1) :=
    (w287469 Φ).comp_continuousOn (hf.prodMk hg)
  have h2 := w134595 hc continuousOn_const (fun t ht => (hΦ _ _).2 (h t ht))
  intro t ht
  exact (hΦ _ _).1 (h2 t ht)

theorem w323460 {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ s s' : w091487, f s = f s') : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have s0 : w091487 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := w134595 hf continuousOn_const (fun t ht => h ⟨t, ht⟩ s0)
  intro t ht
  rw [h2 t ht, h2 0 ⟨le_rfl, zero_le_one⟩]

theorem w968363 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem w136879 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u : F)
    (hu : u ∈ IntermediateField.adjoin C S) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [w968363]
  exact isAlgebraic_algebraMap (⟨u, hu⟩ : IntermediateField.adjoin C S)

theorem w301087 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u A B : F)
    (hA : A ∈ IntermediateField.adjoin C S) (hB : B ∈ IntermediateField.adjoin C S)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u = B) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  have w671926 : A ≠ 0 := by
    intro h0
    rcases hAB with h' | h'
    · exact h' h0
    · exact h' (by rw [← h, h0, zero_mul])
  have hu : u = B / A := (eq_div_iff w671926).2 (by rw [mul_comm]; exact h)
  apply w136879
  rw [hu]
  exact div_mem hB hA

theorem w649059 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u c2 c1 c0 : F)
    (h2 : c2 ∈ IntermediateField.adjoin C S) (h1 : c1 ∈ IntermediateField.adjoin C S)
    (h0 : c0 ∈ IntermediateField.adjoin C S) (w009678 : c2 ≠ 0)
    (h : c2 * u ^ 2 + c1 * u + c0 = 0) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [w968363]
  set E := IntermediateField.adjoin C S
  refine ⟨Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) * Polynomial.X +
    Polynomial.C (⟨c0, h0⟩ : E), ?_, ?_⟩
  · intro hp
    have h3 : (Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) *
        Polynomial.X + Polynomial.C (⟨c0, h0⟩ : E)).coeff 2 = (⟨c2, h2⟩ : E) := by
      simp
    rw [hp, Polynomial.coeff_zero] at h3
    exact w009678 (by simpa using congrArg Subtype.val h3.symm)
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact h

theorem w243611 {C F : Type} [Field C] [Field F] [Algebra C F] {u v : F} (huv : u ≠ v)
    (hI : (AlgebraicIndependent.matroid C F).Indep {u, v}) (H : MvPolynomial (Fin 2) C)
    (hH : H ≠ 0) (h : MvPolynomial.aeval ![u, v] H = 0) : False := by
  have hi : AlgebraicIndependent C ((↑) : ({u, v} : Set F) → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hI
  let f : Fin 2 → ({u, v} : Set F) := ![⟨u, by simp⟩, ⟨v, by simp⟩]
  have hf : Function.Injective f := by
    intro a b hab
    have w573381 := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd w573381 huv
    · exact absurd w573381.symm huv
    · rfl
  have hcomp : ((↑) : ({u, v} : Set F) → F) ∘ f = ![u, v] := w023532 _ _ _ rfl rfl
  have h2 : MvPolynomial.aeval ((↑) : ({u, v} : Set F) → F) (MvPolynomial.rename f H) = 0 := by
    rw [MvPolynomial.aeval_rename, hcomp]
    exact h
  have h3 := (algebraicIndependent_iff.1 hi) _ h2
  exact hH (MvPolynomial.rename_injective f hf (by rw [h3, map_zero]))

theorem w722144 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0) :
    w211692.v857391 C S ≤ 1 := by
  by_contra hlt
  have h2 : (2 : ℕ∞) ≤ w211692.v857391 C S := by
    have h1 : (1 : ℕ∞) < w211692.v857391 C S := lt_of_not_ge hlt
    have h3 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h3
  obtain ⟨I, hIS, hI, hIc⟩ := Matroid.le_eRk_iff.1 h2
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.1 hIc
  obtain ⟨H, hH, w152520⟩ := h u (hIS (by simp)) v (hIS (by simp)) huv
  exact w243611 huv hI H hH w152520

theorem w400976 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : w211692.v857391 C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra w713276
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact w713276 ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem w412693 {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (H : MvPolynomial (Fin 2) C) (hH : H ≠ 0)
    (h : MvPolynomial.aeval ![algebraMap C F c * u, algebraMap C F c * v] H = 0) :
    ∃ H' : MvPolynomial (Fin 2) C, H' ≠ 0 ∧ MvPolynomial.aeval ![u, v] H' = 0 := by
  refine ⟨MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) H, ?_, ?_⟩
  · intro h0
    apply hH
    have h1 := congrArg (MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ * MvPolynomial.X j)) h0
    rw [MvPolynomial.bind₁_bind₁, map_zero] at h1
    have w759487 : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ *
        MvPolynomial.X j) (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
      funext j
      rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
        ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
    rw [w759487, MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h1
    exact h1
  · rw [MvPolynomial.aeval_bind₁]
    have hf : (fun j : Fin 2 => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X j)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      apply w023532 <;> simp
    rw [hf]
    exact h

theorem w278811 (w964524 : w835537) (w450000 : IntermediateField ℚ ℂ) [Countable w450000] {n : ℕ}
    (w332746 : Fin n → w964983) :
    ∃ s0 : w091487, ∀ p : MvPolynomial (Fin n) w450000,
      MvPolynomial.aeval (fun i => (w332746 i : w091487 → ℂ) s0) p = 0 →
        ∀ s : w091487, MvPolynomial.aeval (fun i => (w332746 i : w091487 → ℂ) s) p = 0 := by
  let w548667 : MvPolynomial (Fin n) w450000 → w964983 := fun p =>
    MvPolynomial.aeval w332746 (MvPolynomial.map (algebraMap w450000 ℂ) p)
  have hfp : ∀ p s, (w548667 p : w091487 → ℂ) s = MvPolynomial.aeval (fun i => (w332746 i : w091487 → ℂ) s) p := by
    intro p s
    simp only [w548667]
    rw [w969173, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  haveI : Countable (MvPolynomial (Fin n) w450000) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let w839332 : Set w091487 := ⋃ p ∈ {p : MvPolynomial (Fin n) w450000 | w548667 p ≠ 0},
    {s | (w548667 p : w091487 → ℂ) s = 0}
  have w967068 : w839332.Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun p hp =>
      w964524 (w548667 p : w091487 → ℂ) (w548667 p).2 (fun h => hp (Subtype.ext h)))
  have hunc : ¬ (Set.univ : Set w091487).Countable := by
    intro h
    have h1 := Cardinal.mk_Ioo_real (a := 0) (b := 1) (by norm_num)
    have h2 : Cardinal.mk w091487 ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [h1] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨s0, hs0⟩ : ∃ s0 : w091487, s0 ∉ w839332 := by
    by_contra hc
    push_neg at hc
    exact hunc (w967068.mono (fun s _ => hc s))
  refine ⟨s0, fun p hp s => ?_⟩
  by_contra w713276
  have hp0 : w548667 p ≠ 0 := by
    intro h
    apply w713276
    rw [← hfp, h]
    rfl
  exact hs0 (Set.mem_biUnion hp0 (by show (w548667 p : w091487 → ℂ) s0 = 0; rw [hfp]; exact hp))

theorem w594072 [IsDomain w964983] (w450000 : IntermediateField ℚ ℂ) {n : ℕ}
    (y : Fin n → FractionRing w964983) (p : MvPolynomial (Fin n) w450000) :
    MvPolynomial.aeval y p = MvPolynomial.aeval y (MvPolynomial.map (algebraMap w450000 ℂ) p) :=
  (MvPolynomial.aeval_map_algebraMap ℂ y p).symm

theorem w037092 (K0 : IntermediateField ℚ ℂ) (hFG : K0.FG) {n : ℕ} (w790841 : Fin n → ℂ)
    (J : Finset (Fin n)) : Countable (w725293 K0 w790841 J) := by
  obtain ⟨S, hS⟩ := hFG
  have hK0 : (K0 : Set ℂ).Countable := by
    have h := w712734 (F := ℚ) (S : Set ℂ) S.countable_toSet
    rw [hS] at h
    exact Set.countable_coe_iff.1 h
  have hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono (fun x hx => (mem_algebraicClosure_iff).1 hx)
  exact w712734 (F := ℚ) _ ((hQb.union hK0).union ((Set.toFinite _).image w790841).countable)

theorem w234787 (w450000 : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ w450000) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin w340002 ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin w450000 ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin w340002 ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin w450000 ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) w450000 ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((w450000 : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v w573381
      rcases w573381 with w573381 | w573381
      · left
        exact hQb w573381
      · right
        exact w573381
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin w340002 ({x} : Set ℂ) →+* IntermediateField.adjoin w450000 ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin w340002 ({x} : Set ℂ))
      (IntermediateField.adjoin w450000 ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin w340002 ({x} : Set ℂ))
      (IntermediateField.adjoin w450000 ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin w450000 ({x} : Set ℂ))

theorem w445809 [IsDomain w964983] (D : Derivation ℂ (FractionRing w964983) (FractionRing w964983))
    (hD : ∀ f : w964983, ∃ g : w964983, (g : w091487 → ℂ) = v409239 f ∧
      D (algebraMap w964983 (FractionRing w964983) f) = algebraMap w964983 (FractionRing w964983) g)
    (f u w : w964983) (h : ∀ s, v409239 f s = v409239 u s * (w : w091487 → ℂ) s) :
    D (algebraMap w964983 (FractionRing w964983) f) =
      D (algebraMap w964983 (FractionRing w964983) u) * algebraMap w964983 (FractionRing w964983) w := by
  obtain ⟨w341874, hgf, hDf⟩ := hD f
  obtain ⟨w884060, hgu, w575570⟩ := hD u
  have hg : w341874 = w884060 * w := by
    apply Subtype.ext
    funext s
    show (w341874 : w091487 → ℂ) s = (w884060 : w091487 → ℂ) s * (w : w091487 → ℂ) s
    rw [hgf, hgu]
    exact h s
  rw [hDf, w575570, hg, map_mul]

theorem w642644 [IsDomain w964983] (Q R X : w964983) (hQR : ∀ s, (Q : w091487 → ℂ) s ^ 3 ≠ (R : w091487 → ℂ) s ^ 2)
    (hX : ∀ s, 1728 * (Q : w091487 → ℂ) s ^ 3 / ((Q : w091487 → ℂ) s ^ 3 - (R : w091487 → ℂ) s ^ 2) =
      (X : w091487 → ℂ) s) (s0 : w091487) :
    1728 * algebraMap w964983 (FractionRing w964983) Q ^ 3 /
        (algebraMap w964983 (FractionRing w964983) Q ^ 3 - algebraMap w964983 (FractionRing w964983) R ^ 2) =
      algebraMap w964983 (FractionRing w964983) X := by
  have w744560 := IsFractionRing.injective w964983 (FractionRing w964983)
  have hden : algebraMap w964983 (FractionRing w964983) Q ^ 3 - algebraMap w964983 (FractionRing w964983) R ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_pow, ← map_sub]
    intro h0
    have h1 : Q ^ 3 - R ^ 2 = 0 := w744560 (by rw [h0, map_zero])
    have h2 := congrArg (fun f : w964983 => (f : w091487 → ℂ) s0) h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.sub_apply, Pi.pow_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    exact hQR s0 (sub_eq_zero.1 h2)
  rw [div_eq_iff hden]
  have h3 : (1728 : w964983) * Q ^ 3 = X * (Q ^ 3 - R ^ 2) := by
    apply Subtype.ext
    funext s
    have hs := hX s
    have hd : (Q : w091487 → ℂ) s ^ 3 - (R : w091487 → ℂ) s ^ 2 ≠ 0 := sub_ne_zero.2 (hQR s)
    rw [div_eq_iff hd] at hs
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.mul_apply,
      Pi.sub_apply, Pi.pow_apply]
    rw [← hs]
    rfl
  have h4 := congrArg (algebraMap w964983 (FractionRing w964983)) h3
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h4
  exact h4

theorem w618697 {n : ℕ} (U : Finset (Fin n)) (w287700 : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, w287700 i k → w287700 k i) (hrefl : ∀ i, w287700 i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ w287700 i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, w287700 i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ w287700 i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, w417511, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at w417511
  refine ⟨T1, w417511.1, w417511.2, fun i hi => ?_⟩
  by_cases w941877 : i ∈ T1
  · exact ⟨i, w941877, hrefl i⟩
  by_contra hno
  push_neg at hno
  have w627888 : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi w417511.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact w417511.2 x hx y hy hxy
  have h1 := hmax _ w627888
  rw [Finset.card_insert_of_notMem w941877] at h1
  omega


section gen
variable [IsDomain w964983] [FaithfulSMul ℂ (FractionRing w964983)]

theorem w314097 (S : Set (FractionRing w964983)) (p q r s w v : w964983) (s0 : w091487)
    (hp : algebraMap w964983 (FractionRing w964983) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap w964983 (FractionRing w964983) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap w964983 (FractionRing w964983) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap w964983 (FractionRing w964983) s ∈ IntermediateField.adjoin ℂ S)
    (hw : algebraMap w964983 (FractionRing w964983) w ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = v * (r * w + s))
    (w557112 : (p : w091487 → ℂ) s0 * (s : w091487 → ℂ) s0 - (q : w091487 → ℂ) s0 * (r : w091487 → ℂ) s0 ≠ 0) :
    algebraMap w964983 (FractionRing w964983) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing w964983)).closure S := by
  have w744560 := IsFractionRing.injective w964983 (FractionRing w964983)
  have hA : algebraMap w964983 (FractionRing w964983) (r * w + s) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hr hw) hs
  have hB : algebraMap w964983 (FractionRing w964983) (p * w + q) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hp hw) hq
  refine w301087 S _ _ _ hA hB ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨w671926, hB0⟩ := hc
    have hA1 : (r : w091487 → ℂ) s0 * (w : w091487 → ℂ) s0 + (s : w091487 → ℂ) s0 = 0 :=
      congrArg (fun f : w964983 => (f : w091487 → ℂ) s0) (w744560 (w671926.trans (map_zero _).symm))
    have hB1 : (p : w091487 → ℂ) s0 * (w : w091487 → ℂ) s0 + (q : w091487 → ℂ) s0 = 0 :=
      congrArg (fun f : w964983 => (f : w091487 → ℂ) s0) (w744560 (hB0.trans (map_zero _).symm))
    apply w557112
    linear_combination ((p : w091487 → ℂ) s0) * hA1 - ((r : w091487 → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap w964983 (FractionRing w964983)) (by rw [hm]; exact mul_comm _ _)

theorem w263701 (S : Set (FractionRing w964983)) (p q r s v : w964983) (s0 : w091487)
    (hp : algebraMap w964983 (FractionRing w964983) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap w964983 (FractionRing w964983) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap w964983 (FractionRing w964983) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap w964983 (FractionRing w964983) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * v + q = v * (r * v + s)) (hr0 : (r : w091487 → ℂ) s0 ≠ 0) :
    algebraMap w964983 (FractionRing w964983) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing w964983)).closure S := by
  have w744560 := IsFractionRing.injective w964983 (FractionRing w964983)
  refine w649059 S _ (algebraMap w964983 (FractionRing w964983) r)
    (algebraMap w964983 (FractionRing w964983) s - algebraMap w964983 (FractionRing w964983) p)
    (- algebraMap w964983 (FractionRing w964983) q) hr (sub_mem hs hp) (neg_mem hq) ?_ ?_
  · intro h0
    exact hr0 (congrArg (fun f : w964983 => (f : w091487 → ℂ) s0) (w744560 (h0.trans (map_zero _).symm)))
  · have h2 := congrArg (algebraMap w964983 (FractionRing w964983)) hm
    simp only [map_add, map_mul] at h2
    linear_combination (-1 : FractionRing w964983) * h2

theorem w430934 (S : Set (FractionRing w964983)) (p q r s w : w964983) (c : ℂ) (s0 : w091487)
    (hp : algebraMap w964983 (FractionRing w964983) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap w964983 (FractionRing w964983) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap w964983 (FractionRing w964983) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap w964983 (FractionRing w964983) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = algebraMap ℂ w964983 c * (r * w + s))
    (w557112 : (p : w091487 → ℂ) s0 * (s : w091487 → ℂ) s0 - (q : w091487 → ℂ) s0 * (r : w091487 → ℂ) s0 ≠ 0) :
    algebraMap w964983 (FractionRing w964983) w ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing w964983)).closure S := by
  have w744560 := IsFractionRing.injective w964983 (FractionRing w964983)
  have hc : algebraMap w964983 (FractionRing w964983) (algebraMap ℂ w964983 c) ∈ IntermediateField.adjoin ℂ S := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ _
  have hA : algebraMap w964983 (FractionRing w964983) (p - algebraMap ℂ w964983 c * r) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem hp (mul_mem hc hr)
  have hB : algebraMap w964983 (FractionRing w964983) (algebraMap ℂ w964983 c * s - q) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem hc hs) hq
  refine w301087 S _ _ _ hA hB ?_ ?_
  · by_contra hcon
    push_neg at hcon
    obtain ⟨w671926, hB0⟩ := hcon
    have hA1 : (p : w091487 → ℂ) s0 - c * (r : w091487 → ℂ) s0 = 0 :=
      congrArg (fun f : w964983 => (f : w091487 → ℂ) s0) (w744560 (w671926.trans (map_zero _).symm))
    have hB1 : c * (s : w091487 → ℂ) s0 - (q : w091487 → ℂ) s0 = 0 :=
      congrArg (fun f : w964983 => (f : w091487 → ℂ) s0) (w744560 (hB0.trans (map_zero _).symm))
    apply w557112
    linear_combination ((s : w091487 → ℂ) s0) * hA1 + ((r : w091487 → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap w964983 (FractionRing w964983)) (by linear_combination hm)

end gen

theorem w096442 [IsDomain w964983] [FaithfulSMul ℂ (FractionRing w964983)] {n : ℕ} (T w145145 : Finset (Fin n)) (a : Fin n → Fin n)
    (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ → Fin n → ℂ) (w790841 : Fin n → ℂ) (w965514 : v088177 T w145145 a w790841) (w636541 : w650034 w413139 a w145145 g z)
    (J : Finset (Fin n)) (w513829 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
    (Z : Fin n → w964983) (w512847 : ∀ i s, (Z i : w091487 → ℂ) s = z s i) :
    ∃ S : Set (FractionRing w964983),
      w211692.v857391 ℂ S ≤ 1 + ((T.card - ((J \ w145145).image a).card : ℕ) : ℕ∞) ∧
      ∀ i, algebraMap w964983 (FractionRing w964983) (Z i) ∈
        (AlgebraicIndependent.matroid ℂ (FractionRing w964983)).closure S := by
  classical
  obtain ⟨hgA, -, -, w167635, hH⟩ := w636541
  obtain ⟨-, w916197, -, hoff⟩ := w965514
  have hIoo : ∀ s : w091487, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : w091487 := ⟨1 / 2, by norm_num, by norm_num⟩
  have w744560 := IsFractionRing.injective w964983 (FractionRing w964983)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing w964983)
  let w141995 : Fin n → Fin 2 → Fin 2 → w964983 := fun i r s =>
    ⟨fun u => g u i r s, w863272 _ (hgA i r s).2⟩
  let w516711 : Set (FractionRing w964983) :=
    Set.range (fun q : Fin n × Fin 2 × Fin 2 => algebraMap w964983 (FractionRing w964983) (w141995 q.1 q.2.1 q.2.2))
  let X := (J \ w145145).image a
  let w381933 : Set (FractionRing w964983) := (fun k => algebraMap w964983 (FractionRing w964983) (Z k)) '' ↑(T \ X)
  have w029736 : X ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact (hoff j (Finset.mem_sdiff.1 hj).2).1
  have w961278 : ∀ S : Set (FractionRing w964983), w516711 ⊆ S → ∀ i r s,
      algebraMap w964983 (FractionRing w964983) (w141995 i r s) ∈ IntermediateField.adjoin ℂ S :=
    fun S hS i r s => IntermediateField.subset_adjoin ℂ S (hS ⟨(i, r, s), rfl⟩)
  have w114136 : ∀ i, w141995 i 0 0 * Z (a i) + w141995 i 0 1 = Z i * (w141995 i 1 0 * Z (a i) + w141995 i 1 1) := by
    intro i
    apply Subtype.ext
    funext s
    show g s i 0 0 * (Z (a i) : w091487 → ℂ) s + g s i 0 1 =
      (Z i : w091487 → ℂ) s * (g s i 1 0 * (Z (a i) : w091487 → ℂ) s + g s i 1 1)
    rw [w512847, w512847]
    exact ((w167635 s (hIoo s)).2 i).2.2.1
  have w557112 : ∀ i (s : w091487), g s i 0 0 * g s i 1 1 - g s i 0 1 * g s i 1 0 ≠ 0 := by
    intro i s
    rw [← Matrix.det_fin_two]
    exact ((w167635 s (hIoo s)).2 i).2.1
  have hdet' : ∀ i, (w141995 i 0 0 : w091487 → ℂ) s0 * (w141995 i 1 1 : w091487 → ℂ) s0 -
      (w141995 i 0 1 : w091487 → ℂ) s0 * (w141995 i 1 0 : w091487 → ℂ) s0 ≠ 0 := fun i => w557112 i s0
  have w745081 : ∀ i, ∀ S : Set (FractionRing w964983), w516711 ⊆ S →
      algebraMap w964983 (FractionRing w964983) (Z (a i)) ∈ S →
        algebraMap w964983 (FractionRing w964983) (Z i) ∈ M.closure S := fun i S w707638 hZS =>
    w314097 S _ _ _ _ _ _ s0 (w961278 S w707638 _ _ _) (w961278 S w707638 _ _ _) (w961278 S w707638 _ _ _)
      (w961278 S w707638 _ _ _) (IntermediateField.subset_adjoin ℂ S hZS) (w114136 i) (hdet' i)
  have w672386 : ∀ i ∈ w145145, ∀ S : Set (FractionRing w964983), w516711 ⊆ S →
      algebraMap w964983 (FractionRing w964983) (Z i) ∈ M.closure S := by
    intro i hi S w707638
    have hm := w114136 i
    rw [w916197 i hi] at hm
    exact w263701 S _ _ _ _ _ s0 (w961278 S w707638 _ _ _) (w961278 S w707638 _ _ _) (w961278 S w707638 _ _ _)
      (w961278 S w707638 _ _ _) hm (((w167635 s0 (hIoo s0)).2 i).2.2.2 hi)
  have hjc : ∀ j ∈ J, j ∉ w145145 → ∀ S : Set (FractionRing w964983), w516711 ⊆ S →
      algebraMap w964983 (FractionRing w964983) (Z (a j)) ∈ M.closure S := by
    intro j hj _ S w707638
    have hconst : Z j = algebraMap ℂ w964983 (z 0 j) := by
      apply Subtype.ext
      funext s
      show (Z j : w091487 → ℂ) s = z 0 j
      rw [w512847]
      exact (w513829 j).1 hj s (hIoo s)
    have hm := w114136 j
    rw [hconst] at hm
    exact w430934 S _ _ _ _ _ _ s0 (w961278 S w707638 _ _ _) (w961278 S w707638 _ _ _) (w961278 S w707638 _ _ _)
      (w961278 S w707638 _ _ _) hm (hdet' j)
  have w407894 : ∀ i, algebraMap w964983 (FractionRing w964983) (Z i) ∈ M.closure (w516711 ∪ w381933) := by
    intro i
    by_cases hi : i ∈ w145145
    · exact w672386 i hi _ Set.subset_union_left
    · obtain ⟨w404379, -, -⟩ := hoff i hi
      have w660618 : algebraMap w964983 (FractionRing w964983) (Z (a i)) ∈ M.closure (w516711 ∪ w381933) := by
        by_cases hX : a i ∈ X
        · obtain ⟨j, hj, w110581⟩ := Finset.mem_image.1 hX
          rw [Finset.mem_sdiff] at hj
          rw [← w110581]
          exact hjc j hj.1 hj.2 _ Set.subset_union_left
        · exact M.subset_closure _ (Set.subset_univ _)
            (Or.inr ⟨a i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨w404379, hX⟩), rfl⟩)
      have h1 := w745081 i (w516711 ∪ {algebraMap w964983 (FractionRing w964983) (Z (a i))})
        Set.subset_union_left (Or.inr rfl)
      exact M.closure_subset_closure_of_subset_closure
        (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (Set.subset_univ _)))
          (Set.singleton_subset_iff.2 w660618)) h1
  have w417284 : w211692.v857391 ℂ w516711 ≤ 1 := by
    apply w722144
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    obtain ⟨H, w152520, w528251⟩ := hH p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
    exact ⟨H, w152520, (w205089 _ _ H).2 (fun s => w528251 s (hIoo s))⟩
  have w796781 : w211692.v857391 ℂ w381933 ≤ ((T.card - X.card : ℕ) : ℕ∞) := by
    refine (M.eRk_le_encard w381933).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset w029736]
  refine ⟨w516711 ∪ w381933, ?_, w407894⟩
  calc w211692.v857391 ℂ (w516711 ∪ w381933) ≤ w211692.v857391 ℂ w516711 + w211692.v857391 ℂ w381933 := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ 1 + ((T.card - X.card : ℕ) : ℕ∞) := add_le_add w417284 w796781

theorem w637487 [IsDomain w964983] [FaithfulSMul ℂ (FractionRing w964983)] (w686731 : w211692.w578116) (w604003 : w694838)
    (w840424 : w886707) (w857782 : v999912) (w620031 : w099071.J.w108132) (hJ1 : w099071.P.w585370) {n : ℕ} (T w145145 : Finset (Fin n))
    (a : Fin n → Fin n) (w413139 : Finset (MvPolynomial (Fin n) ℂ))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (w790841 : Fin n → ℂ)
    (w965514 : v088177 T w145145 a w790841) (w636541 : w650034 w413139 a w145145 g z) (J : Finset (Fin n))
    (w513829 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) (T1 : Finset (Fin n))
    (w271134 : Disjoint T1 J) (w176847 : T1.Nonempty)
    (w683248 : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, w528275 N (w211692.w478872 (z t i)) (w211692.w478872 (z t k)))
    (Z w332746 : Fin n → w964983) (w512847 : ∀ i s, (Z i : w091487 → ℂ) s = z s i)
    (w988594 : ∀ i s, (w332746 i : w091487 → ℂ) s = w211692.w478872 (z s i)) :
    (T1.card : ℕ∞) ≤ ((T.card - ((J \ w145145).image a).card : ℕ) : ℕ∞) +
      w211692.v857391 ℂ ((fun i => algebraMap w964983 (FractionRing w964983) (w332746 i)) '' ↑T1) := by
  classical
  have w825439 := w636541
  obtain ⟨-, w338755, -, w167635, -⟩ := w636541
  have w588651 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((w167635 t ht).2 i).1
  have hIoo : ∀ s : w091487, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : w091487 := ⟨1 / 2, by norm_num, by norm_num⟩
  have w744560 := IsFractionRing.injective w964983 (FractionRing w964983)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing w964983)
  have hz : ∀ i (s : w091487), 0 < ((Z i : w091487 → ℂ) s).im := fun i s => by
    rw [w512847]
    exact w588651 s (hIoo s) i
  have w324253 : ∀ i, i ∉ J → ∃ s s' : w091487, (Z i : w091487 → ℂ) s ≠ (Z i : w091487 → ℂ) s' := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [w513829]
    exact w323460 (w338755 i).1 (fun s s' => by
      show z s i = z s' i
      rw [← w512847, ← w512847]
      exact hc s s')
  have w263339 := fun i => w840424 (Z i : w091487 → ℂ) (Z i).2 (hz i)
  let w563421 : Fin n → w964983 := fun i => ⟨_, (w263339 i).1⟩
  let w282952 : Fin n → w964983 := fun i => ⟨_, (w263339 i).2.1⟩
  let w272274 : Fin n → w964983 := fun i => ⟨_, (w263339 i).2.2.1⟩
  let w379299 : Fin n → w964983 := fun i => ⟨_, (w263339 i).2.2.2.1⟩
  have heqs : ∀ i (s : w091487),
      v409239 (w282952 i) s = v409239 (w563421 i) s * ((w282952 i : w091487 → ℂ) s ^ 2 - (w272274 i : w091487 → ℂ) s) ∧
      v409239 (w272274 i) s = v409239 (w563421 i) s * (4 * ((w282952 i : w091487 → ℂ) s * (w272274 i : w091487 → ℂ) s -
        (w379299 i : w091487 → ℂ) s)) ∧
      v409239 (w379299 i) s = v409239 (w563421 i) s * (6 * ((w282952 i : w091487 → ℂ) s * (w379299 i : w091487 → ℂ) s -
        (w272274 i : w091487 → ℂ) s ^ 2)) ∧
      (w272274 i : w091487 → ℂ) s ^ 3 ≠ (w379299 i : w091487 → ℂ) s ^ 2 ∧
      1728 * (w272274 i : w091487 → ℂ) s ^ 3 / ((w272274 i : w091487 → ℂ) s ^ 3 - (w379299 i : w091487 → ℂ) s ^ 2) =
        (w332746 i : w091487 → ℂ) s := by
    intro i s
    have h := (w263339 i).2.2.2.2.1 s
    dsimp only at h
    obtain ⟨e1, e2, w694113, w033666, w574061⟩ := h
    refine ⟨e1, e2, w694113, w033666, ?_⟩
    rw [w988594, ← w512847]
    exact w574061
  set c0 : ℂ := 2 * ↑Real.pi * Complex.I / 12 with w312233
  have hc0 : c0 ≠ 0 := by
    rw [w312233]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
  have htA : ∀ j, w563421 j = algebraMap ℂ w964983 c0 * Z j := by
    intro j
    apply Subtype.ext
    funext s
    show 2 * ↑Real.pi * Complex.I * (Z j : w091487 → ℂ) s / 12 = c0 * (Z j : w091487 → ℂ) s
    rw [w312233]
    ring
  have w654578 : ∀ j, algebraMap w964983 (FractionRing w964983) (w563421 j) =
      algebraMap ℂ (FractionRing w964983) c0 * algebraMap w964983 (FractionRing w964983) (Z j) := by
    intro j
    rw [htA, map_mul, ← IsScalarTower.algebraMap_apply]
  unfold w694838 at w604003
  obtain ⟨D, hD1, w750152⟩ := @w604003 inferInstance
  haveI : Nonempty T1 := ⟨⟨w176847.choose, w176847.choose_spec⟩⟩
  have w378312 : ∀ i : T1, D (algebraMap w964983 (FractionRing w964983) (w563421 i)) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := w750152 _ h0
    rw [IsScalarTower.algebraMap_apply ℂ w964983 (FractionRing w964983)] at hc
    have w009678 := w744560 hc
    obtain ⟨s, s', hss⟩ := w324253 i (Finset.disjoint_left.1 w271134 i.2)
    have e1 : c = 2 * ↑Real.pi * Complex.I * (Z i : w091487 → ℂ) s / 12 :=
      congrArg (fun f : w964983 => (f : w091487 → ℂ) s) w009678
    have e2 : c = 2 * ↑Real.pi * Complex.I * (Z i : w091487 → ℂ) s' / 12 :=
      congrArg (fun f : w964983 => (f : w091487 → ℂ) s') w009678
    apply hss
    have h3 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h3
  have hQR : ∀ i : T1, algebraMap w964983 (FractionRing w964983) (w272274 i) ^ 3 ≠
      algebraMap w964983 (FractionRing w964983) (w379299 i) ^ 2 := by
    intro i h0
    rw [← map_pow, ← map_pow] at h0
    have h1 := w744560 h0
    have h2 : (w272274 i : w091487 → ℂ) s0 ^ 3 = (w379299 i : w091487 → ℂ) s0 ^ 2 :=
      congrArg (fun f : w964983 => (f : w091487 → ℂ) s0) h1
    exact (heqs i s0).2.2.2.1 h2
  have w214820 : ∀ i : T1,
      D (algebraMap w964983 (FractionRing w964983) (w282952 i)) = D (algebraMap w964983 (FractionRing w964983) (w563421 i)) *
        (algebraMap w964983 (FractionRing w964983) (w282952 i) ^ 2 - algebraMap w964983 (FractionRing w964983) (w272274 i)) ∧
      D (algebraMap w964983 (FractionRing w964983) (w272274 i)) = D (algebraMap w964983 (FractionRing w964983) (w563421 i)) *
        (4 * (algebraMap w964983 (FractionRing w964983) (w282952 i) * algebraMap w964983 (FractionRing w964983) (w272274 i) -
          algebraMap w964983 (FractionRing w964983) (w379299 i))) ∧
      D (algebraMap w964983 (FractionRing w964983) (w379299 i)) = D (algebraMap w964983 (FractionRing w964983) (w563421 i)) *
        (6 * (algebraMap w964983 (FractionRing w964983) (w282952 i) * algebraMap w964983 (FractionRing w964983) (w379299 i) -
          algebraMap w964983 (FractionRing w964983) (w272274 i) ^ 2)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [w445809 D hD1 (w282952 i) (w563421 i) (w282952 i ^ 2 - w272274 i) (fun s => (heqs i s).1), map_sub, map_pow]
    · rw [w445809 D hD1 (w272274 i) (w563421 i) (algebraMap ℂ w964983 4 * (w282952 i * w272274 i - w379299 i))
        (fun s => (heqs i s).2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul]
    · rw [w445809 D hD1 (w379299 i) (w563421 i) (algebraMap ℂ w964983 6 * (w282952 i * w379299 i - w272274 i ^ 2))
        (fun s => (heqs i s).2.2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul, map_pow]
  have hxx : ∀ i : T1, w211692.w178212 (fun j : T1 => algebraMap w964983 (FractionRing w964983) (w272274 j))
      (fun j : T1 => algebraMap w964983 (FractionRing w964983) (w379299 j)) i =
        algebraMap w964983 (FractionRing w964983) (w332746 i) := fun i =>
    w642644 (w272274 i) (w379299 i) (w332746 i) (fun s => (heqs i s).2.2.2.1) (fun s => (heqs i s).2.2.2.2) s0
  rcases w686731 ℂ (FractionRing w964983) D w750152 T1 (fun i => algebraMap w964983 (FractionRing w964983) (w563421 i))
      (fun i => algebraMap w964983 (FractionRing w964983) (w282952 i)) (fun i => algebraMap w964983 (FractionRing w964983) (w272274 i))
      (fun i => algebraMap w964983 (FractionRing w964983) (w379299 i)) w378312 hQR w214820 with hA | ⟨i, k, hik, hr1, w367731⟩
  · have hrx : Set.range (w211692.w178212 (fun j : T1 => algebraMap w964983 (FractionRing w964983) (w272274 j))
        (fun j : T1 => algebraMap w964983 (FractionRing w964983) (w379299 j))) =
          (fun i => algebraMap w964983 (FractionRing w964983) (w332746 i)) '' ↑T1 := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, (hxx i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, hxx ⟨i, hi⟩⟩
    obtain ⟨S, hS, hZS⟩ := w096442 T w145145 a w413139 g z w790841 w965514 w825439 J w513829 Z w512847
    have htS : Set.range (fun i : T1 => algebraMap w964983 (FractionRing w964983) (w563421 i)) ⊆ M.closure S := by
      rintro _ ⟨i, rfl⟩
      have h1 : algebraMap w964983 (FractionRing w964983) (w563421 i) ∈
          M.closure {algebraMap w964983 (FractionRing w964983) (Z i)} := by
        apply w136879
        rw [w654578]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ rfl)
      exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.2 (hZS i)) h1
    have w098450 : w211692.v857391 ℂ (Set.range fun i : T1 => algebraMap w964983 (FractionRing w964983) (w563421 i)) ≤
        1 + ((T.card - ((J \ w145145).image a).card : ℕ) : ℕ∞) :=
      ((M.eRk_mono htS).trans (M.eRk_closure_eq S).le).trans hS
    rw [hrx, Fintype.card_coe] at hA
    have h := hA.trans (add_le_add w098450 le_rfl)
    generalize w211692.v857391 ℂ ((fun i => algebraMap w964983 (FractionRing w964983) (w332746 i)) '' ↑T1) = r at h ⊢
    induction r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      norm_cast at h ⊢
      omega
  · exfalso
    have hik' : (i : Fin n) ≠ k := fun h => hik (Subtype.ext h)
    beta_reduce at hr1 w367731
    obtain ⟨H, w152520, w528251⟩ := w400976 _ _ hr1
    rw [w654578, w654578] at w528251
    obtain ⟨H', w231329, w977343⟩ := w412693 c0 hc0 _ _ H w152520 w528251
    rw [w205089] at w977343
    obtain ⟨G, w736210, w415612⟩ := w400976 _ _ w367731
    rw [hxx, hxx, w205089] at w415612
    obtain ⟨N, -, hN⟩ := w857782 (Z i) (Z k) (Z i).2 (Z k).2 (hz i) (hz k)
      (w324253 i (Finset.disjoint_left.1 w271134 i.2)) (w324253 k (Finset.disjoint_left.1 w271134 k.2))
      H' G w231329 w736210 w977343 (fun s => by rw [w512847, w512847, ← w988594, ← w988594]; exact w415612 s)
    refine w683248 i i.2 k k.2 hik' N (w582453 w620031 N _ _
      (w966948 hJ1 _ (w338755 i).1 (fun t ht => w588651 t ht i))
      (w966948 hJ1 _ (w338755 k).1 (fun t ht => w588651 t ht k)) (fun t ht => ?_))
    have h5 := hN ⟨t, ht⟩
    rw [w512847, w512847] at h5
    exact h5

theorem w962431 (w969926 : w211692.S.w320044) (w590216 : w211692.S.w385055) (w656396 : w576074) (w964524 : w835537) (w604003 : w694838)
    (w586742 : w032072) (w840424 : w886707) (w857782 : v999912) (w240912 : w811975) (hJ1 : w099071.P.w585370) (w620031 : w099071.J.w108132)
    (w968288 : w099071.J.w446259) : w513889 := by
  intro w686731 n K0 hFG T w145145 a w413139 g z w790841 w965514 w636541 w333658
  classical
  haveI : IsDomain w964983 := w656396
  haveI : FaithfulSMul ℂ (FractionRing w964983) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (FractionRing w964983)).2
      (algebraMap ℂ (FractionRing w964983)).injective
  have w825439 := w636541
  obtain ⟨-, w338755, hnc, w167635, -⟩ := w636541
  have w588651 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((w167635 t ht).2 i).1
  have hIoo : ∀ s : w091487, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  have w744560 := IsFractionRing.injective w964983 (FractionRing w964983)
  let Z : Fin n → w964983 := fun i => ⟨fun s => z s i, w863272 _ (w338755 i).2⟩
  have w512847 : ∀ i s, (Z i : w091487 → ℂ) s = z s i := fun _ _ => rfl
  let w332746 : Fin n → w964983 := fun i => ⟨fun s => w211692.w478872 (z s i), w863272 _ (fun t ht =>
    w957783 hJ1 _ t ((w338755 i).2 t ht) (w588651 t (Set.Ioo_subset_Icc_self ht) i))⟩
  have w988594 : ∀ i s, (w332746 i : w091487 → ℂ) s = w211692.w478872 (z s i) := fun _ _ => rfl
  let J : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
  have w513829 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i := fun i => by simp [J]
  have w173942 : J ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht, w713276⟩ := hnc
    apply w713276
    funext i
    exact (w513829 i).1 (h ▸ Finset.mem_univ i) t ht
  have w112573 : ∀ i, i ∉ J → ∃ s s' : w091487, z s i ≠ z s' i := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [w513829]
    exact w323460 (w338755 i).1 hc
  let w287700 : Fin n → Fin n → Prop := fun i k =>
    ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, w528275 N (w211692.w478872 (z t i)) (w211692.w478872 (z t k))
  obtain ⟨T1, w181178, w517699, w119454⟩ := w618697 (Finset.univ \ J) w287700
    (fun i k ⟨N, h⟩ => ⟨N, fun t ht => w968288 _ _ _ (h t ht)⟩)
    (fun i => (⟨1, fun t ht => w150428 (w588651 t ht i)⟩ :
      ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, w528275 N (w211692.w478872 (z t i)) (w211692.w478872 (z t i))))
  have w271134 : Disjoint T1 J := by
    rw [Finset.disjoint_left]
    intro i hi w028466
    exact (Finset.mem_sdiff.1 (w181178 hi)).2 w028466
  have w176847 : T1.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push_neg at h
      exact w173942 (Finset.eq_univ_of_forall h)
    obtain ⟨k, hk, -⟩ := w119454 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk⟩
  have w683248 : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, w528275 N (w211692.w478872 (z t i)) (w211692.w478872 (z t k)) :=
    fun i hi k hk hik N hN => w517699 i hi k hk hik ⟨N, hN⟩
  have w359813 := w637487 w686731 w604003 w840424 w857782 w620031 hJ1 T w145145 a w413139 g z w790841 w965514 w825439 J w513829 T1 w271134
    w176847 w683248 Z w332746 w512847 w988594
  haveI : Countable (w725293 K0 w790841 J) := w037092 K0 hFG w790841 J
  obtain ⟨s0, hs0⟩ := w278811 w964524 (w725293 K0 w790841 J) w332746
  let x0 : Fin n → ℂ := fun i => w211692.w478872 (z s0 i)
  have hiff : ∀ p : MvPolynomial (Fin n) (w725293 K0 w790841 J), MvPolynomial.aeval x0 p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap w964983 (FractionRing w964983) (w332746 i)) p = 0 := by
    intro p
    rw [w594072, w153070]
    constructor
    · intro h s
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hs0 p h s
    · intro h
      have h1 := h s0
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h1
      exact h1
  have w742811 := w590216 (w725293 K0 w790841 J) ℂ (FractionRing w964983) (Fin n) x0
    (fun i => algebraMap w964983 (FractionRing w964983) (w332746 i)) hiff ↑T1
  have w678804 := w969926 (w725293 K0 w790841 J) ℂ (FractionRing w964983)
    ((fun i => algebraMap w964983 (FractionRing w964983) (w332746 i)) '' ↑T1)
  obtain ⟨I', hI'⟩ :=
    ((AlgebraicIndependent.matroid (w725293 K0 w790841 J) ℂ).comap x0).exists_isBasis' (↑T1 : Set (Fin n))
  obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin n), (↑I : Set (Fin n)) = I' :=
    ⟨(Set.toFinite I').toFinset, Set.Finite.coe_toFinset _⟩
  have w070297 : I ⊆ T1 := fun i hi => Finset.mem_coe.1 (hI'.subset (Finset.mem_coe.2 hi))
  have w317442 : (I.card : ℕ∞) = w211692.v857391 (w725293 K0 w790841 J) (x0 '' ↑T1) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hI'.encard_eq_eRk, Matroid.eRk_comap]
    rfl
  have w978447 : w211692.v857391 ℂ ((fun i => algebraMap w964983 (FractionRing w964983) (w332746 i)) '' ↑T1) ≤ (I.card : ℕ∞) :=
    w678804.trans (w742811.symm.trans w317442.symm).le
  have hindep : AlgebraicIndependent (w725293 K0 w790841 J) (fun i : I => x0 i) := by
    have h := hI'.indep
    rw [Matroid.comap_indep_iff] at h
    exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)
  have w005232 : ∀ k ∈ T1, x0 k ∈ (AlgebraicIndependent.matroid (w725293 K0 w790841 J) ℂ).closure (x0 '' ↑I) := by
    intro k hk
    have h1 : (↑T1 : Set (Fin n)) ⊆
        ((AlgebraicIndependent.matroid (w725293 K0 w790841 J) ℂ).comap x0).closure ↑I := by
      rw [hI'.closure_eq_closure]
      exact Matroid.subset_closure _ _ (by simp)
    have h := h1 (Finset.mem_coe.2 hk)
    rw [Matroid.comap_closure_eq] at h
    exact h
  have w214098 : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI0
    obtain ⟨k, hk⟩ := w176847
    have w492424 : k ∉ J := Finset.disjoint_left.1 w271134 hk
    have w250114 := (w840424 (Z k : w091487 → ℂ) (Z k).2 (fun s => w588651 s (hIoo s) k)).2.2.2.2.2
    obtain ⟨s, s', hss⟩ := w250114 (w112573 k w492424)
    have w592256 : Transcendental ℂ (w332746 k) := w586742 (w332746 k) ⟨s, s', hss⟩
    have w046262 : Transcendental ℂ (algebraMap w964983 (FractionRing w964983) (w332746 k)) :=
      (transcendental_algebraMap_iff w744560).2 w592256
    have hind : (AlgebraicIndependent.matroid ℂ (FractionRing w964983)).Indep
        {algebraMap w964983 (FractionRing w964983) (w332746 k)} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact algebraicIndependent_unique_type_iff.mpr w046262
    have hsub : {algebraMap w964983 (FractionRing w964983) (w332746 k)} ⊆
        (fun i => algebraMap w964983 (FractionRing w964983) (w332746 i)) '' ↑T1 :=
      Set.singleton_subset_iff.2 ⟨k, hk, rfl⟩
    have h1 := hind.encard_le_eRk_of_subset hsub
    rw [Set.encard_singleton] at h1
    have h2 : (1 : ℕ∞) ≤ (I.card : ℕ∞) := h1.trans w978447
    rw [hI0] at h2
    exact absurd h2 (by simp)
  have w455247 : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ w725293 K0 w790841 J :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  have w788222 : ∀ i ∈ J, w790841 i ∈ w725293 K0 w790841 J := fun i hi =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, Finset.mem_coe.2 hi, rfl⟩)
  have w843149 : ∀ i ∈ J, x0 i = w790841 i := by
    intro i hi
    show w211692.w478872 (z s0 i) = w790841 i
    rw [(w513829 i).1 hi s0 (hIoo s0)]
    exact congrFun w333658 i
  have halg : ∀ i, x0 i ∈ (AlgebraicIndependent.matroid (w725293 K0 w790841 J) ℂ).closure (x0 '' ↑I) := by
    intro i
    by_cases w028466 : i ∈ J
    · rw [w968363]
      have hmem : x0 i ∈ IntermediateField.adjoin (w725293 K0 w790841 J) (x0 '' ↑I) := by
        rw [w843149 i w028466]
        exact IntermediateField.algebraMap_mem _ (⟨w790841 i, w788222 i w028466⟩ : w725293 K0 w790841 J)
      exact isAlgebraic_algebraMap
        (⟨x0 i, hmem⟩ : IntermediateField.adjoin (w725293 K0 w790841 J) (x0 '' ↑I))
    · obtain ⟨k, hk, N, hN⟩ := w119454 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, w028466⟩)
      have h1 : w528275 N (x0 k) (x0 i) := w968288 _ _ _ (hN s0 (hIoo s0))
      have h2 := w234787 (w725293 K0 w790841 J) w455247 _ _ (w240912 N _ _ h1)
      have h3 : x0 i ∈ (AlgebraicIndependent.matroid (w725293 K0 w790841 J) ℂ).closure {x0 k} :=
        (w968363 _ _).2 h2
      exact (AlgebraicIndependent.matroid (w725293 K0 w790841 J) ℂ).closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.2 (w005232 k hk)) h3
  have hF : ∀ F : MvPolynomial (Fin n) (w725293 K0 w790841 J),
      MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval w790841 F = 0 := by
    intro F hF0
    have w264725 := hs0 F hF0
    let y : ℝ → Fin n → ℂ := fun t i => w211692.w478872 (z t i)
    have hc : ContinuousOn y (Set.Icc 0 1) :=
      continuousOn_pi.2 (fun i => w966948 hJ1 _ (w338755 i).1 (fun t ht => w588651 t ht i))
    have he : (fun t => MvPolynomial.aeval (y t) F) =
        fun t => MvPolynomial.eval (y t) (MvPolynomial.map (algebraMap (w725293 K0 w790841 J) ℂ) F) := by
      funext t
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    have hyc : ContinuousOn (fun t => MvPolynomial.aeval (y t) F) (Set.Icc 0 1) := by
      rw [he]
      exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
    have h0 := w134595 hyc continuousOn_const (fun t ht => w264725 ⟨t, ht⟩) 0 ⟨le_rfl, zero_le_one⟩
    have hxm : w790841 = y 0 := w333658.symm
    exact (congrArg (fun v : Fin n → ℂ => MvPolynomial.aeval v F) hxm).trans h0
  refine ⟨J, T1, I, x0, w513829, w173942, w271134, ?_, w683248, w070297, w214098, ?_, (w167635 s0 (hIoo s0)).1, w843149,
    hindep, fun i => (w968363 _ _).1 (halg i), hF⟩
  · intro i hi
    obtain ⟨k, hk, N, hN⟩ := w119454 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk, N, hN, hN s0 (hIoo s0)⟩
  · have w029736 : ((J \ w145145).image a) ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (w965514.2.2.2 j (Finset.mem_sdiff.1 hj).2).1
    have w327966 := Finset.card_le_card w029736
    have h1 := w359813.trans (add_le_add le_rfl w978447)
    norm_cast at h1
    omega

end

end w211692.Z.w190411
