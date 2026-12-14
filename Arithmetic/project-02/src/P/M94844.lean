module
public import P.M54019
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial

namespace w196361

section Linear
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ)
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)

def w594367 : Derivation E K K →ₗ[K] (Fin ω.g → K) where
  toFun D a := ω.v080867 a o ξ D
  map_add' D D' := by
    funext a
    simp [w473788.v080867, mul_add, Finset.sum_add_distrib]
  map_smul' f D := by
    funext a
    simp [w473788.v080867, Finset.mul_sum, mul_left_comm]

theorem w477108 (D : Derivation E K K) (a : Fin ω.g) : w594367 ω o ξ D a = ω.v080867 a o ξ D := rfl

variable {ω o ξ}

theorem w325784 (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.v080867 a o ξ ⇑(D - D') = ω.v080867 a o ξ D - ω.v080867 a o ξ D' :=
  congrFun (map_sub (w594367 (E := E) ω o ξ) D D') a

theorem w127389 (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.v080867 a o ξ ⇑(D + D') = ω.v080867 a o ξ D + ω.v080867 a o ξ D' :=
  congrFun (map_add (w594367 (E := E) ω o ξ) D D') a

theorem w029001 (hC : ω.v556251) (h : ω.w402805 o ξ) (t u : Derivation E K K) (a : Fin ω.g) :
    t (ω.v080867 a o ξ u) - u (ω.v080867 a o ξ t) = ω.v080867 a o ξ (⁅t, u⁆ : Derivation E K K) := by
  have hb : (⇑(⁅t.restrictScalars k, u.restrictScalars k⁆ : Derivation k K K)) = ⇑(⁅t, u⁆ : Derivation E K K) := by
    funext x
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have := hC K o ξ h a (t.restrictScalars k) (u.restrictScalars k)
  rw [hb] at this
  exact this

theorem w061542 (hC : ω.v556251) (h : ω.w402805 o ξ) {D u : Derivation E K K}
    (hs : ∃ s : Derivation E K K, (fun a => D (w594367 ω o ξ u a)) = w594367 ω o ξ s) :
    ∃ s : Derivation E K K, (fun a => u (w594367 ω o ξ D a)) = w594367 ω o ξ s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun a => ?_⟩
  have h1 := w029001 hC h D u a
  have h2 := congrFun hs a
  simp only [w477108] at h1 h2 ⊢
  rw [w325784, ← h1, ← h2]
  ring

theorem w101723 (hC : ω.v556251) (h : ω.w402805 o ξ) {D : Derivation E K K} :
    w243684 (w594367 (E := E) ω o ξ) D ↔ ∀ t : Derivation E K K, ∃ s : Derivation E K K, (fun a => t (w594367 ω o ξ D a)) = w594367 ω o ξ s :=
  ⟨fun hD t => w061542 hC h (hD t), fun hD u => w061542 hC h (hD u)⟩

theorem w777529 (hC : ω.v556251) (h : ω.w402805 o ξ) {D u s : Derivation E K K}
    (hD : w243684 (w594367 (E := E) ω o ξ) D) (hu : w243684 (w594367 (E := E) ω o ξ) u)
    (hs : (fun a => D (w594367 ω o ξ u a)) = w594367 ω o ξ s) : w243684 (w594367 (E := E) ω o ξ) s := by
  rw [w101723 hC h] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨w624511, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + w624511, funext fun a => ?_⟩
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have w694113 := congrFun h3 a
  have w410163 := congrFun hs a
  simp only [w477108] at e1 e2 w694113 w410163 ⊢
  rw [w127389, ← w410163, ← e2, ← e1, ← w694113, Derivation.commutator_apply]
  ring

def v836133 (hC : ω.v556251) (h : ω.w402805 o ξ) : Submodule K (Derivation E K K) where
  carrier := {D | w243684 (w594367 (E := E) ω o ξ) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun a => by simp [← congrFun hs a, ← congrFun hs' a]⟩
  zero_mem' u := ⟨0, funext fun a => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun a => by simp [← congrFun hs a]⟩

end Linear

section Echelon
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g m : ℕ} {V : Submodule K (Fin g → K)}
  {e : Fin m → Fin g → K} {σ : Fin m → Fin g}

theorem w061880 (he : ∀ s, e s ∈ V) (w477261 : ∀ v ∈ V, v = ∑ s, v (σ s) • e s)
    (D : Derivation E K K) (hD : ∀ s a, D (e s a) = 0) {x : Fin g → K} (hx : x ∈ V) :
    (fun a => D (x a)) ∈ V := by
  have : (fun a => D (x a)) = ∑ s, D (x (σ s)) • e s := by
    funext a
    conv_lhs => rw [w477261 x hx]
    simp [Finset.sum_apply, Derivation.leibniz, hD, mul_comm]
  rw [this]
  exact V.sum_mem fun s _ => V.smul_mem _ (he s)

theorem w090181 (he : ∀ s, e s ∈ V) (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (w477261 : ∀ v ∈ V, v = ∑ s, v (σ s) • e s) (D : Derivation E K K)
    (hD : ∀ x ∈ V, (fun a => D (x a)) ∈ V) (s : Fin m) (a : Fin g) : D (e s a) = 0 := by
  have h0 : (fun a => D (e s a)) = 0 := by
    rw [w477261 _ (hD _ (he s))]
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp only [hδ]
    split_ifs <;> simp
  exact congrFun h0 a

end Echelon

section Main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem w785329 [IsAlgClosed E] {C : Type} [Field C] [Algebra E C] {x : C}
    (hx : IsAlgebraic E x) : ∃ c : E, algebraMap E C c = x := by
  have hi := hx.isIntegral
  refine ⟨-(minpoly E x).coeff 0, ?_⟩
  have hx0 := minpoly.aeval E x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)),
    (minpoly.monic hi).leadingCoeff, Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X,
    Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx0
  rw [map_neg]
  exact hx0.symm

theorem w348672 [CharZero E] (hC : ω.v556251) (h : ω.w402805 o ξ) :
    ∃ C : IntermediateField E K, (∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0) ∧
      ∀ f, (∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D → D f = 0) → f ∈ C := by
  classical
  obtain ⟨m, e, σ, he, hδ, w477261⟩ := w671996.w131125 (LinearMap.range (w594367 (E := E) ω o ξ))
  obtain ⟨S, hS⟩ : ∃ S : Set K, S = Set.range fun p : Fin m × Fin ω.g => e p.1 p.2 := ⟨_, rfl⟩
  have hmem : ∀ s a, e s a ∈ IntermediateField.adjoin E S := fun s a =>
    IntermediateField.subset_adjoin E S (hS ▸ ⟨(s, a), rfl⟩)
  have hst : ∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D ↔ ∀ s a, D (e s a) = 0 := by
    intro D
    constructor
    · intro hD
      refine w090181 he hδ w477261 D ?_
      rintro x ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := hD u
      exact ⟨s, hs.symm⟩
    · intro hD u
      obtain ⟨s, hs⟩ := w061880 he w477261 D hD (LinearMap.mem_range_self _ u)
      exact ⟨s, hs.symm⟩
  haveI : CharZero (IntermediateField.adjoin E S) :=
    charZero_of_injective_algebraMap (algebraMap E (IntermediateField.adjoin E S)).injective
  refine ⟨(algebraicClosure (IntermediateField.adjoin E S) K).restrictScalars E, fun D => ?_, fun f hf => ?_⟩
  · rw [hst]
    constructor
    · intro hD f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
      refine w671996.w715105 D (S := S) ?_ hf
      rw [hS]
      rintro _ ⟨p, rfl⟩
      exact hD p.1 p.2
    · intro hD s a
      apply hD
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨e s a, hmem s a⟩ : IntermediateField.adjoin E S)
  · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine w671996.w832477 fun D => ?_
    exact hf (D.restrictScalars E) ((hst _).2 fun s a => D.map_algebraMap ⟨e s a, hmem s a⟩)

theorem w953322 (C : IntermediateField E K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    IntermediateField.adjoin (↥C) (Set.range ξ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin E (Set.range ξ) ≤
      (IntermediateField.adjoin (↥C) (Set.range ξ)).restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun y hy =>
      (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin _ _ hy)
  exact (IntermediateField.mem_restrictScalars _).1 (hle hx)

theorem w323766 [CharZero k] (w986768 : w126703) (hρ : v178736 ρ) (hC : ω.v556251) [IsAlgClosed E]
    (h : ω.w402805 o ξ) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (C : IntermediateField E K)
    (hN : ∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
    (w357194 : ∀ f, (∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D → D f = 0) → f ∈ C) :
    w405644 (w594367 (E := E) ω o ξ) (w243684 (w594367 (E := E) ω o ξ)) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin ω.g → K), W = (v836133 hC h).map (w594367 (E := E) ω o ξ) := ⟨_, rfl⟩
  have w413239 : ∀ x, x ∈ W ↔ ∃ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D ∧ w594367 ω o ξ D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D → ∀ x ∈ W, (fun a => D (x a)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (w413239 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (w413239 _).2 ⟨s, w777529 hC h hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, w477261⟩ := w671996.w131125 W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    w357194 _ fun D hD => w090181 he hδ w477261 D (hstab D hD) s a
  have w225853 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin ω.g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨w063846, w378312⟩ := w671996.w924966 (K := K) D'
    obtain ⟨w967907, w746533⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have w483123 : ∀ a, D' (w967907 a) = -μ a := by
      intro a
      rw [w746533, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have w629422 : ∀ x ∈ W, ∑ a, algebraMap C K (w967907 a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (w477261 x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [w746533, map_sub, map_sum, apply_ite (algebraMap C K), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : K, s0 = ∑ a, algebraMap C K (w967907 a) * ω.v080867 a o ξ w063846 := ⟨_, rfl⟩
    have key : ∀ v : Derivation C K K, v s0 = ∑ a, μ a • ω.v080867 a o ξ v := by
      intro v
      obtain ⟨w694725, w357609⟩ : ∃ w694725 : Derivation E K K, ⇑w694725 = ⇑v := ⟨v.restrictScalars E, rfl⟩
      have w402475 : ∀ f ∈ C, w694725 f = 0 := fun f hf => by
        rw [w357609]
        exact v.map_algebraMap ⟨f, hf⟩
      have w974297 : w243684 (w594367 (E := E) ω o ξ) w694725 := (hN w694725).2 w402475
      have w751357 : w243684 (w594367 (E := E) ω o ξ) ⁅w694725, w063846⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, w402475 f hf, map_zero, sub_zero]
        have : w063846 f = algebraMap C K (D' ⟨f, hf⟩) := w378312 ⟨f, hf⟩
        rw [this]
        exact w402475 _ (SetLike.coe_mem _)
      have hw1 := w629422 _ ((w413239 _).2 ⟨w694725, w974297, rfl⟩)
      have w503105 := w629422 _ ((w413239 _).2 ⟨_, w751357, rfl⟩)
      simp only [w477108] at hw1 w503105
      have w167635 : ∀ a, v (algebraMap C K (w967907 a) * ω.v080867 a o ξ w063846) =
          w063846 (algebraMap C K (w967907 a) * ω.v080867 a o ξ w694725) + μ a • ω.v080867 a o ξ w694725 +
            algebraMap C K (w967907 a) * ω.v080867 a o ξ ⇑(⁅w694725, w063846⁆ : Derivation E K K) := by
        intro a
        have hc := w029001 hC h w694725 w063846 a
        have hl : w063846 (algebraMap C K (w967907 a)) = -algebraMap C K (μ a) := by rw [w378312, w483123, map_neg]
        rw [w357609] at hc ⊢
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      have w107972 : ∀ a, ω.v080867 a o ξ w694725 = ω.v080867 a o ξ v := fun a => by rw [w357609]
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => w167635 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, w503105, map_zero, zero_add, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [w107972]
    haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h0 := w986768 k r ι ρ hρ ω C K o ξ h (w953322 C hξ) s0 μ key
    obtain ⟨D, hD, w739702⟩ := (w413239 _).1 (he t)
    obtain ⟨v, w573381⟩ := w671996.w141057 (C := C) D (fun f => (hN D).1 hD _ f.2)
    have hv' : ⇑v = ⇑D := funext w573381
    have h1 := h0 v
    rw [key, hv'] at h1
    have hsum : ∑ a, μ a • ω.v080867 a o ξ D = algebraMap C K (D' ⟨e t j, heC t j⟩) := by
      have w681963 : ∀ a, ω.v080867 a o ξ D = e t a := fun a => congrFun w739702 a
      simp only [w681963, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C K).injective (h1.trans (map_zero _).symm)
  choose e' w681963 using fun s a => w785329 (C := C)
    (w671996.w832477 (K := C) fun D' => w225853 D' s a)
  have hee : ∀ s, (fun a => algebraMap E K (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C K, w681963]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := w477261 _ ((w413239 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E K (e' s a)) ∈ (W : Set (Fin ω.g → K))
      rw [hee s]
      exact he s
    exact (w413239 t).1 (hle ht)

end Main

end w196361

theorem w621634 : w196361 := by
  intro w986768 k _ _ r ι ρ hρ ω _ hC E K _ _ _ _ _ _ _ o ξ h hξ
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨C, hN, w357194⟩ := w196361.w348672 (E := E) hC h
  exact ⟨w196361.w323766 w986768 hρ hC h hξ C hN w357194, C, hN, w357194⟩

end w387988.w430892
