import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial Set
open scoped Pointwise

namespace w675311.w046560

theorem hom {E σ : Type} [CommRing E] (Q : MvPolynomial σ E) : ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ (Ω B : Type) [CommRing Ω]
    [CommRing B] [Algebra Ω B] (φ : E →+* Ω) (U : Submodule Ω B) (y : σ → B) (a : B), a ∈ U → (∀ u, a * y u ∈ U) →
      a ^ e * eval₂ ((algebraMap Ω B).comp φ) y Q ∈ U ^ e := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun e _ Ω B _ _ _ φ U y a ha _ => ?_⟩
    rw [eval₂_C, mul_comm, RingHom.comp_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.pow_mem_pow U ha e)
  | add p q hp hq =>
    obtain ⟨e₁, h₁⟩ := hp
    obtain ⟨e₂, h₂⟩ := hq
    refine ⟨max e₁ e₂, fun e he Ω B _ _ _ φ U y a ha hy => ?_⟩
    rw [eval₂_add, mul_add]
    exact add_mem (h₁ e (le_of_max_le_left he) Ω B φ U y a ha hy) (h₂ e (le_of_max_le_right he) Ω B φ U y a ha hy)
  | mul_X p u hp =>
    obtain ⟨e₁, h₁⟩ := hp
    refine ⟨e₁ + 1, fun e he Ω B _ _ _ φ U y a ha hy => ?_⟩
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [eval₂_mul, eval₂_X, pow_succ, pow_succ, mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (h₁ e' (by omega) Ω B φ U y a ha hy) (hy u)

theorem v407508 {E R Ω B κ : Type} [Field E] [CommRing R] [Algebra E R] [Field Ω] [CommRing B] [Algebra Ω B] [Fintype κ]
    [DecidableEq κ] (φ : E →+* Ω) (Θ : R →+* B) (hΘ : ∀ c, Θ (algebraMap E R c) = algebraMap Ω B (φ c)) (b : κ → R)
    (π : κ → B →ₗ[Ω] Ω) (hd : (Matrix.of fun k l => π l (Θ (b k))).det ≠ 0) (S : Set R)
    (hS : S ⊆ Submodule.span E (range b)) (t : B) (ht : t ∈ Submodule.span Ω (Θ '' S)) (h0 : ∀ l, π l t = 0) :
    t = 0 := by
  have h1 : Submodule.span Ω (Θ '' S) ≤ Submodule.span Ω (range fun k => Θ (b k)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (hS hs)
    refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun k => φ (c k), ?_⟩
    simp only [map_sum, Algebra.smul_def, map_mul, hΘ]
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (h1 ht)
  have h2 : c = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hd (funext fun l => ?_)
    simpa [Matrix.vecMul, dotProduct, map_sum] using h0 l
  simp [h2]

theorem w348245 {E R σ : Type} [Field E] [Field R] [Algebra E R] (x : σ → R)
    (hx : IntermediateField.adjoin E (range x) = ⊤) : IsFractionRing (Algebra.adjoin E (range x)) R := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hz : z ∈ IntermediateField.adjoin E (range x) := hx ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, h⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  exact ⟨⟨r, hr⟩, ⟨s, hs⟩, h⟩

theorem v037707 {E Ω R R' σ : Type} [Field E] [Field Ω] [Field R] [Field R'] [Algebra E R] [Algebra E Ω] [Algebra Ω R']
    [Algebra E R'] [IsScalarTower E Ω R'] [Finite σ] (x : σ → R) (y : σ → R')
    (hy : IntermediateField.adjoin Ω (range y) = ⊤) (w592256 : Algebra.trdeg Ω R' = Algebra.trdeg E R)
    (hk : ∀ Q : MvPolynomial σ E, aeval x Q = 0 → aeval y Q = 0) (Q : MvPolynomial σ E) (hQ : aeval y Q = 0) :
    aeval x Q = 0 := by
  have := w348245 y hy
  have : Algebra.IsAlgebraic (Algebra.adjoin Ω (range y)) R' :=
    IsLocalization.isAlgebraic R' (nonZeroDivisors (Algebra.adjoin Ω (range y)))
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := Ω) (range y)
  have : Finite t := ((finite_range y).subset ht).to_subtype
  choose f hf using fun a : t => ht a.2
  have hyf : y ∘ f = ((↑) : t → R') := funext hf
  have hi : AlgebraicIndependent E (y ∘ f) := by
    rw [hyf]; exact hb.1.restrictScalars (algebraMap E Ω).injective
  have key : ∀ p : MvPolynomial t E, aeval y (rename f p) = 0 → p = 0 := fun p hp => by
    rw [aeval_rename] at hp
    exact algebraicIndependent_iff.1 hi p hp
  have hx : AlgebraicIndependent E (x ∘ f) :=
    algebraicIndependent_iff.2 fun p hp => key p (hk _ (by rwa [aeval_rename]))
  have hx' : IsTranscendenceBasis E (x ∘ f) :=
    hx.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← w592256, hb.cardinalMk_eq_trdeg])
  by_contra h
  obtain ⟨s, hs, r, hr, e⟩ := (hx'.isAlgebraic.isAlgebraic (aeval x Q)).exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero h)
  have h1 : ∀ r : Algebra.adjoin E (range (x ∘ f)), ∃ p : MvPolynomial t E, aeval x (rename f p) = (r : R) := by
    rintro ⟨r, hr⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨p, rfl⟩ := hr
    exact ⟨p, by rw [aeval_rename]; rfl⟩
  have h2 : ∃ T : MvPolynomial σ E, aeval x T = s := by
    refine Algebra.adjoin_induction (p := fun s _ => ∃ T : MvPolynomial σ E, aeval x T = s) ?_ ?_ ?_ ?_ hs
    · rintro _ rfl
      exact ⟨Q, rfl⟩
    · intro r
      obtain ⟨p, hp⟩ := h1 r
      exact ⟨_, hp⟩
    · rintro _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p + q, map_add ..⟩
    · rintro _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p * q, map_mul ..⟩
  obtain ⟨T, rfl⟩ := h2
  obtain ⟨p, hp⟩ := h1 r
  have h3 := hk (Q * T - rename f p) (by rw [map_sub, map_mul, e, hp]; exact sub_self _)
  rw [map_sub, map_mul, hQ, zero_mul, zero_sub, neg_eq_zero] at h3
  rw [key p h3, map_zero, map_zero] at hp
  exact hr (Subtype.ext hp.symm)

theorem v602423 {E R R' σ : Type} [Field E] [Field R] [Field R'] [Algebra E R] [Algebra E R'] (x : σ → R) (y : σ → R')
    (hx : IntermediateField.adjoin E (range x) = ⊤) (hk : ∀ Q : MvPolynomial σ E, aeval x Q = 0 ↔ aeval y Q = 0) :
    ∃ j : R →ₐ[E] R', ∀ u, j (x u) = y u := by
  let P : Ideal (MvPolynomial σ E) := RingHom.ker (aeval x : MvPolynomial σ E →ₐ[E] R)
  let α : (MvPolynomial σ E ⧸ P) →ₐ[E] R := Ideal.Quotient.liftₐ P (aeval x) fun _ h => h
  let β : (MvPolynomial σ E ⧸ P) →ₐ[E] R' := Ideal.Quotient.liftₐ P (aeval y) fun Q h => (hk Q).1 h
  have hα : Function.Injective α := (injective_iff_map_eq_zero α).2 fun a ha => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  have hβ : Function.Injective β := (injective_iff_map_eq_zero β).2 fun a ha => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hk Q).2 ha)
  let : Algebra (MvPolynomial σ E ⧸ P) R := α.toRingHom.toAlgebra
  have : IsScalarTower E (MvPolynomial σ E ⧸ P) R := .of_algebraMap_eq fun c => (α.commutes c).symm
  have : FaithfulSMul (MvPolynomial σ E ⧸ P) R := (faithfulSMul_iff_algebraMap_injective _ _).2 hα
  have : IsFractionRing (MvPolynomial σ E ⧸ P) R := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    have hz : z ∈ IntermediateField.adjoin E (range x) := hx ▸ IntermediateField.mem_top
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_range_iff E x z).1 hz
    exact ⟨Ideal.Quotient.mk P r, Ideal.Quotient.mk P s, h⟩
  refine ⟨IsFractionRing.liftAlgHom (K := R) hβ, fun u => ?_⟩
  have h1 : x u = algebraMap (MvPolynomial σ E ⧸ P) R (Ideal.Quotient.mk P (X u)) := (aeval_X (R := E) x u).symm
  rw [h1, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact aeval_X (R := E) y u

theorem w477742 {R : Type} [Monoid R] {S : Set R} (hS : S.Finite) : ∀ e : ℕ, (S ^ e).Finite
  | 0 => by rw [pow_zero]; exact finite_one
  | e + 1 => by rw [pow_succ]; exact (w477742 hS e).mul hS

theorem w783438 {E L κ : Type} [Field E] [Field L] [Algebra E L] [Fintype κ] [DecidableEq κ] (M : κ → κ → L)
    (h : LinearIndependent E fun J : κ → κ => ∏ i, M (J i) i) : (Matrix.of M).det ≠ 0 := by
  intro h0
  have li := h.comp (fun s : Equiv.Perm κ => (s : κ → κ)) DFunLike.coe_injective
  have := Fintype.linearIndependent_iff.1 li (fun s => ((Equiv.Perm.sign s : ℤ) : E)) (by
    rw [← h0, Matrix.det_apply']
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Algebra.smul_def]) 1
  simp at this

theorem top {E Ω R R' : Type} [Field E] [Field Ω] [Field R] [Field R'] [Algebra E R] [Algebra Ω R'] (φ : E →+* Ω)
    (i : R →+* R') (hi : ∀ c, i (algebraMap E R c) = algebraMap Ω R' (φ c)) (S : Set R)
    (hS : IntermediateField.adjoin E S = ⊤) (ht : IntermediateField.adjoin Ω (range i) = ⊤)
    (W : IntermediateField Ω R') (hW : ∀ s ∈ S, i s ∈ W) : W = ⊤ := by
  rw [eq_top_iff, ← ht, IntermediateField.adjoin_le_iff]
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ IntermediateField.adjoin E S := hS ▸ IntermediateField.mem_top
  refine IntermediateField.adjoin_induction E (p := fun a _ => i a ∈ W) hW (fun c => ?_) ?_ ?_ ?_ ha
  · rw [hi]; exact W.algebraMap_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro a _ ha; rw [map_inv₀]; exact inv_mem ha
  · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb

theorem v537254 {E R : Type} [Field E] [Field R] [Algebra E R] {r : ℕ} (ψ : Fin r → R) (o : Fin r) (h0 : ψ o ≠ 0)
    (hx : IntermediateField.adjoin E (range fun v => ψ v / ψ o) = ⊤) : ∃ b : Set R, b.Finite ∧
    LinearIndependent E ((↑) : b → R) ∧ ∀ (Ω R' : Type) [Field Ω] [Field R'] [Algebra Ω R'] [Fintype b] [DecidableEq b]
      (φ φ' : E →+* Ω) (θ θ' : b → R →+* Ω) (g : Matrix (Fin r) (Fin r) Ω) (i : R →+* R'),
      (∀ z c, θ z (algebraMap E R c) = φ c) → (∀ z c, θ' z (algebraMap E R c) = φ' c) → g.det ≠ 0 →
      (∀ z, ∃ c : Ω, (fun u => θ' z (ψ u)) = c • g.mulVec fun u => θ z (ψ u)) →
      (Matrix.of fun k l : b => θ l k).det ≠ 0 → (∀ c, i (algebraMap E R c) = algebraMap Ω R' (φ c)) →
      IntermediateField.adjoin Ω (range i) = ⊤ → Algebra.trdeg Ω R' = Algebra.trdeg E R →
      LinearIndependent Ω (i ∘ ψ) → ∃ j : R →+* R', (∀ c, j (algebraMap E R c) = algebraMap Ω R' (φ' c)) ∧
        IntermediateField.adjoin Ω (range j) = ⊤ := by
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian
    (RingHom.ker (aeval (fun v => ψ v / ψ o) : MvPolynomial (Fin r) E →ₐ[E] R))
  choose e₀ he₀ using fun Q : MvPolynomial (Fin r) E => hom Q
  obtain ⟨b, w418262, w217862, w521748⟩ := exists_linearIndependent E (range ψ ^ T.sup e₀)
  refine ⟨b, (w477742 (finite_range ψ) _).subset w418262, w521748, ?_⟩
  intro Ω R' _ _ _ _ _ φ φ' θ θ' g i hθ w425588 hg hz hd hi ht w592256 hli
  let Θ : R →+* (b → Ω) × R' := (RingHom.pi θ).prod i
  have hΘ : ∀ c, Θ (algebraMap E R c) = algebraMap Ω _ (φ c) := fun c => Prod.ext (funext fun z => hθ z c) (hi c)
  let w : Fin r → R' := fun v => ∑ v', g v v' • i (ψ v')
  have hw : w o ≠ 0 := fun h => hg (Matrix.det_eq_zero_of_row_eq_zero o (Fintype.linearIndependent_iff.1 hli _ h))
  let ζ : Fin r → (b → Ω) × R' := fun v => (fun z => g.mulVec (fun u => θ z (ψ u)) v, w v)
  have hζ : ∀ v, ζ v ∈ Submodule.span Ω (Θ '' range ψ) := fun v => by
    have : ζ v = ∑ v', g v v' • Θ (ψ v') := by
      refine Prod.ext (funext fun z => ?_) ?_
      · rw [Prod.fst_sum, Finset.sum_apply]
        rfl
      · simp [ζ, Θ, w, Prod.snd_sum]
    rw [this]
    exact Submodule.sum_mem _ fun v' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨v', rfl⟩, rfl⟩)
  let y : Fin r → (b → Ω) × R' := fun v => (fun z => θ' z (ψ v / ψ o), w v / w o)
  have hy : ∀ v, ζ o * y v = ζ v := fun v => by
    refine Prod.ext (funext fun z => ?_) (mul_div_cancel₀ _ hw)
    obtain ⟨c, hc⟩ := hz z
    have h1 : θ' z (ψ o) ≠ 0 := (map_ne_zero _).2 h0
    have h2 : ∀ u, θ' z (ψ u) = c * g.mulVec (fun u => θ z (ψ u)) u := fun u => congrFun hc u
    show g.mulVec (fun u => θ z (ψ u)) o * θ' z (ψ v / ψ o) = g.mulVec (fun u => θ z (ψ u)) v
    rw [map_div₀, mul_div_assoc', div_eq_iff h1, h2 v, h2 o]
    ring
  let _ : Algebra E Ω := φ'.toAlgebra
  let _ : Algebra E R' := ((algebraMap Ω R').comp φ').toAlgebra
  have _ : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  have hk : ∀ Q : MvPolynomial (Fin r) E, aeval (fun v => ψ v / ψ o) Q = 0 → aeval (fun v => w v / w o) Q = 0 := by
    have h1 : RingHom.ker (aeval (fun v => ψ v / ψ o) : MvPolynomial (Fin r) E →ₐ[E] R) ≤
        RingHom.ker (aeval (fun v => w v / w o) : MvPolynomial (Fin r) E →ₐ[E] R') := by
      rw [← hT]
      refine Submodule.span_le.2 fun Q hQ => ?_
      have w307765 : aeval (fun v => ψ v / ψ o) Q = 0 := by
        have : Q ∈ RingHom.ker (aeval (fun v => ψ v / ψ o) : MvPolynomial (Fin r) E →ₐ[E] R) :=
          hT ▸ Submodule.subset_span hQ
        exact this
      have h2 := he₀ Q _ (Finset.le_sup (f := e₀) hQ) Ω _ φ' _ y (ζ o) (hζ o) fun v => hy v ▸ hζ v
      rw [Submodule.span_pow, ← Set.image_pow] at h2
      have h3 := v407508 φ Θ hΘ ((↑) : b → R) (fun l => (LinearMap.proj l).comp (LinearMap.fst Ω _ _)) hd _
        (by rw [Subtype.range_coe, w217862]; exact Submodule.subset_span) _ h2 fun l => by
          show ((Pi.evalRingHom (fun _ : b => Ω) l).comp (RingHom.fst _ R')) _ = 0
          rw [map_mul, eval₂_comp_left]
          have h4 := congrArg (θ' l) w307765
          rw [map_zero, aeval_def, eval₂_comp_left] at h4
          refine mul_eq_zero_of_right _ ?_
          convert h4 using 2
          · ext c; exact (w425588 l c).symm
          · rfl
      have h5 := congrArg (RingHom.snd (b → Ω) R') h3
      rw [map_mul, map_pow, map_zero, eval₂_comp_left] at h5
      exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ hw)
    exact fun Q hQ => h1 hQ
  have hy' : IntermediateField.adjoin Ω (range fun v => w v / w o) = ⊤ := by
    refine top φ i hi _ hx ht _ ?_
    have h1 : ∀ v, i (ψ v) / w o ∈ IntermediateField.adjoin Ω (range fun v => w v / w o) := fun v => by
      have h2 : i (ψ v) = ∑ v', g⁻¹ v v' • w v' := by
        simp only [w, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul g (Ne.isUnit hg)]
        simp [Matrix.one_apply]
      rw [h2, Finset.sum_div]
      refine sum_mem fun v' _ => ?_
      rw [smul_div_assoc]
      exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin _ _ (mem_range_self (f := fun v => w v / w o) v'))
    rintro _ ⟨v, rfl⟩
    rw [map_div₀, ← div_div_div_cancel_right₀ hw]
    exact div_mem (h1 v) (h1 o)
  obtain ⟨j, hj⟩ := v602423 _ _ hx fun Q => ⟨hk Q, v037707 _ _ hy' w592256 hk Q⟩
  refine ⟨(j : R →+* R'), j.commutes, ?_⟩
  rw [eq_top_iff, ← hy']
  refine IntermediateField.adjoin.mono _ _ _ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨_, hj v⟩

end w675311.w046560
