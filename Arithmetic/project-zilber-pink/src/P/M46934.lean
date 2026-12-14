import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section

namespace w810138.w231670

open MvPolynomial

private theorem w244751 {ι : Type} (G : ℂ → ι → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) (p : MvPolynomial ι ℂ) :
    DifferentiableOn ℂ (fun t => MvPolynomial.eval (G t) p) (Metric.ball 0 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hG i)

private theorem w454360 {h₁ h₂ : ℂ → ℂ}
    (d₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1)) (d₂ : DifferentiableOn ℂ h₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t * h₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, h₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₀, ht₀, w776291⟩, ⟨t₁, ht₁, w621076⟩⟩ := hc
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have w000881 : h₂ =ᶠ[nhds t₀] 0 := by
    have hcont : ContinuousAt h₁ t₀ := (d₁.differentiableAt (hopen.mem_nhds ht₀)).continuousAt
    filter_upwards [hcont.eventually_ne w776291, hopen.mem_nhds ht₀] with t ht hb
    exact (mul_eq_zero.1 (h t hb)).resolve_left ht
  exact w621076 ((d₂.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected ht₀ w000881 ht₁)

private theorem w497491 {κ κ' : Type} (r n : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ)
    (e : κ' ≃ Fin n) (hr : w890648 r s) : w890648 (r + n) fun t => Sum.elim (s t) (f t) := by
  classical
  intro j
  by_cases hj : Function.Injective j
  · have : Fintype κ' := Fintype.ofEquiv _ e.symm
    let S := Finset.univ.filter fun i => ∃ k, j i = Sum.inl k
    let T := Finset.univ.filter fun i => ¬ ∃ k, j i = Sum.inl k
    have hT : T.card ≤ n := by
      have hsub : T.image j ⊆ Finset.univ.map Function.Embedding.inr := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hi' := (Finset.mem_filter.1 hi).2
        rcases hji : j i with k | k
        · exact absurd ⟨k, hji⟩ hi'
        · simp
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hj, Finset.card_map, Finset.card_univ,
        Fintype.card_congr e, Fintype.card_fin] at this
    have hS : r + 1 ≤ S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin (r + n + 1) => ∃ k, j i = Sum.inl k)
      rw [Finset.card_univ, Fintype.card_fin] at h
      have hST : S.card + T.card = r + n + 1 := h
      omega
    obtain ⟨emb⟩ : Nonempty (Fin (r + 1) ↪ S) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hS)
    have hk : ∀ i, ∃ k, j (emb i) = Sum.inl k := fun i => (Finset.mem_filter.1 (emb i).2).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hinj : Function.Injective fun i => ((emb i : S) : Fin (r + n + 1)) :=
      Subtype.val_injective.comp emb.injective
    refine ⟨rename (fun i => ((emb i : S) : Fin (r + n + 1))) P,
      fun h => hP0 (rename_injective _ hinj (by rw [h, map_zero])), fun t ht => ?_⟩
    rw [eval_rename]
    convert hP t ht using 2
    congr 1
    funext i
    simp [hk]
  · simp only [Function.Injective, not_forall] at hj
    obtain ⟨a, b, hab, w713276⟩ := hj
    refine ⟨X a - X b, ?_, fun t _ => by simp [hab]⟩
    rw [sub_ne_zero]
    exact fun h => w713276 (X_injective h)


section w621465

variable {ι : Type} (G : ℂ → ι → ℂ)

private def w477334 (i : ι) : Metric.ball (0 : ℂ) 1 → ℂ := fun x => G x i

private abbrev w237356 : Subalgebra ℂ (Metric.ball (0 : ℂ) 1 → ℂ) :=
  (aeval (w477334 G)).range

private def w876012 (i : ι) : w237356 G := (aeval (w477334 G)).rangeRestrict (X i)

private def w492717 (y : Metric.ball (0 : ℂ) 1) : w237356 G →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (w237356 G).val

private theorem w488195 (y : Metric.ball (0 : ℂ) 1) (p : MvPolynomial ι ℂ) :
    w492717 G y ((aeval (w477334 G)).rangeRestrict p) = MvPolynomial.eval (G y) p := by
  show (Pi.evalAlgHom ℂ (fun _ => ℂ) y) (aeval (w477334 G) p) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem w099259 (y : Metric.ball (0 : ℂ) 1) (i : ι) :
    w492717 G y (w876012 G i) = G y i := by
  simp [w876012, w488195]

private theorem w375559 {σ : Type} (y : Metric.ball (0 : ℂ) 1) (e : σ → w237356 G)
    (P : MvPolynomial σ ℂ) :
    w492717 G y (aeval e P) = MvPolynomial.eval (fun i => w492717 G y (e i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem w418338 (a : w237356 G) : a = 0 ↔ ∀ y, w492717 G y a = 0 := by
  constructor
  · rintro rfl y
    exact map_zero _
  · intro h
    apply Subtype.ext
    funext y
    exact h y

private theorem w611585
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) :
    NoZeroDivisors (w237356 G) := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨p, rfl⟩ := (aeval (w477334 G)).rangeRestrict_surjective a
  obtain ⟨q, rfl⟩ := (aeval (w477334 G)).rangeRestrict_surjective b
  have hmul : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      MvPolynomial.eval (G t) p * MvPolynomial.eval (G t) q = 0 := by
    intro t ht
    have := congrArg (w492717 G ⟨t, ht⟩) hab
    rwa [map_mul, map_zero, w488195, w488195] at this
  rcases w454360 (w244751 G hG p)
    (w244751 G hG q) hmul with h | h
  · left
    rw [w418338]
    intro y
    rw [w488195]
    exact h y y.2
  · right
    rw [w418338]
    intro y
    rw [w488195]
    exact h y y.2

private theorem w424279 : Nontrivial (w237356 G) :=
  nontrivial_of_ne 1 0 fun h => by
    have := congrArg (w492717 G ⟨0, Metric.mem_ball_self one_pos⟩) h
    simp at this

private theorem w872234 {σ : Type} (m : σ → ι) :
    AlgebraicIndependent ℂ (fun i => w876012 G (m i)) ↔
      ∀ P : MvPolynomial σ ℂ, (∀ t ∈ Metric.ball (0 : ℂ) 1,
        MvPolynomial.eval (fun i => G t (m i)) P = 0) → P = 0 := by
  rw [algebraicIndependent_iff]
  refine forall_congr' fun P => imp_congr_left ?_
  rw [w418338]
  simp only [w375559, w099259]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h y => h y y.2⟩

end w621465

private theorem w508004 {κ κ' : Type} [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ)
    (f : ℂ → κ' → ℂ) (hs : w750543 s) (hf : w750543 f) (hr : w890648 r s)
    (halg : ∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (MvPolynomial.eval (s t)) ≠ 0) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (MvPolynomial.eval (s t))).eval (f t j) = 0) :
    w890648 r f := by
  classical
  set G : ℂ → κ ⊕ κ' → ℂ := fun t => Sum.elim (s t) (f t)
  have hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1) := by
    rintro (k | k)
    · exact hs k
    · exact hf k
  have := w611585 G hG
  have := w424279 G
  have : FaithfulSMul ℂ (w237356 G) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  let T : Set (w237356 G) := Set.range fun k => w876012 G (Sum.inl k)
  let B := Algebra.adjoin ℂ T
  have hleft : ∀ k, IsAlgebraic B (w876012 G (Sum.inl k)) := fun k =>
    isAlgebraic_algebraMap (⟨w876012 G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩ : B)
  have hright : ∀ j, IsAlgebraic B (w876012 G (Sum.inr j)) := by
    intro j
    obtain ⟨P, ⟨t₀, ht₀, w713276⟩, hP⟩ := halg j
    let θ : MvPolynomial κ ℂ →ₐ[ℂ] B :=
      aeval fun k => ⟨w876012 G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩
    have hθ : ∀ y c, w492717 G y (θ c : w237356 G) = MvPolynomial.eval (s y) c := by
      intro y c
      have : (θ c : w237356 G) = aeval (fun k => w876012 G (Sum.inl k)) c := by
        show B.val (θ c) = _
        rw [← AlgHom.comp_apply, comp_aeval]
        rfl
      rw [this, w375559]
      simp only [w099259]
      rfl
    refine ⟨P.map (θ : MvPolynomial κ ℂ →+* B), fun h0 => w713276 ?_, ?_⟩
    · ext n : 1
      have := congrArg (fun Q => w492717 G ⟨t₀, ht₀⟩ ((Q.coeff n : B) : w237356 G)) h0
      simpa [Polynomial.coeff_map, hθ] using this
    · rw [w418338]
      intro y
      rw [Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
        Polynomial.eval₂_map]
      have w633072 : ((w492717 G y : w237356 G →+* ℂ).comp
          (algebraMap B (w237356 G))).comp (θ : MvPolynomial κ ℂ →+* B) =
            MvPolynomial.eval (s y) := RingHom.ext fun c => hθ y c
      rw [w633072, AlgHom.coe_toRingHom, w099259, ← Polynomial.eval_map]
      exact hP y y.2
  have : Algebra.IsAlgebraic B (w237356 G) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨p, rfl⟩ := (aeval (w477334 G)).rangeRestrict_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : (aeval (w477334 G)).rangeRestrict (C c) =
          algebraMap B (w237356 G) (algebraMap ℂ B c) := by
        rw [← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [this]
      exact isAlgebraic_algebraMap _
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with k | k
      · exact hleft k
      · exact hright k
  obtain ⟨u, w070823, hu⟩ := exists_isTranscendenceBasis_subset (R := ℂ) T
  have hcard : Cardinal.mk u ≤ r := by
    have hfin : u.Finite := (Set.finite_range _).subset w070823
    have := hfin.fintype
    rw [Cardinal.mk_fintype, Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (r + 1)) (β := u)
      (by simpa using hlt)
    have hk : ∀ i, ∃ k, w876012 G (Sum.inl k) = ((emb i : u) : w237356 G) :=
      fun i => w070823 (emb i).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hind : AlgebraicIndependent ℂ (fun i => w876012 G (Sum.inl (k i))) := by
      have := hu.1.comp emb emb.injective
      convert this using 1
      funext i
      exact hk i
    exact hP0 ((w872234 G _).1 hind P hP)
  intro j
  by_contra hno
  push Not at hno
  have hind : AlgebraicIndependent ℂ (fun i => w876012 G (Sum.inr (j i))) := by
    rw [w872234]
    intro P hP
    by_contra hP0
    obtain ⟨t, ht, w713276⟩ := hno P hP0
    exact w713276 (hP t ht)
  have h1 := hind.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, ← hu.cardinalMk_eq_trdeg] at h1
  have h2 := h1.trans hcard
  norm_cast at h2
  omega

end w810138.w231670

theorem w810138.w231670.w516676 : w810138.w240694 := by
  intro κ κ' _ r s f hs hf hr
  exact ⟨fun n e => w810138.w231670.w497491 r n s f e hr, w810138.w231670.w508004 r s f hs hf hr⟩
