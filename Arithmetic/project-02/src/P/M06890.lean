import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w728429

section

variable {F K L : Type} [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] [Field L]
  [Algebra F L] (ρ : (w687479 ≃ₐ[F] w687479) →* (K ≃+* K)) (j : L →+* K)

theorem v255836 (w600809 : ∀ γ c, ρ γ (algebraMap w687479 K c) = algebraMap w687479 K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap w687479 K (algebraMap F w687479 a))
    (w406717 : ∀ a : w687479, (∀ γ : w687479 ≃ₐ[F] w687479, γ a = a) → ∃ c : F, algebraMap F w687479 c = a)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → LinearIndepOn F id (s : Set L) →
      ∀ a : L → w687479, ∑ f ∈ s, algebraMap w687479 K (a f) * j f = 0 → ∀ f ∈ s, a f = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hli a ha w085608 w029106
  by_contra h0
  have w055743 : ∑ f ∈ s, algebraMap w687479 K (a f / a w085608) * j f = 0 := by
    have e1 : ∑ f ∈ s, algebraMap w687479 K (a f / a w085608) * j f
        = algebraMap w687479 K (a w085608)⁻¹ * ∑ f ∈ s, algebraMap w687479 K (a f) * j f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [div_eq_mul_inv, map_mul]; ring
    rw [e1, ha, mul_zero]
  have w717792 : ∀ γ : w687479 ≃ₐ[F] w687479, ∀ f ∈ s, γ (a f / a w085608) = a f / a w085608 := by
    intro γ
    have h1 : ∑ f ∈ s, algebraMap w687479 K (γ (a f / a w085608) - a f / a w085608) * j f = 0 := by
      have h2 : ρ γ (∑ f ∈ s, algebraMap w687479 K (a f / a w085608) * j f)
          = ∑ f ∈ s, algebraMap w687479 K (γ (a f / a w085608)) * j f := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_mul, w600809, hfix]
      rw [w055743, map_zero] at h2
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, w055743, sub_zero]
    have h3 : γ (a w085608 / a w085608) - a w085608 / a w085608 = 0 := by rw [div_self h0, map_one, sub_self]
    rw [← Finset.sum_erase_add _ _ w029106, h3, map_zero, zero_mul, add_zero] at h1
    have hcard : (s.erase w085608).card < n := by
      rw [Finset.card_erase_of_mem w029106, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨w085608, w029106⟩) one_pos
    have h4 := ih _ hcard (s.erase w085608) rfl
      (hli.mono (by rw [Finset.coe_erase]; exact Set.sdiff_subset)) _ h1
    intro f hf
    by_cases hff : f = w085608
    · subst hff; rw [div_self h0, map_one]
    · exact sub_eq_zero.1 (h4 f (Finset.mem_erase.2 ⟨hff, hf⟩))
  have hex : ∀ f ∈ s, ∃ c : F, algebraMap F w687479 c = a f / a w085608 :=
    fun f hf => w406717 _ fun γ => w717792 γ f hf
  choose! e he using hex
  have hsum : ∑ f ∈ s, e f • (id f : L) = 0 := by
    apply j.injective
    rw [map_sum, map_zero, ← w055743]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [id, Algebra.smul_def, map_mul, hj, he f hf]
  have h5 := linearIndepOn_finset_iff.1 hli e hsum w085608 w029106
  have w911673 := he w085608 w029106
  rw [h5, map_zero, div_self h0] at w911673
  exact zero_ne_one w911673

theorem v478784 (E : Type) [Field E] [Algebra E w687479] (R : Set K)
    (w600809 : ∀ γ c, ρ γ (algebraMap w687479 K c) = algebraMap w687479 K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap w687479 K (algebraMap F w687479 a))
    (w406717 : ∀ a : w687479, (∀ γ : w687479 ≃ₐ[F] w687479, γ a = a) → ∃ c : F, algebraMap F w687479 c = a)
    (w174982 : ∀ a : w687479, (∀ γ : w687479 ≃ₐ[F] w687479, (∀ x : E, γ (algebraMap E w687479 x) =
      algebraMap E w687479 x) → γ a = a) → ∃ c : E, algebraMap E w687479 c = a)
    (hR : ∀ (s : Finset L) (e : L → E),
      ∑ f ∈ s, algebraMap w687479 K (algebraMap E w687479 (e f)) * j f ∈ R)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → ∀ (a : L → w687479) (y : K),
      y = ∑ f ∈ s, algebraMap w687479 K (a f) * j f →
      (∀ γ : w687479 ≃ₐ[F] w687479, (∀ x : E, γ (algebraMap E w687479 x) = algebraMap E w687479 x) →
        ρ γ y = y) → y ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs a y hy hfy
  by_cases hli : LinearIndepOn F id (s : Set L)
  · have w741467 : ∀ f ∈ s, ∀ γ : w687479 ≃ₐ[F] w687479, (∀ x : E, γ (algebraMap E w687479 x) =
        algebraMap E w687479 x) → γ (a f) = a f := by
      intro f hf γ hγ
      have h1 : ∑ f ∈ s, algebraMap w687479 K (γ (a f) - a f) * j f = 0 := by
        have h2 : ρ γ y = ∑ f ∈ s, algebraMap w687479 K (γ (a f)) * j f := by
          rw [hy, map_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [map_mul, w600809, hfix]
        rw [hfy γ hγ] at h2
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, ← hy, sub_self]
      exact sub_eq_zero.1 (v255836 ρ j w600809 hfix hj w406717 _ s rfl hli _ h1 f hf)
    have hex : ∀ f ∈ s, ∃ c : E, algebraMap E w687479 c = a f :=
      fun f hf => w174982 _ (w741467 f hf)
    choose! e he using hex
    have h3 : y = ∑ f ∈ s, algebraMap w687479 K (algebraMap E w687479 (e f)) * j f := by
      rw [hy]; exact Finset.sum_congr rfl fun f hf => by rw [he f hf]
    rw [h3]; exact hR s e
  · obtain ⟨g, hg, w085608, w029106, hg0⟩ := not_linearIndepOn_finset_iff.1 hli
    have hg' : ∑ f ∈ s, algebraMap w687479 K (algebraMap F w687479 (g f)) * j f = 0 := by
      rw [← map_zero j, ← hg, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [id, Algebra.smul_def, map_mul, hj]
    have hu : algebraMap F w687479 (g w085608) ≠ 0 := (_root_.map_ne_zero _).2 hg0
    have hy' : y = ∑ f ∈ s.erase w085608, algebraMap w687479 K
        (a f - a w085608 / algebraMap F w687479 (g w085608) * algebraMap F w687479 (g f)) * j f := by
      have h1 : ∑ f ∈ s, algebraMap w687479 K
          (a f - a w085608 / algebraMap F w687479 (g w085608) * algebraMap F w687479 (g f)) * j f = y := by
        have h4 : ∑ f ∈ s, algebraMap w687479 K (a w085608 / algebraMap F w687479 (g w085608)) *
            algebraMap w687479 K (algebraMap F w687479 (g f)) * j f = 0 := by
          simp only [mul_assoc, ← Finset.mul_sum, hg', mul_zero]
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, ← hy, h4, sub_zero]
      have h2 : a w085608 - a w085608 / algebraMap F w687479 (g w085608) * algebraMap F w687479 (g w085608) = 0 := by
        rw [div_mul_cancel₀ _ hu, sub_self]
      rw [← h1, ← Finset.sum_erase_add _ _ w029106, h2, map_zero, zero_mul, add_zero]
    have hcard : (s.erase w085608).card < n := by
      rw [Finset.card_erase_of_mem w029106, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨w085608, w029106⟩) one_pos
    exact ih _ hcard (s.erase w085608) rfl _ y hy' hfy

theorem v814383 (hj : ∀ a : F, j (algebraMap F L a) = algebraMap w687479 K (algebraMap F w687479 a))
    (hint : ∀ c : w687479, IsIntegral F c)
    (hadj : IntermediateField.adjoin w687479 (Set.range j) = ⊤) (y : K) :
    ∃ (s : Finset L) (a : L → w687479), y = ∑ f ∈ s, algebraMap w687479 K (a f) * j f := by
  let : Algebra L K := j.toAlgebra
  have hintA : ∀ x ∈ Algebra.adjoin w687479 (Set.range j), IsIntegral L x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact isIntegral_algebraMap (R := L) (A := K) (x := f)
    | algebraMap c =>
      obtain ⟨q, hq, w190203⟩ := hint c
      refine ⟨q.map (algebraMap F L), hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap L K).comp (algebraMap F L)
          = (algebraMap w687479 K).comp (algebraMap F w687479) := RingHom.ext fun a => hj a
      rw [e1, ← Polynomial.hom_eval₂, w190203, map_zero]
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hinv : ∀ x ∈ Algebra.adjoin w687479 (Set.range j),
      x⁻¹ ∈ Algebra.adjoin w687479 (Set.range j) := by
    intro x hx
    let w245618 : Subalgebra L K :=
      { (Algebra.adjoin w687479 (Set.range j)).toSubsemiring with
        algebraMap_mem' := fun f => Algebra.subset_adjoin ⟨f, rfl⟩ }
    have e2 : Algebra.adjoin L {x} ≤ w245618 := Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
    exact e2 (hintA x hx).inv_mem_adjoin
  have w264725 : ∀ x, x ∈ Algebra.adjoin w687479 (Set.range j) := by
    intro x
    have h1 : IntermediateField.adjoin w687479 (Set.range j) ≤
        (Algebra.adjoin w687479 (Set.range j)).toIntermediateField hinv :=
      IntermediateField.adjoin_le_iff.2 fun z hz => Algebra.subset_adjoin hz
    have h2 : x ∈ IntermediateField.adjoin w687479 (Set.range j) := by
      rw [hadj]; exact IntermediateField.mem_top
    exact h1 h2
  have hy : y ∈ Submodule.span w687479 (Set.range j) := by
    have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin w687479 (Set.range j)) := w264725 y
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_mono ?_ h1
    intro z hz
    have h3 : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j :=
      Submonoid.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩)
    obtain ⟨f, hf⟩ := h3 hz
    exact ⟨f, hf⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  refine ⟨c.support, c, ?_⟩
  rw [← hc, Finsupp.sum]
  exact Finset.sum_congr rfl fun f _ => Algebra.smul_def _ _

end

end w728429

theorem w728429 : w338593 := by
  intro hS hPL F K _ _ _ _ _ _ C j hL n P hP E _ _ _ _ C' p hcomp hbc
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨i, hi1, w264240, -⟩ := hS.w038380 F E C C' p hbc
  let : Algebra C.field C'.field := i.toAlgebra
  let : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have w855606 := hS.w012388 F C.field E C'.field (hS.w395860 F C).1 inferInstance w264240
  have := w855606.1
  let : Algebra F K := ((algebraMap w687479 K).comp (algebraMap F w687479)).toAlgebra
  let f : C.field →ₐ[F] K := { j with commutes' := fun a => hL.1 a }
  let g : E →ₐ[F] K :=
    { (algebraMap w687479 K).comp (algebraMap E w687479) with
      commutes' := fun a => congrArg (algebraMap w687479 K) (hcomp a) }
  let J := Algebra.pushoutDesc C'.field f g fun x y => mul_comm _ _
  have hJi : ∀ x, J (i x) = j x := fun x => Algebra.pushoutDesc_left C'.field f g _ x
  have w931672 : ∀ e, J (algebraMap E C'.field e) = algebraMap w687479 K (up e) :=
    fun e => Algebra.pushoutDesc_right C'.field f g _ e
  have w365351 : ∀ (γ : w687479 ≃ₐ[F] w687479) x, P.ρ γ (j x) = j x :=
    fun γ x => (hP (j x)).2 ⟨x, rfl⟩ γ fun a => γ.commutes a
  refine ⟨J.toRingHom, ⟨fun e => w931672 e, ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [eq_top_iff, ← hL.2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hJi x⟩
  · have : IsScalarTower F E w687479 := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
    have : IsScalarTower ℚ F w687479 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have w514886 : ∀ a : w687479, (∀ γ : w687479 ≃ₐ[F] w687479, γ a = a) → ∃ c : F, up c = a :=
      fun a h => (hPL.plain F).2.2.1 a h
    have w174982 : ∀ a : w687479, (∀ γ : w687479 ≃ₐ[F] w687479, (∀ x : E, γ (up x) = up x) → γ a = a) →
        ∃ c : E, up c = a :=
      fun a h => (hPL.plain E).2.2.1 a fun γ => h (γ.restrictScalars F) fun x => γ.commutes x
    have hint : ∀ c : w687479, IsIntegral F c :=
      fun c => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral.tower_top
    obtain ⟨s, a, hsa⟩ := w728429.v814383 j hL.1 hint hL.2 y
    refine w728429.v478784 P.ρ j E _ P.w144029 w365351 hL.1 w514886 w174982 ?_ _ s rfl a y hsa hy
    intro s e
    refine ⟨∑ x ∈ s, algebraMap E C'.field (e x) * i x, ?_⟩
    show J _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, w931672, hJi]
  · rintro ⟨c, rfl⟩
    let T : Subfield K :=
      { carrier := {y | P.v542217 E y}
        mul_mem' := fun {a b} ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
        one_mem' := fun γ _ => map_one _
        add_mem' := fun {a b} ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
        zero_mem' := fun γ _ => map_zero _
        neg_mem' := fun {a} ha γ hγ => by rw [map_neg, ha γ hγ]
        inv_mem' := fun a ha γ hγ => by rw [map_inv₀, ha γ hγ] }
    let T' : IntermediateField E C'.field :=
      (T.comap J.toRingHom).toIntermediateField fun e γ hγ => by
        show P.ρ γ (J (algebraMap E C'.field e)) = J (algebraMap E C'.field e)
        rw [w931672, P.w144029, hγ]
    have h1 : IntermediateField.adjoin E (Set.range i) ≤ T' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩ γ _
      show P.ρ γ (J (i x)) = J (i x)
      rw [hJi, w365351]
    rw [w264240] at h1
    exact h1 IntermediateField.mem_top

end w439130.w893729.w303889
