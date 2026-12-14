import P.M15027
import P.M39974

noncomputable section

namespace w439130.w893729.v240138

open Module w902588 w848704 Scheme IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false in
def v887503 : Prop := w945402 fun {_ _ _} _ _ _ _ _ _ _ _ d O Q ι => (∀ p : Ideal Q, p.IsPrime → p = ⊥ ∨ p = maximalIdeal Q) ∧
  ∀ B θ, w039318 O d B θ → ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) →
    ∀ π : O, Irreducible π → (∃ p : Ideal B, p.IsPrime ∧ p < RingHom.ker e ∧ algebraMap O B π ∈ p) ∧
      ∃ p : Ideal B, p.IsPrime ∧ p ≤ RingHom.ker e ∧ p ≠ ⊥ ∧ algebraMap O B π ∉ p

theorem v946474.v903378 {T K : Type} [CommRing T] [Field K] (f : T →+* K) (hf : Function.Injective f) (p : Ideal T)
    [p.IsPrime] : ∃ V : ValuationSubring K, ∀ t, f t ∈ V ∧ (f t ∈ V.nonunits ↔ t ∈ p) := by
  have u : ∀ s : p.primeCompl, IsUnit (f s) := fun s =>
    (((map_ne_zero_iff f hf).2 fun e : s.1 = 0 => s.2 (e ▸ p.zero_mem))).isUnit
  obtain ⟨V, h, l⟩ := exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime p) u)
  refine ⟨V, fun t => IsLocalization.lift_eq (S := Localization.AtPrime p) u t ▸ ⟨h _, ?_⟩⟩
  exact ((V.coe_mem_nonunits_iff (a := ⟨_, h _⟩)).trans (isUnit_map_iff (RingHom.codRestrict _ V.toSubring h) _).not).trans
    ((IsLocalization.AtPrime.isUnit_to_map_iff _ p t).not.trans not_not)

theorem v946474.both (hS : w123865) (hL : w325526) (hC : v887503) : w945402 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ,
    w039318 O d B θ → (∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) →
      ∃ (P : w877358 w687479 K) (π : B →+* Q), ∀ b : B, P.v494659 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧
        residue Q (π b) = e b) ∧ ∀ e : ring K (B : Set K₀) Q →+* ResidueField Q,
      (∀ (a : Q) ha, e ⟨algebraMap w687479 K a, ha⟩ = residue Q a) → ∀ x, e x ≠ 0 → ∃ W : ValuationSubring K,
        (∀ a, algebraMap w687479 K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧ x.1 ∉ W.nonunits ∧
          ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap w687479 K a ∉ W.nonunits := by
  intro F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι B θ S
  obtain ⟨rank, ch⟩ := hC F K₀ hK K X d hadj hx hd O Q ι hO hQ hι
  have := (w054894 F O hO).1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  replace ch := fun e k => ch B θ S e k ϖ hϖ
  let φ := algebraMap K₀ K
  let c := algebraMap w687479 K
  let _ : Algebra O Q := ι.toAlgebra
  let μ : B ⊗[O] Q →ₐ[O] K := Algebra.TensorProduct.productMap
    { φ.comp B.val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
  have w844720 : ∀ (b : B) (a : Q), μ (b ⊗ₜ a) = φ b * c a := fun _ _ => rfl
  have w110329 : Function.Injective μ := ((TensorProduct.comm O Q B).toEquiv.injective_comp μ).1 (w533583.inj
    (μ.toLinearMap ∘ₗ (TensorProduct.comm O Q B).toLinearMap).toAddMonoidHom _ (fun b : B => φ b)
    (fun a b => (w844720 b a).trans (mul_comm _ _)) (fun a h => Subtype.ext h) fun k e h =>
      (w711236 hS F K₀ hK K X d hadj hx hd).2.2 k (fun l => e l) ((LinearIndependent.iff_fractionRing O F).1
        (h.map' B.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))))
  have w800453 : Function.Injective ι := fun a b e => Subtype.ext ((algebraMap F w687479).injective (by rw [← hι, ← hι, e]))
  have : IsTorsionFree O Q := isTorsionFree_iff_algebraMap_injective.2 w800453
  have w731930 : ∀ a : O, φ (algebraMap O B a) = c (ι a) := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans
    ((IsScalarTower.algebraMap_apply F w687479 K a).trans (congrArg c (hι a).symm))
  have down : ∀ (ε : B ⊗[O] Q →+* ResidueField Q) (p : Ideal B), p.IsPrime → (∀ b ∈ p, ε (b ⊗ₜ 1) = 0) →
      ∃ (V : ValuationSubring K) (q : Ideal Q), q.IsPrime ∧ (∀ t, μ t ∈ V.nonunits → ε t = 0) ∧
        (∀ b : B, φ b ∈ V ∧ (φ b ∈ V.nonunits ↔ b ∈ p)) ∧ ∀ a : Q, c a ∈ V ∧ (c a ∈ V.nonunits ↔ a ∈ q) := by
    intro ε p _ h
    have := RingHom.ker_isPrime ε
    obtain ⟨q, w087246, _, w105579⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := (RingHom.ker ε).under B)
      (RingHom.ker ε) h
    obtain ⟨V, hV⟩ := v946474.v903378 μ.toRingHom w110329 q
    exact ⟨V, q.comap (Algebra.TensorProduct.includeRight (R := O)), inferInstance, fun t k => w087246 ((hV t).2.1 k),
      fun b => by simpa [w844720, Ideal.mem_of_liesOver q p] using hV (b ⊗ₜ 1), fun a => by simpa [w844720] using hV (1 ⊗ₜ a)⟩
  refine ⟨fun e he => ?_, fun e he x hx => ?_⟩
  · obtain ⟨-, p, p1, p2, w042049, w182631⟩ := ch e he
    let ε := Algebra.TensorProduct.productMap ({ e with commutes' := he } : B →ₐ[O] ResidueField Q)
      (IsScalarTower.toAlgHom O Q _)
    have w337130 : ∀ b a, ε (b ⊗ₜ a) = e b * residue Q a := fun _ _ => rfl
    obtain ⟨V, q, w087246, v1, v2, v3⟩ := down ε.toRingHom p p1 fun b k => (w337130 b 1).trans (mul_eq_zero_of_left (p2 k) _)
    obtain rfl := (rank q w087246).resolve_right fun k => w182631 ((v2 _).2.1 (w731930 ϖ ▸ (v3 _).2.2 (k.ge
      (Q.coe_mem_nonunits_iff.1 (hι ϖ ▸ (w096829 hQ).2 (O.coe_mem_nonunits_iff.2 hϖ.not_isUnit))))))
    let P : w877358 w687479 K := ⟨V, fun a => (Q.mem_or_inv_mem a).elim (fun k => (v3 ⟨a, k⟩).1) fun k => by_contra fun n =>
      n (inv_eq_zero.1 (congrArg Subtype.val (Ideal.mem_bot.1 ((v3 ⟨_, k⟩).2.1 ((map_inv₀ c a).symm ▸
        V.inv_mem_nonunits_iff.2 (.inr n) :)))) ▸ (v3 0).1), fun k => w042049 (eq_bot_iff.2 fun b l => Subtype.ext
          ((map_eq_zero φ).1 ((V.mem_nonunits_iff_or.1 ((v2 b).2.2 l)).resolve_right fun n => n (k.ge trivial))))⟩
    have g : ∀ b : B, P.v494659 0 (φ b) := fun b => (hL.w130204 ..).1 (v2 b).1
    have s := fun b => (w520859 hL ..).1 (P.w086193 hL.w701526 (g b))
    have m : ∀ b : B, P.val (φ b) ∈ Q := fun b => by_contra fun n => by
      have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
      have k := w047662 (P.w329091 (P.val (φ b))⁻¹) (s b)
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ fun e => n (by rw [e]; exact zero_mem Q), map_one, mul_comm] at k
      have : ε _ = 0 := v1 (b ⊗ₜ ⟨_, Q.nonunits_subset n'⟩ - 1) (by rwa [map_sub, map_one])
      simp [w337130, (residue_eq_zero_iff _).2 ((Q.coe_mem_nonunits_iff (a := ⟨_, Q.nonunits_subset n'⟩)).1 n')] at this
    have k := P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526
    refine ⟨P, ⟨⟨⟨fun b => ⟨_, m b⟩, Subtype.ext (by simpa using k 1)⟩, fun a b => Subtype.ext (by
      simpa using P.v939105 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (g a) (g b))⟩, Subtype.ext (by simpa using k 0),
      fun a b => Subtype.ext (by simpa using P.v854966 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (g a) (g b))⟩,
      fun b => ⟨g b, rfl, ?_⟩⟩
    have : ε _ = 0 := v1 (b ⊗ₜ 1 - 1 ⊗ₜ ⟨_, m b⟩) (by simpa [w844720] using s b)
    rw [map_sub, w337130, w337130, map_one, map_one, mul_one, one_mul, sub_eq_zero] at this
    exact this.symm
  have m : ∀ τ, μ τ ∈ ring K (B : Set K₀) Q := fun τ => by
    induction τ with
    | tmul b a => exact mul_mem (Subring.subset_closure (.inl ⟨_, b.2, rfl⟩)) (Subring.subset_closure (.inr ⟨_, a.2, rfl⟩))
    | add a b k l => exact map_add μ a b ▸ add_mem k l
  have m' : ring K (B : Set K₀) Q ≤ μ.toRingHom.range := Subring.closure_le.2 (Set.union_subset
    (fun _ ⟨b, k, e⟩ => ⟨⟨b, k⟩ ⊗ₜ 1, e ▸ by simpa using w844720 ⟨b, k⟩ 1⟩)
    fun _ ⟨a, k, e⟩ => ⟨1 ⊗ₜ ⟨a, k⟩, e ▸ by simpa using w844720 1 ⟨a, k⟩⟩)
  let ε := e.comp (μ.toRingHom.codRestrict _ m)
  have w354573 : ∀ a : Q, ε (1 ⊗ₜ a) = residue Q a := fun a => (congrArg e (Subtype.ext (by simpa using w844720 1 a))).trans
    (he a (Subring.subset_closure (.inr ⟨_, a.2, rfl⟩)))
  obtain ⟨⟨p, p1, p2, w042049⟩, -⟩ := ch (ε.comp Algebra.TensorProduct.includeLeftRingHom) fun a =>
    (congrArg ε (Algebra.TensorProduct.algebraMap_apply' a)).trans (w354573 _)
  obtain ⟨V, q, w087246, v1, v2, v3⟩ := down ε p p1 p2.le
  obtain rfl := (rank q w087246).resolve_left fun k => hϖ.ne_zero (w800453 ((Ideal.mem_bot.1 (k.le ((v3 _).2.1
    (w731930 ϖ ▸ (v2 _).2.2 w042049)))).trans ι.map_zero.symm))
  obtain ⟨b, w747348, w583709⟩ := SetLike.exists_of_lt p2
  obtain ⟨τ, hτ⟩ := m' x.2
  refine ⟨V, fun a => ⟨fun k => by_contra fun n => ?_, fun k => (v3 ⟨a, k⟩).1⟩, fun b k => (v2 ⟨b, k⟩).1,
    fun k => hx ((congrArg e (Subtype.ext hτ.symm)).trans (v1 τ (hτ.symm ▸ k :))), b, b.2, fun a k l => w583709 ((v2 b).2.1
      ((w783424 l).2 ((v3 ⟨a, k⟩).2.2 ((residue_eq_zero_iff _).1 ?_))))⟩
  · have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
    have := w047662 k ((v3 ⟨_, Q.nonunits_subset n'⟩).2.2 (Q.coe_mem_nonunits_iff.1 n'))
    rw [← map_mul, mul_inv_cancel₀ fun e : a = 0 => n (e ▸ zero_mem Q), map_one] at this
    exact w710301 this
  · have := v1 (b ⊗ₜ 1 - 1 ⊗ₜ ⟨a, k⟩) (by simpa [w844720] using l)
    rw [map_sub, w354573, sub_eq_zero] at this
    exact this.symm.trans w747348

theorem w700004 (hC : w123865 → v887503) : w970138 := by
  intro hS hL F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι B θ S
  exact (v946474.both hS hL (hC hS) F K₀ hK K X d hadj hx hd O Q ι hO hQ hι B θ S).1

theorem w096732 (hC : w123865 → v887503) : w245073 := by
  intro hS hL F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι B θ S
  refine (v540313 hS hL F K₀ hK K X d hadj hx hd O Q ι hO hQ hι B θ S).imp_left fun k a h b c => ?_
  obtain ⟨κ, l, e, e1, e2⟩ := k a h b c
  exact ⟨κ, l, ⟨e, e1, e2⟩, (v946474.both hS hL (hC hS) F K₀ hK K X d hadj hx hd O Q ι hO hQ hι B θ S).2 e e1 _ e2⟩

end w439130.w893729.v240138
