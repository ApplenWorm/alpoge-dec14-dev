import P.M37257
import P.M49752
import P.M30306

noncomputable section

namespace w439130.w893729.v240138

open Module NumberField w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing Scheme CategoryTheory w683706 w135607

theorem w471595 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} [IsDiscreteValuationRing O]
    {d : Derivation F K K} {B θ} (S : w039318 O d B θ) {m : ℕ} {φ : K} (h1 : w799124 d m φ)
    (h2 : ∀ W, Scheme.w652623 O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m) : φ / θ ^ m ∈ B := by
  obtain ⟨c, c0, hc⟩ := S.normal (φ / θ ^ m) fun W hW w739831 => by
    obtain ⟨z, hz, a, ha, rfl⟩ := h1 W hW
    rw [mul_div_assoc, ← div_pow]
    exact mul_mem ha (pow_mem (S.loc W hW w739831 z hz) m)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible c0 hπ
  have h3 : algebraMap O K π ^ n * (φ / θ ^ m) ∈ B := by
    rw [← map_pow, ← hw, ← Algebra.smul_def, mul_comm, mul_smul]
    exact B.smul_mem hc _
  clear hw
  have := S.fin
  have := S.w348245
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have w837908 : algebraMap O K π ≠ 0 := fun h => hπ.ne_zero (Subtype.ext ((_root_.map_eq_zero (algebraMap F K)).1 h))
  induction n with
  | zero => simpa using h3
  | succ n ih =>
  refine ih (by_contra fun h => ?_)
  obtain ⟨K', W, k, -, w247127, w187560, w850106, w392929⟩ := w181944.ring w786376 B.val.toRingHom Subtype.val_injective
    (ϖ := algebraMap O B π) (h := ⟨_, h3⟩) (fun h => w837908 (congrArg Subtype.val h))
    (by simpa [hπ.maximalIdeal_eq, Ideal.map_span] using w256676.v115335 O B S.red)
    (fun h4 => by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 h4
      refine h ((congrArg (· ∈ B) (mul_left_cancel₀ w837908 ?_)).mp b.2)
      rw [← mul_assoc, ← pow_succ']
      exact (congrArg Subtype.val hb).symm)
    (θ⁻¹ • d) (fun b => ⟨⟨_, S.w050415 _ b.2⟩, (div_eq_inv_mul _ _).symm⟩)
    (mul_eq_zero_of_right _ (d.map_algebraMap π))
  have top : ∀ z, z ∈ K' := fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact div_mem (k a) (k b)
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring K, ∀ z, z ∈ V ↔ ⟨z, top z⟩ ∈ W :=
    ⟨W.comap ((RingHom.id K).codRestrict K' top), fun _ => .rfl⟩
  have v1 : ∀ a : O, algebraMap O K a ∈ V := fun a => (hV _).2 (w247127 (algebraMap O B a))
  have v2 : algebraMap O K π ∈ V.nonunits := V.mem_nonunits_iff_or.2 (.inr fun h =>
    (W.mem_nonunits_iff_or.1 w187560).resolve_left (fun h => w837908 (congrArg Subtype.val h)) ((hV _).1 h))
  obtain ⟨c, c1, u, rfl⟩ := h2 V fun a => ⟨fun ha => by_contra fun h => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hπ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
      (a := ⟨a⁻¹, (O.mem_or_inv_mem a).resolve_left h⟩)).1 (O.inv_mem_nonunits_iff.2 (.inr h))))
    have := w047662 ha (w047662 (v1 b) v2)
    rw [← map_mul, hb] at this
    replace this : algebraMap F K a * algebraMap F K a⁻¹ ∈ V.nonunits := this
    rw [← map_mul, mul_inv_cancel₀ fun e : a = 0 => h (e ▸ O.zero_mem), map_one] at this
    exact w710301 this, fun ha => v1 ⟨a, ha⟩⟩
  obtain ⟨y, w223984, y2⟩ := w392929 u (top u)
  have h4 : c * (d u / u) ^ m / θ ^ m ∈ V := by
    rw [mul_div_assoc, ← div_pow, div_right_comm, div_eq_inv_mul _ θ]
    exact mul_mem c1 (pow_mem ((hV _).2 (Subtype.ext y2 (a1 := y) (a2 := ⟨_, top _⟩) ▸ w223984)) m)
  have h5 := w047662 (mul_mem (pow_mem (v1 π) n) h4) v2
  rw [mul_right_comm, ← pow_succ] at h5
  refine (V.mem_nonunits_iff_or.1 h5).elim (fun e => h ?_) fun e => e ((hV _).2 w850106)
  rw [(mul_eq_zero.1 e).resolve_left (pow_ne_zero _ w837908), mul_zero]
  exact zero_mem _

theorem w308406 (hK : w123865) : w042498 := by
  rintro F _ _ C v O ν 𝒳 _ t i hO w573381 ⟨w031074, w967377, w982678, -⟩
  have := (w054894 F O hO).1
  obtain ⟨e, he, hPa⟩ := w815011 hK w054894 (w795483 hK) (w632575 hK) w620443 (w441846 hK) F C O 𝒳 t i hO w967377 w982678
  refine ⟨e, he, fun U ω x hch hx => ?_⟩
  obtain ⟨d, d1, d2, d3, -, w485701⟩ := w367293 hK F C _ hx
  choose B θ hB w747348 w583709 w462446 using fun y => hPa d (fun h => by simp [h] at d1) (U y) _ (hch y).2
  obtain ⟨L, hL⟩ := w779044 e he d
  have w255389 : ∀ y, IsAffineOpen (U y) ∧ genericPoint 𝒳 ∈ U y := fun y => have ⟨_, _, g, h, _⟩ := (hch y).2; ⟨h, g⟩
  have sec : ∀ y f, e f ∈ B y ↔ f ∈ v124024 (U y) := fun y b => by
    rw [← SetLike.mem_coe, w747348, e.injective.mem_set_image]
  have hD : ∀ y, D (Base t) _ x = e.symm (θ y)⁻¹ • ω y := fun y => by
    have := (hB y).w348245
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, w277002, h⟩ := IsFractionRing.div_surjective (A := B y) (e x)
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    replace w277002 : e b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := C.field) w277002
    obtain rfl : a = x * b := e.injective (((div_eq_iff w277002).1 h).trans (map_mul e x b).symm)
    have h1 := w462446 y _ ((sec y _).1 ha)
    rw [Derivation.leibniz, w462446 y b ((sec y _).1 hb), ← eq_sub_iff_add_eq', smul_smul, ← sub_smul] at h1
    refine smul_right_injective _ ((_root_.map_ne_zero e).1 w277002) (h1.trans
      ((congrArg (· • ω y) (e.injective ?_)).trans (mul_smul _ _ _)))
    simp only [map_sub, map_mul, RingEquiv.apply_symm_apply, Derivation.leibniz, d1, smul_eq_mul]
    ring
  refine ⟨_, fun y => ⟨fun h => ?_, hD y⟩, fun m s => ?_⟩
  · simpa [hL, d1, h] using congrArg L (hD y)
  simp only [← sec, map_mul, map_pow, RingEquiv.apply_symm_apply, inv_pow, ← div_eq_mul_inv, d3]
  refine ⟨fun h y => w471595 (hB y) h.1 fun W hW => w485701 m _ v h.2 W fun a => (hW a).trans (w573381 a),
    fun h => ⟨fun W hW => ?_, fun W hW => ?_⟩⟩
  · obtain ⟨y, h1, h2⟩ := v903378 hK t e W fun a => he a ▸ hW a
    have h3 : (B y : Set C.field) ⊆ W := w747348 _ ▸ (h2 _ (w255389 y)).2 (hch y).1
    obtain ⟨b, hb, hu⟩ := w583709 y y (hch y).1 (w386264 w982678 y fun a => by
      rcases eq_or_ne (v996365 t a) 0 with h | h
      · simp [h]
      refine ((h1 _ ⟨_, w056183 t y a⟩).2.1 ?_).2.2
      rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, he, ← map_inv₀]
      exact ⟨h, hW _⟩)
    have h4 := (h1 _ hu.2.2).1
    rw [map_inv₀, RingEquiv.apply_symm_apply] at h4
    have h5 := div_ne_zero_iff.1 ((_root_.map_ne_zero _).1 hu.1)
    refine ⟨e b, h3 ((sec y b).2 hb), _, mul_mem (h3 (h y)) (pow_mem h4 m), ?_⟩
    rw [mul_assoc, ← mul_pow, inv_div, div_mul_cancel₀ _ h5.1, div_mul_cancel₀ _ (pow_ne_zero m h5.2)]
  · obtain ⟨y, -, h2⟩ := v903378 hK t e W fun a => he a ▸ (hW a).2 ((w573381 a).1 a.2)
    have h3 : (B y : Set C.field) ⊆ W := w747348 _ ▸ (h2 _ (w255389 y)).2 (hch y).1
    obtain ⟨c, hc, u, hu⟩ := (hB y).log W h3
    refine ⟨_, mul_mem (h3 (h y)) (pow_mem hc m), u, ?_⟩
    rw [d2 u, smul_smul, w367293.w193802, smul_smul, mul_assoc, ← mul_pow, ← div_eq_inv_mul, ← hu,
      div_mul_cancel₀ _ (pow_ne_zero m (hB y).ne)]

end w439130.w893729.v240138
