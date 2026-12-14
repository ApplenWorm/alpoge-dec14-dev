import P.M78628

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w864864
open Matrix MvPolynomial NumberField w581521.w933418 w128585
open Subring (inclusion closure)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y y' : w295602 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : w427199 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : v921748 p} {H : w692049.w555103 s.N l}
open IsLocalRing
theorem v207062 (V : ValuationSubring ℂ) : IsAlgClosed (ResidueField V) := IsAlgClosed.of_exists_root _ fun P m ir => by
  obtain ⟨Q, e, d, w246276⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts P).2
    (Polynomial.map_surjective (residue V) residue_surjective P)) m
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ (R := V) Subtype.val_injective Q
    (d ▸ (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, w246276, hz⟩ : IsIntegral V z)
  refine ⟨residue V z, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V ℂ), Polynomial.coe_aeval_eq_eval] at hz
  rw [← e, Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero]
theorem w786214 (v : v921748 p) : (p : v.V) ∈ maximalIdeal v.V := (v.V.valuation_lt_one_iff p).2 v.lt
theorem w954602 (v : v921748 p) : (p : ResidueField v.V) = 0 := (map_natCast (residue v.V) p).symm.trans ((residue_eq_zero_iff _).2 (w786214 v))
theorem w706949 {ε ε' : S →+* v.V} (h : W.w300491 y (w427383 v ε)) (h' : W.w300491 y (w427383 v ε')) : ε = ε' :=
  RingHom.ext fun a => Subtype.ext ((h a).v584265 (h' a))
section
variable {S₀ S₁ : Type} [CommRing S₀] [CommRing S₁] (𝔪 : Ideal S₀) [𝔪.IsMaximal]
theorem w281695 : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : S₀ →+* k), RingHom.ker x = 𝔪 := by
  let := Ideal.Quotient.field 𝔪
  exact ⟨_, _, inferInstance, (algebraMap (S₀ ⧸ 𝔪) (AlgebraicClosure (S₀ ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem v602423 [Algebra.FiniteType ℤ S₀] (hp : p.Prime) (m : (p : S₀) ∈ 𝔪) {k : Type} [Field k] [IsAlgClosed k] (e : (p : k) = 0) :
    ∃ x : S₀ →+* k, RingHom.ker x = 𝔪 := by
  have := Fact.mk hp
  let := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType ℤ (S₀ ⧸ 𝔪) := .of_surjective (Ideal.Quotient.mk 𝔪).toIntAlgHom Ideal.Quotient.mk_surjective
  have : CharP (S₀ ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (Ideal.Quotient.mk 𝔪) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 e
  let := ZMod.algebra (S₀ ⧸ 𝔪) p
  let := ZMod.algebra k p
  have : Algebra.FiniteType (ZMod p) (S₀ ⧸ 𝔪) := .of_restrictScalars_finiteType ℤ _ _
  have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (S₀ ⧸ 𝔪)
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := S₀ ⧸ 𝔪) (M := k)).toRingHom.comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem w204705 (w278648 : w877933) (cmp : w720146) (w453864 : w340091) (w841737 : w594407) (w511153 : w696546) {n : ℕ} {t : Fin n → S₀} (w337609 : w957932 t) {ψ : S₀ →+* S₁}
    (w368920 : ψ.Etale) (hp : p.Prime) (v : v921748 p) (w682678 : ∀ (R : Type) [CommRing R], (S₀ →+* R) → Prop)
    (mp : ∀ (R R' : Type) [CommRing R] [CommRing R'] φ (η : R →+* R'), w682678 R φ → w682678 R' (η.comp φ))
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S₀ →+* k), ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R) (y : R →+* k),
      φ.Etale ∧ w682678 R φ ∧ y.comp φ = x) : ∃ (ι : Type) (_ : Finite ι) (Q : ι → Type) (_ : ∀ a, CommRing (Q a)) (μ : ∀ a, S₁ →+* Q a),
      (∀ a, w265480 p ((μ a).comp ψ ∘ t) ∧ w682678 _ ((μ a).comp ψ)) ∧ ∀ ε : S₁ →+* v.V, ∃ (a : ι) (x : Q a →+* v.V), x.comp (μ a) = ε := by
  have : ∀ 𝔪 : MaximalSpectrum S₀, ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R), φ.Etale ∧ w682678 R φ ∧
      ∃ q : Ideal R, q.IsPrime ∧ q.comap φ = 𝔪.1 := fun 𝔪 => by
    have := 𝔪.2
    obtain ⟨k, _, _, x, e⟩ := w281695 𝔪.1
    obtain ⟨R, _, φ, y, a, b, rfl⟩ := h k x
    exact ⟨R, _, φ, a, b, _, RingHom.ker_isPrime y, e⟩
  choose R _ φ w607904 w594526 q using this
  obtain ⟨E, hE⟩ := (w511153 _ _ R φ w607904).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, q _⟩
  choose Q _ η η' e1 _ w694113 _ w574061 _ using fun b => w453864 S₀ (R b) S₁ (φ b) ψ
  choose F f1 f2 using fun b => cmp _ _ _ (((w278648 _ _ t w337609).2.2.2.1 _ _).1.2 (w993818 (w607904 b) (w694113 b w368920))) p (.inr hp)
  refine ⟨Σ b : E, F b, inferInstance, fun z => Localization.Away z.2.1, inferInstance, fun z => (algebraMap (Q z.1) _).comp (η' z.1),
    fun z => ?_, fun ε => ?_⟩
  · rw [RingHom.comp_assoc, ← e1]
    exact ⟨(f1 _ _ z.2.2).2, mp _ _ _ _ (mp _ _ _ _ (w594526 _))⟩
  have := v207062 v.V
  obtain ⟨b, hb, x₀, e⟩ := hE _ ((residue v.V).comp (ε.comp ψ)) fun a m => by rw [Ideal.mem_bot.1 m, map_zero]
  obtain ⟨x, x1, -⟩ := ((w841737 _ _ _ (w607904 b)).1 v.V _ x₀ e).exists
  obtain ⟨ζ, -, rfl⟩ := w574061 b _ x ε x1
  obtain ⟨w, hw, h1⟩ := f2 b _ ((residue v.V).comp ζ) ((map_natCast _ p).trans (w954602 v))
  have u : IsUnit (ζ w) := (residue_ne_zero_iff_isUnit _).1 (h1.trans_ne one_ne_zero)
  exact ⟨⟨⟨b, hb⟩, w, hw⟩, IsLocalization.Away.lift w u, by rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp]⟩
end
variable (A : W.w706838 H N)
include A
theorem v054334 (w278648 : w877933) {R : Type} [CommRing R] (δ : W.w704127 v M R) (e : j = δ.j) : ∃ φ : W.S j →+* R, φ.Etale ∧
    (∀ b, φ b = δ.φ ⟨b.1, e ▸ b.2⟩) ∧ ∀ x y, δ.w588642 x y → W.w300491 y (w427383 v (RingHom.comp x φ)) := by
  subst e
  exact ⟨δ.φ, (w222108 A w278648 _).1 δ.w779923.1, fun _ => rfl, fun _ _ h => h.v163401 δ.w797567.le⟩
variable (P : W.w022746 N v)
include P
theorem w117812 (h : w605271 v C y) : ∃ j, ∃ ε : W.S j →+* v.V, W.w300491 y (w427383 v ε) := by
  obtain ⟨i, m, n, w573381, T, hT, hu⟩ := h
  obtain ⟨ε, t⟩ := w051149 (S := W.w503246 y v.V.toSubring) v fun s => (w529505 m).1
  have k := fun a => (w529505 (O := v.V.toSubring) m).2 ⟨_, (w806917 A v.V a).2, A.w289787 m a⟩
  have f := fun l => (w529505 (O := v.V.toSubring) m).2 ⟨_, w573381 l, A.w674406 m n l⟩
  have w136914 : ∀ a, IsUnit (ε a) → a.1⁻¹ ∈ W.w503246 y v.V.toSubring := fun a u => (w529505 m).2 ⟨_, by
    obtain ⟨b, e⟩ := u.exists_right_inv
    exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) ▸ b.2 : (ε a).1⁻¹ ∈ v.V), A.v308409 (t a) (u.map v.V.subtype).ne_zero⟩
  have z := ((A.reg y m i).1 n).1
  have w820613 : IsUnit (ε N) := (map_natCast ε N).symm ▸ (v.V.valuation_eq_one_iff N).2 (w541989 P)
  obtain ⟨a, r, b, e⟩ := A.w511153 T hT i z
  let F : _ → W.w503246 y v.V.toSubring := fun l => ⟨_, f l⟩
  let G : _ → W.w503246 y v.V.toSubring := fun Q => ⟨_, v132512 k f Q⟩
  have e' : (N : W.w503246 y v.V.toSubring) ^ a * (∏ l ∈ T, F l) ^ r = ∑ j, G (b j) * G (W.U j) := (Subring.subtype_injective _) (by
    simp only [map_mul, map_pow, map_natCast, map_prod, map_sum]
    simp only [eval₂_mul] at e
    exact e)
  have u := (w820613.pow a).mul (((IsUnit.prod_iff (s := T) (f := fun l => ε (F l))).2 fun l c => (v.V.valuation_eq_one_iff _).2
    ((congrArg _ ((t (F l)).v584265 (A.w674406 m n l))).trans (hu l c))).pow r)
  rw [← map_prod, ← map_pow, ← map_pow, ← map_mul, e', map_sum] at u
  obtain ⟨j, -, u⟩ := exists_of_isUnit_sum u
  rw [map_mul] at u
  have le := A.w675509.ge.trans (A.w262106 (j' := j) w150567 z k (w136914 _ w820613) f (w136914 _ (isUnit_of_mul_isUnit_right u)))
  exact ⟨j, ε.comp (inclusion le), t.v163401 le⟩
theorem v040221 (w278648 : w877933) (w841737 : w594407) (pt : v441779) (𝔪 : Ideal (W.S j)) [𝔪.IsMaximal] (h : ∀ a, w806917 A v.V a ∈ maximalIdeal v.V → w818866 A j a ∈ 𝔪) :
    ∃ (ε : W.S j →+* v.V) (y : _), W.w300491 y (w427383 v ε) ∧ RingHom.ker ((residue v.V).comp ε) = 𝔪 := by
  have := v207062 v.V
  have := (w278648 _ _ _ (A.w368920 j).1).2.1
  obtain ⟨x, rfl⟩ := v602423 𝔪 P.pr.1 (map_natCast (w818866 A j) p ▸ h p ((map_natCast (w806917 A v.V) p).symm ▸ w786214 v)) (w954602 v)
  choose τ hτ using fun b => residue_surjective (x ((W.P j).t b))
  have k : ∀ a, x (w818866 A j a) = residue v.V (w806917 A v.V a) := fun a => by
    obtain ⟨z, m⟩ := P.pr.2.2.2 _ (a : K).2 (w806917 A v.V a).2
    have q : w806917 A v.V (a - z) ∈ maximalIdeal v.V := by
      rw [show w806917 A v.V (a - z) = p * ⟨_, m⟩ from Subtype.ext (by
        rw [map_sub, map_intCast]; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)]
      exact Ideal.mul_mem_right _ _ (w786214 v)
    have w087246 := RingHom.mem_ker.1 (h _ q)
    have w105579 := (residue_eq_zero_iff _).2 q
    rw [map_sub, map_sub, map_intCast, map_intCast, sub_eq_zero] at w087246 w105579
    exact w087246.trans w105579.symm
  obtain ⟨ε, e1, e2⟩ := ((w841737 _ _ _ ((A.w368920 j).2.2.2.2 (w818866 A j) fun _ => rfl)).1 v.V (eval₂Hom (w806917 A v.V) τ) x (ringHom_ext
    (fun a => by simp only [RingHom.comp_apply, eval₂Hom_C, k]) fun b => by simp only [RingHom.comp_apply, eval₂Hom_X', hτ])).exists
  obtain ⟨y, t⟩ := ((pt D C s K W l H N A j).2.1 (w427383 v ε)).1.2 fun b a e => by
    have := DFunLike.congr_fun e1 (.C a)
    rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, ← show b = w818866 A j a from Subtype.ext e] at this
    exact congrArg Subtype.val this
  exact ⟨ε, y, t, by rw [e2]⟩
end w581521.w167885.w864864
