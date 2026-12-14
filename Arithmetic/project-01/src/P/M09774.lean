import P.M32477
import P.M72272
import P.M26928
import P.M82185
import P.M50604
set_option autoImplicit false
noncomputable section
namespace w675311.D
open MvPolynomial IntermediateField Set Matrix w341306 w675311.B w675311.B.w811975 w785506
namespace v206540
variable {K Ω R : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra Ω R] {N n d : ℕ}
theorem v042171 (h : Algebra.trdeg Ω R = n) : ∃ w : Fin n → R, IsTranscendenceBasis Ω w := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis Ω R
  obtain ⟨e⟩ : Nonempty (Fin n ≃ s) := Cardinal.eq.1 ((Cardinal.mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 b⟩
theorem w749805 (w841755 : w582685) (w871141 : w326511) (lw : W.v602443) {T : Finset K} {I : Ideal (v288669 N K)} (w113447 : w967190.v407544 n d T I) {O : ValuationSubring K} (hT : ∀ t ∈ T, t ∈ O)
    {x : Fin N → R} (f : w199692 (I.map (MvPolynomial.map (algebraMap K Ω))) x)
    {α : R ≃+* R} (h : ∀ c, α (algebraMap Ω R (algebraMap K Ω c)) = algebraMap Ω R (algebraMap K Ω c)) (k : ∀ i j, α (x i / x j) = x i / x j) :
    ∃ (J : Ideal (v288669 N K)) (z : Fin N → R) (l : Fin N), w887255 n d 0 0 J ∧ w403748.w755449 n (J.comap (MvPolynomial.map O.subtype)) ∧
      (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), w199692 J x → GT.w909576 K R) ∧ z l = 1 ∧ (∀ i, α (z i) = z i) ∧ adjoin Ω (range z) = ⊤ ∧
        ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval z f = 0) := by
  obtain ⟨g, w942729⟩ := w113447.2.2.2 O hT
  have m := (w871141 N n 0 0 K I g).2 d ⟨w113447.2.1, w113447.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (w113447.1.smooth k φ x a b).imp fun w c => ⟨1, c.1, c.2, one_ne_zero, by simp⟩⟩
  rw [← (w841755 N K I g).1, ← mul_inv_cancel g, ← (w841755 N K I g).2.2.1, (w841755 N K _ g⁻¹).2.2.2.2.2.1] at f
  replace f := v481252 w841755 f
  replace k := v343061 (RingHom.eqLocusField (α : R →+* R) (RingHom.id R)) (M := (GeneralLinearGroup.map (algebraMap K Ω) g⁻¹).val.map (algebraMap Ω R)) (fun i j => h _) k
  generalize _ *ᵥ x = y at f k
  have l : Fin N := ⟨0, (Nat.succ_pos n).trans_le (((lw N n K I).2 w113447.1).2.2 inferInstance)⟩
  have w253539 : y l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := m.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X _ l)).2 ((aeval_X _ _).trans z))⟩) (isHomogeneous_X _ l))
  have e : ∀ i, ((y l)⁻¹ • y) i = y i / y l := fun i => (div_eq_inv_mul _ _).symm
  refine ⟨_, (y l)⁻¹ • y, l, m, w942729, fun R _ _ x f => w113447.2.2.1 R _ (v481252 w841755 f), inv_mul_cancel₀ w253539, fun i => e i ▸ k i l, top_unique (f.2.ge.trans (adjoin_le_iff.2 ?_)),
    fun p r hp => (f.1 p r hp).trans (by rw [w778720.w443571 hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero w253539))])⟩
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ w253539]
  exact div_mem (subset_adjoin Ω _ ⟨i, e i⟩) (subset_adjoin Ω _ ⟨j, e j⟩)
theorem w290733 {O : ValuationSubring Ω} {J : Ideal (v288669 N O)} {y : Fin N → R} {V : ValuationSubring R} (g : w673471 J y V) {l : Fin N} (one : y l = 1)
    {σ : Ω → Ω} (i : w827422 O σ) {α : R ≃+* R} (hy : ∀ i, α (y i) = y i) (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) :
    (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap Ω R c)) ∧ ∀ w ∈ V, V.valuation (α w - w) < 1 := by
  obtain ⟨e, a, b⟩ := g
  have m : ∀ c, algebraMap Ω R c ∈ V ↔ c ∈ O := fun c => by rw [← e]; rfl
  replace a := fun f r hf => a f r l hf
  simp only [one, one_pow, div_one] at a
  have u : ∀ (f : v288669 N O) r, f.IsHomogeneous r → f ∉ w156835 J → V.valuation (aeval y (MvPolynomial.map O.subtype f)) = 1 := fun f r p q =>
    ((V.valuation_le_one_iff _).2 (a f r p).1).eq_of_not_lt fun s => q ((a f r p).2.1 s)
  refine ⟨fun w => ?_, w967193 hy (fun c hc => ?_) a fun w hw => ?_⟩
  · obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
    exact ⟨c, by rw [map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one]⟩
  · have s := i c hc
    rw [h, ← map_sub]
    refine ((V.valuation_le_one_iff _).2 ((m _).2 ((O.valuation_le_one_iff _).1 s.le))).lt_of_ne fun z => s.ne ?_
    obtain ⟨z0, w617143, w020316⟩ := (v791575 V).1 z
    rw [← map_inv₀] at w020316
    exact (v791575 O).2 ⟨fun t => z0 (by rw [t, map_zero]), (m _).1 w617143, (m _).1 w020316⟩
  obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
  rw [← V.valuation_le_one_iff, map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one, V.valuation_le_one_iff, m] at hw
  refine ⟨C ⟨c, hw⟩ * f, g, r, p.C_mul _, q, q', ?_⟩
  rw [map_mul, map_mul, map_C, aeval_C, mul_div_assoc]
  rfl
end v206540
open v206540 in
theorem w402366 : w211197 → w341739 → w800723 → w582018 → w352137 → w147531 := by
  intro o ga w032096 w026888 tt N n d K Ω R _ _ _ _ _ _ _ _ T I I' x x' O σ α β w113447 w726247 f f' hT u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨J, z, l, m, w942729, w068183, one, fx, t, hz⟩ := w749805 o.move o.w298628 o.w727006 w113447 (O := O.comap (algebraMap K Ω)) hT f (α := α)
    (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', w710186, -, one', fx', t', hz'⟩ := w749805 o.move o.w298628 o.w727006 w726247 (O := O.comap (algebraMap K Ω)) hT f' (α := β)
    (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  obtain ⟨a1, a2, a3⟩ := v105279 (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.w727006 (fun _ => rfl) O m w942729 one t hz
  obtain ⟨w747348, w583709, w462446⟩ := v105279 (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.w727006 (fun _ => rfl) O m' w710186 one' t' hz'
  rw [show O.comap (algebraMap Ω Ω) = O from ValuationSubring.ext _ _ fun _ => Iff.rfl] at a2 w583709
  obtain ⟨w627172, w362351⟩ := w811975.v924429 o.gen o.field (w348774 o.tov119115 o.tow005902 o.w747954) (w494840 o.tov119115 o.tow005902) o.w689634 m w068183
    (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨w, hw⟩ := v042171 w627172
  obtain ⟨D, hD⟩ := (o.w676138 Ω R (w778720.v704198 a3.2) (Fin n) w hw).1.exists
  obtain ⟨V, g⟩ := ga N n d 0 0 Ω O _ a1 a2 R z a3
  obtain ⟨V', g'⟩ := ga N n d 0 0 Ω O _ w747348 w583709 R z' w462446
  obtain ⟨v, iA⟩ := w290733 g one i fx fun c => (h c).1
  obtain ⟨v', w571457⟩ := w290733 g' one' i fx' fun c => (h c).2
  obtain rfl : V = V' := w026888 n Ω R O (fun b => cond b V V') w D hD w362351 fun b => by
    cases b
    exacts [⟨g'.1, w032096 N n d 0 0 Ω O _ w747348 w583709 R z' V' w D w462446 g' hD, v'⟩, ⟨g.1, w032096 N n d 0 0 Ω O _ a1 a2 R z V w D a3 g hD, v⟩]
  obtain ⟨u0, -, w780697⟩ := (v791575 O).1 u
  have e := tt Ω R V (AlgEquiv.ofRingEquiv (f := β.trans α.symm) fun c => α.symm_apply_eq.2 ((h c).2.trans (h c).1.symm)) _ v (w972899 iA w571457) pow_card_eq_one' (by
    rw [← map_natCast (algebraMap Ω R)]
    refine (v791575 V).2 ⟨(map_ne_zero _).2 u0, by rw [map_natCast]; exact natCast_mem _ _, ?_⟩
    rw [← map_inv₀]
    exact g.1.ge w780697)
  exact RingEquiv.ext fun a => (α.symm_apply_eq.1 (AlgEquiv.congr_fun e a)).symm
end w675311.D
