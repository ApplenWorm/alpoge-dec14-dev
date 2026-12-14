import P.M04252
import P.M64388
import P.M31692

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open MvPowerSeries w581521.w397618
open w581521.w397618.w534253 hiding X ext

theorem w360058 {σ Ω : Type} [CommRing Ω] {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y) (W : Subring Ω)
    {a : σ →₀ ℕ} (a0 : a ≠ 0) {x y : Ω} (hx : ∀ b < a, coeff b (Θ x) ∈ W) (hy : ∀ b < a, coeff b (Θ y) ∈ W) :
    coeff a (Θ (x * y)) - x * coeff a (Θ y) - y * coeff a (Θ x) ∈ W := by
  have := w040872 W.toAddSubgroup (Θ x) (Θ y) a0 fun b h c h' => W.mul_mem (hx b h) (hy c h')
  rwa [c0, c0, ← map_mul] at this

def v714144 {B Ω : Type} [CommRing B] [CommRing Ω] (f : B →+* Ω) (h : B) : Subring Ω where
  carrier := {y | ∃ (N : ℕ) (g : B), f (h ^ N) * y = f g}
  mul_mem' := fun ⟨N, g, a⟩ ⟨N', g', b⟩ => ⟨N + N', g * g', by rw [pow_add, map_mul, map_mul, ← a, ← b]; ring⟩
  add_mem' := fun ⟨N, g, a⟩ ⟨N', g', b⟩ => ⟨N + N', h ^ N' * g + h ^ N * g', by
    rw [pow_add, map_add, map_mul, map_mul, map_mul, ← a, ← b]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨N, g, a⟩ => ⟨N, -g, by rw [map_neg, ← a, mul_neg]⟩

theorem v840495 {σ B Ω : Type} [CommRing B] [CommRing Ω] {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y)
    (f : B →+* Ω) (h : B) (E : B → Prop) (hE : ∀ b, E b → Θ (f b) = C (f b) ∨ ∃ i, Θ (f b) = C (f b) + X i)
    (U : ∀ (M : Type) [AddCommGroup M] [Module B M] (δ : B →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) →
      (∀ b, E b → δ b = 0) → ∀ b, ∃ N : ℕ, h ^ N • δ b = 0) (a : σ →₀ ℕ) : ∀ b, coeff a (Θ (f b)) ∈ v714144 f h := by
  classical
  let := f.toAlgebra
  have m : ∀ b, f b ∈ v714144 f h := fun b => ⟨0, b, by simp⟩
  let W : Submodule B Ω := { (v714144 f h).toAddSubgroup with smul_mem' := fun b y a => (v714144 f h).mul_mem (m b) a }
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain rfl | a0 := eq_or_ne a 0
    · exact fun b => by rw [coeff_zero_eq_constantCoeff_apply, c0]; exact m b
    intro b
    obtain ⟨N, e⟩ := U (Ω ⧸ W) (.mk' (fun b => W.mkQ (coeff a (Θ (f b)))) fun x y => by simp only [map_add]) (fun x y => by
      change W.mkQ _ = x • W.mkQ _ + y • W.mkQ _
      rw [← map_smul W.mkQ, ← map_smul W.mkQ, ← map_add W.mkQ, ← sub_eq_zero, ← map_sub W.mkQ, ← sub_sub, map_mul f]
      exact (Submodule.Quotient.mk_eq_zero W).2 (w360058 c0 _ a0 (fun c l => ih c l x) fun c l => ih c l y)) (fun b e => by
        refine (Submodule.Quotient.mk_eq_zero W).2 ?_
        obtain e | ⟨i, e⟩ := hE b e
        · rw [e, coeff_C, if_neg a0]; exact zero_mem _
        · rw [e, map_add, coeff_C, if_neg a0, zero_add, coeff_X]
          exact ite_mem.2 ⟨fun _ => (v714144 f h).one_mem, fun _ => zero_mem _⟩) b
    obtain ⟨N', g, e⟩ := (Submodule.Quotient.mk_eq_zero W).1 ((map_smul W.mkQ _ _).trans e)
    exact ⟨N' + N, g, by rw [pow_add, map_mul, mul_assoc]; exact e⟩

theorem w444438 {P A Ω : Type} [CommRing P] [CommRing A] [IsDomain A] [CharZero A] [Field Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [Algebra.IsAlgebraic A Ω] [Algebra P A] [Algebra P Ω] [IsScalarTower P A Ω] {h : A} (h0 : h ≠ 0)
    (e : (algebraMap P (Localization.Away h)).Etale) : Algebra.FormallySmooth P Ω := by
  let L := Localization.Away h
  have := RingHom.etale_algebraMap.1 e
  have : IsDomain L := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have u : IsUnit (algebraMap A Ω h) := ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A Ω)).2 h0).isUnit
  let := (IsLocalization.Away.lift h u : L →+* Ω).toAlgebra
  have : IsScalarTower A L Ω := .of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq h u a).symm
  have : IsScalarTower P L Ω := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply P A L, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have i := IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have : FaithfulSMul L Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ((IsLocalization.lift_injective_iff _).2 fun x y =>
    i.eq_iff.trans (FaithfulSMul.algebraMap_injective A Ω).eq_iff.symm)
  have : Algebra.IsAlgebraic L Ω := .extendScalars i
  have : CharZero L := charZero_of_injective_algebraMap i
  let := FractionRing.liftAlgebra L Ω
  have := FractionRing.isScalarTower_liftAlgebra L Ω
  have : Algebra.IsAlgebraic (FractionRing L) Ω := .extendScalars (IsFractionRing.injective L _)
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing L) Ω
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing L) (nonZeroDivisors L)
  have := Algebra.FormallyEtale.comp L (FractionRing L) Ω
  have := Algebra.FormallyEtale.comp P L Ω
  infer_instance

variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : w529675 m}
theorem w579237 (G : w161820 m V p) (hc : c ∈ m.χ) (h0 : v674267 m c I ≠ 0) : ∃ Θ : T.Ω →+* v071449 T T.Ω, (∀ y, constantCoeff (Θ y) = y) ∧
    (∀ a, Θ (v990159 T a) = C (v990159 T a)) ∧ ∀ b, Θ (T.ι (m.z (I b))) = C (T.ι (m.z (I b))) + X b := by
  have hm := w705612 G c I
  obtain ⟨hp, K, π, s, -, g⟩ := G
  let f := MvPolynomial.eval₂Hom (Subring.inclusion (m.w133489 V (K := ⊤))) fun b => (⟨_, m.w643224 V (I b)⟩ : m.A V ⊤)
  let := f.toAlgebra
  let := ((algebraMap (m.A V ⊤) T.Ω).comp f).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (T.n + 1)) (T.w220534 V ⊤)) (m.A V ⊤) T.Ω := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (m.A V ⊤) T.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (w644635.comp Subtype.val_injective)
  have : Algebra.IsAlgebraic (m.A V ⊤) T.R := ⟨fun f => (g.den hp f).elim fun n a => .of_smul (y := (p ^ n : m.A V ⊤))
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero))) a.isAlgebraic⟩
  have := IsLocalization.isAlgebraic T.Ω (nonZeroDivisors T.R)
  have := Algebra.IsAlgebraic.trans (m.A V ⊤) T.R T.Ω
  have := w444438 (P := MvPolynomial (Fin (T.n + 1)) (T.w220534 V ⊤)) (A := m.A V ⊤) (Ω := T.Ω) (h := ⟨_, hm⟩) (fun e => h0 (congrArg Subtype.val e)) (by
    rw [IsScalarTower.algebraMap_eq _ (m.A V ⊤)]; exact g.w368920 ⊤ le_top c hc I _ _ _ rfl fun _ => rfl)
  obtain ⟨Θ, a, b⟩ := v974137.T.w026323 (MvPolynomial.eval₂Hom ((C (σ := Fin (T.n + 1))).comp MvPolynomial.C) fun b => C (.X b) + X b)
    (RingHom.congr_fun (f := constantCoeff.comp _) (g := .id (MvPolynomial (Fin (T.n + 1)) (T.w220534 V ⊤)))
      (MvPolynomial.ringHom_ext (by simp) (by simp))) T.Ω
  have fa : ∀ P, algebraMap _ T.Ω P = T.ι (f P).1 := fun _ => rfl
  have k : ∀ a : w340002, a.1 ∈ V → Θ (v990159 T a) = C (v990159 T a) := fun x h => by
    simpa [fa, f] using RingHom.congr_fun a (.C ⟨_, x, ⟨h, trivial⟩, rfl⟩)
  refine ⟨Θ, b, fun x => (V.mem_or_inv_mem x.1).elim (k x) fun h => ?_, fun i => by
    simpa [fa, f] using RingHom.congr_fun a (.X i)⟩
  obtain rfl | x0 := eq_or_ne x 0
  · simp only [v990159, map_zero]
  have e : v990159 T x⁻¹ * v990159 T x = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ x0, map_one, map_one]
  rw [← one_mul (Θ _), ← map_one C, ← e, map_mul, ← k _ h, mul_right_comm, ← map_mul, e, map_one, one_mul]

theorem w456816 : w015360 := by
  classical
  intro T m V p G c hc I h0
  obtain ⟨Θ, c0, cs, co⟩ := w579237 G hc h0
  have r1 := v840495 c0 T.ι (v674267 m c I) (fun f => f ∈ Set.range (algebraMap w340002 T.R) ∨ f ∈ Set.range (m.z ∘ I)) (by
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [.inl (cs a), .inr ⟨b, co b⟩]) fun M _ _ δ l z => (v514491 T m V p G c hc I M).1 δ l (fun a => z _ (.inl ⟨a, rfl⟩))
      fun b => z _ (.inr ⟨b, rfl⟩)
  have r2 := v840495 c0 (T.ι.comp (m.A V ⊤).subtype) ⟨_, w705612 G c I⟩ _ (by
    rintro ⟨_, _⟩ (⟨a, -, rfl⟩ | ⟨b, rfl⟩)
    exacts [.inl (cs a), .inr ⟨b, co b⟩]) fun M _ _ δ l z f => (v514491 T m V p G c hc I M).2 δ l z f _ rfl
  refine ⟨Θ, c0, cs, co, fun f a => ?_, fun x hx => ?_⟩
  · by_cases e : f ∈ m.A V ⊤
    · exact (r2 a ⟨f, e⟩).imp fun N ⟨g, b⟩ => ⟨g, b, fun _ => g.2⟩
    · exact (r1 a f).imp fun N ⟨g, b⟩ => ⟨g, b, fun b => absurd b e⟩
  choose N g hg using r1
  let t (f : T.R) : v071449 T ℂ := fun a => T.ev x (g a f) / T.ev x (v674267 m c I ^ N a f)
  have n0 : ∀ n, T.ev x (v674267 m c I ^ n) ≠ 0 := fun n => by rw [map_pow]; exact pow_ne_zero n hx
  have k : ∀ f a h' g', T.ι h' * coeff a (Θ (T.ι f)) = T.ι g' → T.ev x h' * coeff a (t f) = T.ev x g' := fun f a h' g' e => by
    change _ * (T.ev x (g a f) / T.ev x (v674267 m c I ^ N a f)) = _
    rw [← mul_div_assoc, div_eq_iff (n0 _), ← map_mul, ← map_mul]
    exact congrArg _ (w644635 (by rw [map_mul, map_mul, ← hg, ← e]; ring))
  let E : T.Ω → ℂ → Prop := fun y v => ∃ (n : ℕ) (g : T.R), T.ι (v674267 m c I ^ n) * y = T.ι g ∧ T.ev x (v674267 m c I ^ n) * v = T.ev x g
  have e1 : ∀ f a, E (coeff a (Θ (T.ι f))) (coeff a (t f)) := fun f a => ⟨_, _, hg a f, k _ _ _ _ (hg a f)⟩
  have e2 : ∀ f a v, E (coeff a (Θ (T.ι f))) v → coeff a (t f) = v := fun f a v ⟨n, g, b, b'⟩ =>
    mul_left_cancel₀ (n0 n) ((k _ _ _ _ b).trans b'.symm)
  have w694113 : ∀ {y v y' v'}, E y v → E y' v' → E (y + y') (v + v') ∧ E (y * y') (v * v') := fun ⟨n, g, a, b⟩ ⟨n', g', a', b'⟩ =>
    ⟨⟨n + n', v674267 m c I ^ n' * g + v674267 m c I ^ n * g', by
      simp only [pow_add, map_add, map_mul, ← a, ← a', ← b, ← b']; constructor <;> ring⟩,
      n + n', g * g', by simp only [pow_add, map_mul, ← a, ← a', ← b, ← b']; constructor <;> ring⟩
  have w033666 : ∀ (q : Prop) [Decidable q] f, E (if q then T.ι f else 0) (if q then T.ev x f else 0) := fun q _ f =>
    ⟨0, if q then f else 0, by split_ifs <;> simp⟩
  have w574061 : ∀ a, t (algebraMap w340002 T.R a) = algebraMap w340002 _ a := fun a => ext fun μ => e2 _ _ _ (by
    rw [cs, w033049, coeff_C, coeff_C, show a.1 = _ from ((T.ev x).commutes a).symm]; exact w033666 _ _)
  refine ⟨⟨⟨⟨⟨t, by simpa using w574061 1⟩, fun f f' => ext fun μ => e2 _ _ _ ?_⟩, by simpa using w574061 0, fun f f' => ext fun μ =>
    e2 _ _ _ ?_⟩, w574061⟩, ⟨fun f => e2 f 0 _ ⟨0, f, by simp [c0]⟩, fun b => ext fun μ => e2 _ _ _ ?_⟩, k⟩
  · rw [map_mul, map_mul, coeff_mul, coeff_mul]
    exact Finset.sum_hom_rel (r := E) ⟨0, 0, by simp⟩ fun a _ _ h => (w694113 (w694113 (e1 _ _) (e1 _ _)).2 h).1
  · rw [map_add, map_add, map_add, map_add]
    exact (w694113 (e1 _ _) (e1 _ _)).1
  · rw [co, map_add, map_add, coeff_C, coeff_C, coeff_X, coeff_X]
    exact (w694113 (w033666 _ _) (by simpa using w033666 _ 1)).1

end w581521.v169275.P
