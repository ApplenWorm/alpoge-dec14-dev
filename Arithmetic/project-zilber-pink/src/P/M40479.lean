import P.M25774
import P.M92253
import P.M84421
import P.M12687

set_option autoImplicit false
noncomputable section
namespace w581521.v977017
open NumberField Polynomial Matrix w581521.L IsLocalRing
open scoped Classical

theorem w213143 (V : ValuationSubring ℂ) {x : ℂ} (h : IsIntegral ℤ x) : x ∈ V :=
  V.mem_of_valuation_le_one x ((Valuation.integer.integers V.valuation).mem_of_integral h.tower_top)
theorem w667899 {f : ℤ[X]} (m : f.Monic) {p : ℕ} (q : p.Prime) (v : w933418.v921748 p) (h : ∀ ρ ∈ v.V, aeval ρ f = 0 → v.V.valuation (ρ ^ p - ρ) < 1) :
    (f.map (Int.castRingHom (ZMod p))).Splits := by
  have := Fact.mk q
  have z : ∀ a : v.V, v.V.valuation a.1 < 1 → residue v.V a = 0 := fun a e => (residue_eq_zero_iff a).2 ((v.V.valuation_lt_one_iff a).2 e)
  have := (CharP.charP_iff_prime_eq_zero q).2 ((map_natCast (residue v.V) p).symm.trans (z p v.lt))
  let ι := ZMod.castHom dvd_rfl (ResidueField v.V) (n := p)
  have e0 : (f.map (Int.castRingHom v.V)).map v.V.subtype = f.map (algebraMap ℤ ℂ) := by
    rw [Polynomial.map_map, RingHom.ext_int (v.V.subtype.comp _) (algebraMap ℤ ℂ)]
  have s : (f.map (Int.castRingHom v.V)).Splits := .of_splits_map_of_injective v.V.subtype_injective (IsAlgClosed.splits _)
    fun a r => ⟨⟨a, w213143 _ ⟨f, m, (eval_map _ _).symm.trans (e0 ▸ (mem_roots'.1 r).2)⟩⟩, rfl⟩
  have e : (f.map (Int.castRingHom (ZMod p))).map ι = (f.map (Int.castRingHom v.V)).map (residue v.V) := by
    rw [Polynomial.map_map, Polynomial.map_map, RingHom.ext_int (ι.comp _) ((residue v.V).comp _)]
  refine .of_splits_map ι (e ▸ s.map _) fun a r => ?_
  rw [e, s.roots_map_of_ne_zero ((m.map _).map _).ne_zero, Multiset.mem_map] at r
  obtain ⟨ρ, r, rfl⟩ := r
  refine bot_le (a := ι.fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p).2 ?_)
  rw [← map_pow, ← sub_eq_zero, ← map_sub]
  refine z _ (h ρ ρ.2 ?_)
  rw [← eval_map_algebraMap, ← e0]
  exact (eval_map_apply v.V.subtype ρ).trans ((congrArg _ (mem_roots'.1 r).2).trans (map_zero _))
theorem w515772 {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] (j : K →+* ℂ) {m : ℕ} (z : 0 < m) :
    w243304.v783488 fun p v => ∃ π c t : 𝓞 K, p = π * c ∧ π - 1 = m * t ∧ v.V.valuation (j π) = v.V.valuation p ∧
      ∀ g : Gal(K/ℚ), g ≠ 1 → v.V.valuation (j (g π)) = 1 := by
  obtain ⟨N, f, n0, f1, k⟩ := w717100 K z
  obtain ⟨f', f2, k'⟩ := v957260 K
  let G := fun g : Gal(K/ℚ) => RingOfIntegers.mapRingHom (g : K →+* K)
  choose n n1 w570428 using fun g : Gal(K/ℚ) => show ∃ n : ℕ, 0 < n ∧ (g ≠ 1 → ∃ a, G g a - a ∣ n) from (em (g = 1)).elim
    (fun e => ⟨1, one_pos, absurd e⟩) fun e => by
      obtain ⟨a, q⟩ : ∃ a, G g a - a ≠ 0 := not_forall.1 fun q => e (AlgEquiv.ext fun x => by
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
        exact (map_div₀ g _ _).trans (congrArg₂ (· / ·) (congrArg w271445 (sub_eq_zero.1 (q a))) (congrArg w271445 (sub_eq_zero.1 (q b)))))
      exact ⟨_, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (mt Ideal.span_singleton_eq_bot.1 q)),
        fun _ => ⟨a, Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩⟩
  refine ⟨.adjoin ℚ ((f * f').rootSet ℂ), IntermediateField.finiteDimensional_adjoin fun x r =>
    IsIntegral.tower_top (R := ℤ) ⟨_, f1.mul f2, aeval_eq_zero_of_mem_rootSet r⟩, N * ∏ g, n g,
    mul_pos n0 (Finset.prod_pos fun g _ => n1 g), fun p q d V _ h s => ?_⟩
  have := Fact.mk q
  have s := w667899 (f1.mul f2) q ⟨V, h⟩ fun ρ a e => s ρ (IntermediateField.subset_adjoin _ _ ((f1.mul f2).mem_rootSet.2 e)) a
  rw [Polynomial.map_mul, splits_mul (f1.map _).ne_zero (f2.map _).ne_zero] at s
  have i : ∀ a : 𝓞 K, j a ∈ V := fun a => w213143 V (map_isIntegral_int j a.isIntegral_coe)
  obtain ⟨w, hw⟩ : ∃ w : v921748 K, ∀ a, a ∈ w.asIdeal ↔ V.valuation (j a) < 1 := by
    have e : ∀ a, a ∈ (maximalIdeal V).comap ((j.comp w271445).codRestrict V i) ↔ V.valuation (j a) < 1 := fun a => V.valuation_lt_one_iff _
    exact ⟨⟨_, Ideal.comap_isPrime _ _, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le ((e p).2 (by simpa using h)))))⟩, e⟩
  have w857491 := (hw p).2 (by simpa using h)
  obtain ⟨π, r, t, e⟩ := k p q (mt (·.mul_right _) d) s.1 w w857491
  obtain ⟨c, o⟩ := Ideal.mem_span_singleton.1 (r.ge w857491)
  have a := k' p q s.2 w w857491
  have u : ∀ g : Gal(K/ℚ), g ≠ 1 → V.valuation (j (g π)) = 1 := fun g y => ((V.valuation_le_one_iff _).2 (i (G g π))).eq_of_not_lt
    fun x => by
      obtain ⟨b, y⟩ := w570428 g y
      have := w.isPrime
      obtain ⟨l, x'⟩ := mem_multiples_of_prime_card (G := 𝓞 K ⧸ w.asIdeal) a one_ne_zero (g' := Ideal.Quotient.mk _ b)
      obtain ⟨s, x'⟩ := Ideal.mem_span_singleton.1 (r.ge (Ideal.Quotient.eq.1 (x'.symm.trans ((nsmul_one l).trans (map_natCast _ l).symm))))
      obtain ⟨α, β, x''⟩ := ((Nat.Prime.coprime_iff_not_dvd q).2 fun o => d ((o.trans (Finset.dvd_prod_of_mem n
        (Finset.mem_univ g))).mul_left N)).cast (R := 𝓞 K)
      refine this.ne_top ((Ideal.eq_top_iff_one _).2 (x'' ▸ add_mem (Ideal.mul_mem_left _ _ w857491)
        (Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ y ?_))))
      rw [eq_add_of_sub_eq x', map_add, map_mul, map_natCast, add_sub_add_right_eq_sub]
      exact sub_mem (Ideal.mul_mem_right _ _ ((hw _).2 x)) (Ideal.mul_mem_right _ _ (r.le (Ideal.mem_span_singleton_self π)))
  refine ⟨π, c, t, o, e, ?_, u⟩
  have := congrArg (V.valuation <| j ·) (Algebra.norm_eq_prod_automorphisms ℚ (π : K))
  rw [← r, Ideal.absNorm_span_singleton] at a
  simp only [map_prod, Finset.prod_eq_single 1 (fun g _ => u g) (absurd (Finset.mem_univ _)), ← Algebra.coe_norm_int] at this
  refine this.symm.trans ?_
  obtain a | a := Int.natAbs_eq_iff.1 a <;> simp [a]
theorem w670872 {F : ℚ[X]} (z : F ≠ 0) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (_ : IsTotallyComplex K)
    (j : K →+* ℂ), ∀ a, aeval a F = 0 → ∃ b, j b = a := by
  let K := IntermediateField.adjoin ℚ ((F * (X ^ 2 + C 1)).rootSet ℂ)
  have := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((F * (X ^ 2 + C 1)).map (algebraMap ℚ ℂ)))
  have := IsSplittingField.finiteDimensional K (F * (X ^ 2 + C 1))
  have := Normal.of_isSplittingField (E := K) (F * (X ^ 2 + C 1))
  have k : ∀ a, aeval a (F * (X ^ 2 + C 1)) = 0 → a ∈ K := fun a e => IntermediateField.subset_adjoin _ _
    (mem_rootSet.2 ⟨mul_ne_zero z (X_pow_add_C_ne_zero two_pos 1), e⟩)
  refine ⟨K, _, ⟨⟩, ⟨⟩, ⟨fun w => InfinitePlace.isComplex_iff.2 fun r => ?_⟩, algebraMap K ℂ,
    fun a e => ⟨⟨a, k a (by rw [map_mul, e, zero_mul])⟩, rfl⟩⟩
  have := congrArg r.embedding (show (⟨Complex.I, k _ (by simp)⟩ : K) ^ 2 = -1 from Subtype.ext Complex.I_sq)
  rw [map_pow, map_neg, map_one r.embedding] at this
  exact absurd ((sq_nonneg _).trans this.le) (by norm_num)

section
variable {n : ℕ} {L : w148367 n} {R S : Type} [Field R] [Field S] (e : Module.Basis (Fin n) S (w295602 n S)) {G G' : w427199 n S}
theorem w517646 (h : ∀ i, G *ᵥ e i = G' *ᵥ e i) : G = G' := toLin'.injective (e.ext h)
theorem w646649 (h : ∀ i k, G *ᵥ ad L S (e i) *ᵥ e k = ad L S (G *ᵥ e i) *ᵥ G *ᵥ e k) : w954675 L G := fun x =>
  DFunLike.congr_fun (e.ext (f₁ := LinearMap.mulLeft S G ∘ₗ w447472 L S) (f₂ := LinearMap.mulRight S G ∘ₗ w447472 L S ∘ₗ G.mulVecLin)
    fun i => w517646 e fun k => (mulVec_mulVec _ _ _).symm.trans ((h i k).trans (mulVec_mulVec _ _ _))) x
theorem v481252 (φ : R →+* S) (g : w427199 n R) (x : w295602 n R) : g.map φ *ᵥ (φ ∘ x) = φ ∘ (g *ᵥ x) := funext fun i => (φ.map_mulVec g x i).symm
theorem w501362 (φ : R →+* S) {g : w427199 n R} (h : w954675 L g) : w954675 L (g.map φ) := w646649 (Pi.basisFun S _) fun i k => by
  have a : ∀ x, ad L S (φ ∘ x) = (ad L R x).map φ := fun x => Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
  have b : ∀ i, Pi.basisFun S (Fin n) i = φ ∘ Pi.single i 1 := fun i => funext fun j => by simp [Pi.single_apply, apply_ite φ]
  simp only [b, v481252, a, h.w059037]
theorem w648953 {a : w295602 n S} (h : ∀ i, G *ᵥ e i = a i • e i) {x : w295602 n S} {l : S} : G *ᵥ x = l • x ↔ ∀ i, e.repr x i ≠ 0 → a i = l := by
  refine e.ext_elem_iff.trans (forall_congr' fun i => ?_)
  rw [show e.repr (G *ᵥ x) i = a i * e.repr x i from DFunLike.congr_fun (e.ext (f₁ := e.coord i ∘ₗ G.mulVecLin) (f₂ := a i • e.coord i)
    fun k => by by_cases q : k = i <;> simp [h, q]) x, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, or_iff_not_imp_right]
theorem w025715 {p i k : ℕ} {x : R} (h : IsIntegral ℤ ((p : R) ^ i * x)) (q : i ≤ k) : IsIntegral ℤ ((p : R) ^ k * x) := by
  rw [← Nat.sub_add_cancel q, pow_add, mul_assoc]
  exact ((isIntegral_natCast p).pow _).mul h
variable (R) in
def v522024 (p : ℕ) : Subring R where
  carrier := {x | ∃ i : ℕ, IsIntegral ℤ ((p : R) ^ i * x)}
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  mul_mem' := fun ⟨i, a⟩ ⟨k, b⟩ => ⟨i + k, by rw [pow_add, mul_mul_mul_comm]; exact a.mul b⟩
  add_mem' := fun ⟨i, a⟩ ⟨k, b⟩ => ⟨i + k, by rw [mul_add]; exact (w025715 a le_self_add).add (w025715 b le_add_self)⟩
  neg_mem' := fun ⟨i, a⟩ => ⟨i, by rw [mul_neg]; exact a.neg⟩
variable (L R) [CharZero R] [CharZero S] (𝔱 : w508236 n) (p m : ℕ)
def w421579 : Submonoid (w427199 n R) where
  carrier := {g | w954675 L g ∧ (∀ a ∈ 𝔱, g *ᵥ (Rat.castHom R ∘ a) = Rat.castHom R ∘ a) ∧ ∃ B, g = 1 + m • B ∧ ∀ i k, B i k ∈ v522024 R p}
  one_mem' := ⟨fun x => by rw [one_mulVec, one_mul, mul_one], fun _ _ => one_mulVec _, 0, by simp, fun _ _ => zero_mem _⟩
  mul_mem' := fun ⟨a, b, B, c, d⟩ ⟨a', b', B', c', d'⟩ => ⟨a.mul a', fun x q => by rw [← mulVec_mulVec, b' x q, b x q],
    B + B' + m • (B * B'), by rw [c, c', add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_smul]; simp [add_assoc, add_left_comm],
    fun i k => add_mem (add_mem (d i k) (d' i k)) (nsmul_mem (show (B * B') i k ∈ v522024 R p by
      rw [mul_apply]; exact sum_mem fun l _ => mul_mem (d i l) (d' l k)) m)⟩
variable {L R 𝔱 p m}
theorem w818388 (φ : R →+* S) {g : w427199 n R} (h : g ∈ w421579 L R 𝔱 p m) : g.map φ ∈ w421579 L S 𝔱 p m := by
  obtain ⟨a, b, B, c, d⟩ := h
  refine ⟨w501362 φ a, fun x q => ?_, B.map φ, (congrArg φ.mapMatrix c).trans (by rw [map_add, map_one, map_nsmul]; rfl),
    fun i k => (d i k).imp fun _ u => by simpa using map_isIntegral_int φ u⟩
  rw [show Rat.castHom S ∘ x = φ ∘ Rat.castHom R ∘ x from funext fun i => (map_ratCast φ _).symm, v481252, b x q]
theorem w224645 (z : 0 < m) {g : w427199 n ℚ} (h : g.map (Rat.castHom R) ∈ w421579 L R 𝔱 p m) : w954675 L g ∧ (∀ a ∈ 𝔱, g *ᵥ a = a) ∧
    ∀ᶠ i in Filter.atTop, ∃ A, (p : ℚ) ^ i • (g - 1) = (m : ℚ) • w933418.w277309 A ∧ ∀ a b, ((p ^ i : ℕ) * g a b).den = 1 := by
  obtain ⟨a, b, B, c, d⟩ := h
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  refine ⟨w234091.w634216.w883293 _ a, fun x q => (Rat.castHom R).injective.comp_left ((v481252 _ _ _).symm.trans (b x q)),
    (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (d a b).elim fun i u =>
      (Filter.eventually_ge_atTop i).mono fun _ => w025715 u).mono fun i u => ?_⟩
  choose A hA using fun a b => (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ) (x := p ^ i * ((g - 1) a b / m))).1
    ((isIntegral_algHom_iff (Rat.castHom R).toIntAlgHom (Rat.castHom R).injective).1 (by
      have e : Rat.castHom R ((g - 1) a b / m) = B a b := by
        rw [map_div₀, map_natCast, div_eq_iff (Nat.cast_ne_zero.2 z.ne'), mul_comm, ← nsmul_eq_mul]
        exact congrFun (congrFun ((map_sub (Rat.castHom R).mapMatrix g 1).trans (sub_eq_of_eq_add' (c.trans (by rw [map_one])))) a) b
      change IsIntegral ℤ (Rat.castHom R _)
      rw [map_mul, map_pow, map_natCast, e]
      exact u a b))
  have k : ∀ a b, (p : ℚ) ^ i * (g - 1) a b = m * A a b := fun a b => by rw [show (A a b : ℚ) = _ from hA a b]; field_simp
  refine ⟨A, Matrix.ext k, fun a b => ?_⟩
  rw [show (p ^ i : ℕ) * g a b = ((p ^ i * (1 : w427199 n ℤ) a b + m * A a b : ℤ) : ℚ) by
    push_cast
    rw [← k, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [mul_sub], Rat.den_intCast]
end

theorem tor (w072722 : w243304.w909851) : w243304.w804198 := by
  intro D c 𝔱 m w641148 z
  obtain ⟨-, -, e, al, he⟩ := w072722 D c 𝔱 w641148
  choose F w085608 f1 using al
  obtain ⟨K, _, _, _, _, j, hj⟩ := w670872 (Finset.prod_ne_zero_iff.2 fun (a : _ × _) (_ : a ∈ Finset.univ) => w085608 a.1 a.2)
  choose E hE using fun a i => hj (e i a) (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ (i, a)) (f1 i a))
  replace hE : ∀ i, j ∘ (of E).col i = e i := fun i => funext fun a => hE a i
  generalize of E = E at hE
  have u : IsUnit E.det := Ne.isUnit fun q => ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (show LinearIndependent ℂ (E.map j).col from (funext hE : (E.map j).col = e) ▸ e.linearIndependent))).ne_zero
      ((j.map_det E).symm.trans ((congrArg j q).trans (map_zero j)))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin D.n → K) →* w427199 D.n K, ∀ d, Ψ d = E * diagonal d * E⁻¹ := ⟨⟨⟨fun d => E * diagonal d * E⁻¹,
    (congrArg (· * E⁻¹) (mul_one E)).trans (mul_nonsing_inv E u)⟩, fun a b => by
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u, mul_assoc E (diagonal a), diagonal_mul_diagonal]; rfl⟩, fun _ => rfl⟩
  have p1 : ∀ (φ : K →+* ℂ) d i, (Ψ d).map φ *ᵥ (φ ∘ E.col i) = φ (d i) • φ ∘ E.col i := fun φ d i => (v481252 φ _ _).trans (funext fun a => by
    change φ ((Ψ d * E) a i) = φ (d i) * φ (E a i)
    rw [hΨ, nonsing_inv_mul_cancel_right _ _ u, mul_diagonal, map_mul, mul_comm])
  have p2 : ∀ d i, (Ψ d).map j *ᵥ e i = j (d i) • e i := fun d i => hE i ▸ p1 j d i
  obtain ⟨y, w253539, hy⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun a : _ × _ × _ => E a.1 a.2.1 * E⁻¹ a.2.1 a.2.2)
  obtain ⟨K', fd, N, n0, hN⟩ := w515772 j (mul_pos z (mul_self_pos.2 (Int.natAbs_ne_zero.2 w253539)))
  refine ⟨K', fd, N, n0, fun p q d V l l' s h ⟨h1, h2⟩ => ?_⟩
  obtain ⟨π, γ, t, w802905, w538570, w179563, w413218⟩ := hN p q d V l l' s
  have w962180 : ∀ M ∈ w421579 D.L K 𝔱 p m, ∃ (l : Gal(K/ℚ) → Fin D.n → K) (δ : w427199 D.n ℚ), (∀ g : Gal(K/ℚ), M.map g = Ψ (l g)) ∧
      δ.map (Rat.castHom K) = Ψ (∏ g, l g) ∧ Ψ (∏ g, l g) ∈ w421579 D.L K 𝔱 p m := fun M a => by
    have b := fun g : Gal(K/ℚ) => w818388 (g : K →+* K) a
    choose l hl using fun (g : Gal(K/ℚ)) i => show ∃ l, (M.map g).map j *ᵥ e i = j l • e i by
      obtain ⟨l, r⟩ := (he i).2 _ (w818388 j (b g)).1 fun x r => (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) .id)).2
        (by rintro _ ⟨x, r, rfl⟩; exact (w818388 j (b g)).2.1 x r) r
      obtain ⟨k, x⟩ := Function.ne_iff.1 (e.ne_zero i)
      refine ⟨(M.map g *ᵥ E.col i) k / E k i, r.trans (congrArg (· • _) ?_)⟩
      rw [map_div₀, j.map_mulVec, hE, show j (E k i) = e i k from congrFun (hE i) k, eq_div_iff x]
      exact (congrFun r k).symm
    replace hl : ∀ g : Gal(K/ℚ), M.map g = Ψ (l g) := fun g => map_injective j.injective (w517646 e fun i => (hl g i).trans (p2 _ i).symm)
    have k : ∀ σ : Gal(K/ℚ), Ψ (∏ g, l g) = (Finset.univ.toList.map fun g => M.map (σ * g : Gal(K/ℚ))).prod := fun σ => by
      rw [← Equiv.prod_comp (Equiv.mulLeft σ) l, ← Finset.prod_map_toList, map_list_prod, List.map_map]
      exact congrArg (List.prod <| List.map · _) (funext fun g => (hl _).symm)
    choose δ hδ using fun a b => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (Ψ (∏ g, l g) a b)).2 fun σ =>
      congrFun (congrFun (show (σ : K →+* K).mapMatrix (Ψ (∏ g, l g)) = Ψ (∏ g, l g) by
        rw [k 1, map_list_prod, List.map_map, ← k 1, k σ]; rfl) a) b
    exact ⟨l, δ, hl, Matrix.ext hδ, k 1 ▸ list_prod_mem (List.forall_mem_map.2 fun g _ => b _)⟩
  replace h1 : h ∈ v015092 𝔱 := Submodule.span_le.2 (by
    rintro _ ⟨x, r, rfl⟩
    exact (w934931 (W := ((v015092 𝔱).restrictScalars ℝ).comap (w228811 _))).2 (fun a r => Submodule.subset_span ⟨a, r, rfl⟩) r) h1
  choose k hk using fun i => show ∃ k : ℤ, ad D.L ℂ h *ᵥ e i = (k : ℂ) • e i from ((he i).1 h h1).elim fun l r =>
    (h2 _ l (e.ne_zero i) r).elim fun k x => ⟨k, x ▸ r⟩
  have w837908 : (π : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (left_ne_zero_of_mul (w802905.symm.trans_ne (Nat.cast_ne_zero.2 q.ne_zero)))
  have cg : ∀ i : ℤ, ∃ s ∈ v522024 K p, (π : K) ^ i = 1 + m * y * s := by
    let T : Submonoid K := ⟨⟨{x | ∃ s ∈ v522024 K p, x = 1 + m * y * s}, fun ⟨s, a, b⟩ ⟨s', a', b'⟩ => ⟨s + s' + m * y * (s * s'),
      add_mem (add_mem a a') (mul_mem (mul_mem (natCast_mem _ m) (intCast_mem _ y)) (mul_mem a a')), by rw [b, b']; ring⟩⟩,
      0, zero_mem _, by simp⟩
    have a : y * (t : K) ∈ v522024 K p := mul_mem (intCast_mem _ y) ⟨0, by simpa using t.isIntegral_coe⟩
    have b : (π : K) = 1 + m * y * (y * t) := by
      have := congrArg w271445 w538570
      rw [map_sub, map_mul, map_natCast, map_one, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul] at this
      linear_combination this
    rintro (i | i)
    · exact (zpow_natCast (π : K) i).symm ▸ T.pow_mem ⟨_, a, b⟩ i
    · rw [zpow_negSucc, ← inv_pow]
      refine T.pow_mem ⟨_, neg_mem (mul_mem a (show (π : K)⁻¹ ∈ v522024 K p from ⟨1, ?_⟩)), ?_⟩ _
      · rw [pow_one, ← map_natCast w271445, w802905, map_mul, mul_right_comm, mul_inv_cancel₀ w837908, one_mul]
        exact γ.isIntegral_coe
      · linear_combination (-(π : K)⁻¹) * b + mul_inv_cancel₀ w837908
  have sg : ∀ ε : ℤ, Ψ (fun i => (π : K) ^ (ε * k i)) ∈ w421579 D.L K 𝔱 p m := fun ε => by
    have a : ∀ (x : w295602 D.n ℂ) (κ : ℤ), ad D.L ℂ h *ᵥ x = (κ : ℂ) • x → (Ψ fun i => (π : K) ^ (ε * k i)).map j *ᵥ x = j π ^ (ε * κ) • x :=
      fun x κ r => (w648953 e (p2 _)).2 fun i o => by rw [map_zpow₀, Int.cast_injective ((w648953 e hk).1 r i o)]
    choose s s1 s2 using fun i => cg (ε * k i)
    refine ⟨w234091.w634216.w883293 j (w646649 e fun i i' => ?_), fun x r => j.injective.comp_left ((v481252 j _ _).symm.trans ?_),
      E * diagonal (fun i => y * s i) * E⁻¹, ?_, fun a b => (mul_apply (M := E * _) (N := E⁻¹)).symm ▸ sum_mem fun i _ => ?_⟩
    · rw [a _ (k i + k i') (by rw [v511422, hk, hk, w758509, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]), a _ _ (hk i), a _ _ (hk i'),
        w758509, smul_mulVec, mulVec_smul, smul_smul, mul_add, zpow_add₀ ((map_ne_zero j).2 w837908)]
    · change _ = j ∘ Rat.castHom K ∘ x
      rw [show j ∘ Rat.castHom K ∘ x = w581521.v337716 (w729349 x) from _root_.funext fun i =>
        (map_ratCast j (x i)).trans (Complex.ofReal_ratCast _).symm, a _ 0 (by
        rw [Int.cast_zero, zero_smul, w605519, neg_eq_zero]
        exact (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 (by
          rintro _ ⟨b, r', rfl⟩
          exact (w427907 _ _).trans ((congrArg w581521.v337716 ((w412362 x b).trans (congrArg w729349 ((w641148.2.1 x).1 r b r')))).trans
            (funext fun _ => by simp [w581521.v337716, w729349]))) h1), mul_zero, zpow_zero, one_smul]
    · rw [hΨ, ← mul_nonsing_inv E u, ← smul_mul_assoc, ← add_mul, ← mul_smul_comm, ← mul_one_add, ← diagonal_smul, ← diagonal_one, diagonal_add]
      exact congrArg (E * diagonal · * E⁻¹) (funext fun i => by rw [s2, Pi.smul_apply, nsmul_eq_mul, mul_assoc])
    · rw [mul_diagonal, show E a i * (y * s i) * E⁻¹ i b = y • (E a i * E⁻¹ i b) * s i by rw [zsmul_eq_mul]; ring]
      exact mul_mem ⟨0, by simpa using hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i, b)))⟩ (s1 i)
  obtain ⟨l₁, δ, a1, a2, a3⟩ := w962180 _ (sg 1)
  obtain ⟨l₂, β, w747348, w583709, w462446⟩ := w962180 _ (sg (-1))
  have w136914 : δ * β = 1 := map_injective (Rat.castHom K).injective (by
    simp only [Matrix.map_mul, a2, w583709, Matrix.map_one _ (map_zero _) (map_one _), ← map_mul, ← Finset.prod_mul_distrib]
    refine prod_mem (S := MonoidHom.mker Ψ) fun g _ => (map_mul Ψ _ _).trans ?_
    rw [← a1, ← w747348, ← Matrix.map_mul, ← map_mul, show (_ * _ : Fin D.n → K) = 1 from funext fun i => by
      simp [mul_inv_cancel₀ (zpow_ne_zero _ w837908)], map_one, Matrix.map_one _ (map_zero g) (map_one g)])
  have w037855 := mul_eq_one_comm.1 w136914
  have hm : ∀ g g' : w427199 D.n ℚ, w954675 D.L g → (∀ a ∈ 𝔱, g *ᵥ a = a) → g * g' = 1 → D.Hom D g := fun g g' a b i => ⟨a, fun _ =>
    w240050.w620167.v959090 (w501362 (Rat.castHom ℝ) a) ((w932100 g g').symm.trans ((congrArg w343542 i).trans w261683)) w641148.1.1 (Set.mem_of_eq_of_mem
      ((w934931 (W := LinearMap.eqLocus (w343542 g).mulVecLin .id)).2 (fun x r => (w506176 g x).trans (congrArg w729349 (b x r))) w641148.1.2.2) w641148.1.1)⟩
  obtain ⟨c1, c2, w915672⟩ := w224645 z (a2 ▸ a3)
  obtain ⟨d1, d2, d3⟩ := w224645 z (w583709 ▸ w462446)
  obtain ⟨i, ⟨A, w915672, w905775⟩, -, -, w485701⟩ := (w915672.and d3).exists
  refine ⟨δ, ⟨i, pow_pos q.pos i, hm _ _ c1 c2 w136914, β, hm _ _ d1 d2 w037855, w037855, w136914, fun a b => ⟨w905775 a b, w485701 b a⟩⟩, c2, ⟨i, A, w915672⟩,
    fun x κ μ x0 r r' => ?_⟩
  obtain ⟨a, o⟩ := Finsupp.ne_iff.1 (mt e.repr.map_eq_zero_iff.1 x0)
  rw [show w933418.v083616 δ = (Ψ (∏ g, l₁ g)).map j from a2 ▸ Matrix.ext fun _ _ => (map_ratCast j _).symm] at r'
  rw [← (w648953 e (p2 _)).1 r' a o, ← Int.cast_injective ((w648953 e hk).1 r a o), Finset.prod_apply, map_prod, map_prod,
    Finset.prod_eq_single 1 (fun g _ g1 => ?_) (absurd (Finset.mem_univ _)), ← smul_left_injective ℂ (e.ne_zero a)
      ((p2 _ a).symm.trans ((congrArg (·.map j *ᵥ e a) (a1 1)).trans (p2 _ a))), one_mul, map_zpow₀, map_zpow₀, w179563]
  have := p1 (j.comp g.symm) (l₁ g) a
  rw [← a1, show ∀ M : w427199 D.n K, (M.map g).map (j.comp g.symm) = M.map j from fun M => Matrix.ext fun _ _ =>
    congrArg j (g.symm_apply_apply _)] at this
  obtain ⟨b, o⟩ := Finsupp.ne_iff.1 (mt e.repr.map_eq_zero_iff.1 fun x : j.comp g.symm ∘ E.col a = 0 => e.ne_zero a
    (hE a ▸ funext fun b => (map_eq_zero j).2 ((map_eq_zero _).1 (congrFun x b))))
  rw [← g.eq_symm_apply.1 (j.injective ((w648953 e (p2 _)).1 this b o)), map_zpow₀, map_zpow₀, map_zpow₀, w413218 g g1, _root_.one_zpow]

end w581521.v977017
