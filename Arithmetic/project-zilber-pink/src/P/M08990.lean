import P.M86057

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open scoped TensorProduct
open MvPolynomial (eval₂Hom eval₂Hom_C eval₂Hom_X')

variable {p : ℕ} {S T A B W σ : Type} [CommRing S] [CommRing T] [CommRing A] [CommRing B] [CommRing W]
def w371044 (p : ℕ) (W : Type) [CommRing W] : Prop := p.Prime ∧ w544874 p W ∧ (I p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a

theorem w488423 {z : S} (c : IsAdicComplete (span {z}) S) (u : ℕ → S) : ∃ L, ∀ n, z ^ n ∣ ∑ l ∈ Finset.range n, z ^ l * u l - L := by
  have e : ∀ n (x y : S), x ≡ y [SMOD (span {z} ^ n • ⊤ : Submodule S S)] ↔ z ^ n ∣ x - y := fun n x y => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  simpa only [e] using c.toIsPrecomplete.prec (f := fun n => ∑ l ∈ Finset.range n, z ^ l * u l) fun l => (e _ _ _).2 (by
    rw [dvd_sub_comm, ← Finset.sum_Ico_eq_sub _ l]
    exact Finset.dvd_sum fun i h => (pow_dvd_pow _ (Finset.mem_Ico.1 h).1).mul_right _)
theorem w318652 (c : IsAdicComplete (I p S) S) [IsNoetherianRing (S ⧸ I p S)] : IsNoetherianRing S := .of_prime fun P hP => by
  have fg : (P.map (mk (I p S))).FG := IsNoetherian.noetherian _
  by_cases m : (p : S) ∈ P
  · refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective fg ?_ mk_surjective
    rw [Ideal.mk_ker, inf_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 m)]
    exact Submodule.fg_span_singleton _
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  choose b hb hb' using fun i => (Ideal.mem_map_iff_of_surjective _ mk_surjective).1 (ha.le (Submodule.subset_span ⟨i, rfl⟩))
  have st : ∀ x : P, ∃ (c : Fin n → S) (y : P), x.1 - ∑ i, c i * b i = p * y := fun x => by
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (ha.ge (Ideal.mem_map_of_mem _ x.2))
    choose c' hc using fun i => mk_surjective (c i)
    obtain ⟨y, e⟩ : (p : S) ∣ x.1 - ∑ i, c' i * b i := w051981.1 (by simp [← e, hc, hb'])
    exact ⟨c', ⟨y, (hP.mem_or_mem (e ▸ sub_mem x.2 (sum_mem fun i _ => P.mul_mem_left _ (hb i)))).resolve_left m⟩, e⟩
  choose u y e using st
  refine Submodule.fg_iff_exists_fin_generating_family.2 ⟨n, b, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hb)) fun x hx => ?_⟩
  choose L hL using fun i => w488423 c fun l => u (y^[l] ⟨x, hx⟩) i
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨L, (sub_eq_zero.1 (w461984 c.toIsHausdorff pm fun k => ?_)).symm⟩
  have : x - ∑ i, (∑ l ∈ Finset.range k, p ^ l * u (y^[l] ⟨x, hx⟩) i) * b i = p ^ k * (y^[k] ⟨x, hx⟩).1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Function.iterate_succ_apply']
      rw [pow_succ, mul_assoc, ← e]
      linear_combination ih
  rw [eq_add_of_sub_eq this, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun i _ => by rw [smul_eq_mul, ← sub_mul]; exact (hL i k).mul_right _)

theorem w037300 [IsDomain A] [IsIntegrallyClosed A] {f : A →+* B} (h : f.Etale) : IsReduced B ∧
    ∃ (n : ℕ) (e : Fin n → B), CompleteOrthogonalIdempotents e ∧ ∀ i, (span {1 - e i}).IsPrime := by
  classical
  algebraize [f]
  let K := FractionRing A
  obtain ⟨ι, _, F, _, _, ρ, -⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K (K ⊗[A] B)).1 inferInstance
  cases nonempty_fintype ι
  let r : B ⊗[A] K ≃+* ∀ i, F i := (Algebra.TensorProduct.comm A B K).toRingEquiv.trans ρ.toRingEquiv
  let g := r.toRingHom.comp (algebraMap B (B ⊗[A] K))
  have i : Function.Injective g := r.injective.comp (Algebra.TensorProduct.includeLeft_injective (S := A) (IsFractionRing.injective A K))
  have c := CompleteOrthogonalIdempotents.single F
  have : ∀ i, ∃ b, g b = Pi.single i 1 := fun i => by
    obtain ⟨x, e⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := K)).2 ⟨r.symm (Pi.single i 1),
      Polynomial.X ^ 2 - Polynomial.X, by monicity!, by simp [sq, ← map_mul, (c.idem i).eq]⟩
    have : (TensorProduct.toIntegralClosure A B K x).1 ∈ (algebraMap B (B ⊗[A] K)).range := by
      clear e
      induction x with
      | add x y a b => rw [map_add]; exact add_mem a b
      | tmul b a =>
        obtain ⟨a', e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.2
        refine ⟨a' • b, ?_⟩
        show (a' • b) ⊗ₜ 1 = b ⊗ₜ a.1
        rw [TensorProduct.smul_tmul, ← e, Algebra.algebraMap_eq_smul_one]
    rw [e] at this
    obtain ⟨b, e⟩ := this
    exact ⟨b, (congrArg r e).trans (r.apply_symm_apply _)⟩
  choose e he using this
  refine ⟨isReduced_of_injective g i, _, e ∘ (Fintype.equivFin ι).symm, (CompleteOrthogonalIdempotents.equiv _).2
    ((CompleteOrthogonalIdempotents.map_injective_iff g i).1 ((funext he : g ∘ e = _) ▸ c)), fun l => ?_⟩
  rw [Function.comp_apply]
  generalize (Fintype.equivFin ι).symm l = l
  convert RingHom.ker_isPrime ((Pi.evalRingHom F l).comp g)
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (by simp [he])) fun b q => Ideal.mem_span_singleton.2 ⟨b, i ?_⟩
  rw [map_mul, map_sub, map_one, he, sub_mul, ← Pi.single_mul_left, one_mul, one_mul, show g b l = 0 from q, Pi.single_zero, sub_zero]
theorem v252668 {n : ℕ} (c : IsAdicComplete (I p S) S) {e : Fin n → S ⧸ I p S} (h : CompleteOrthogonalIdempotents e) :
    ∃ ε : Fin n → S, CompleteOrthogonalIdempotents ε ∧ ∀ i, mk _ (ε i) = e i := by
  let f : (Fin n → ℤ) →+* S ⧸ I p S :=
    { toFun v := ∑ i, v i * e i, map_one' := by simpa using h.complete, map_zero' := by simp
      map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
      map_mul' v w := by
        simp only [Finset.sum_mul_sum, mul_mul_mul_comm _ (e _), h.mul_eq]
        simp }
  obtain ⟨g, a⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (⟨f, fun r => by simp only [algebraMap_int_eq, eq_intCast]; exact map_intCast f r⟩ : (Fin n → ℤ) →ₐ[ℤ] S ⧸ I p S)
  exact ⟨_, (CompleteOrthogonalIdempotents.single fun _ => ℤ).map (g : (Fin n → ℤ) →+* S), fun i =>
    (DFunLike.congr_fun a _).trans (by simp [f, Pi.single_apply])⟩

theorem v807956 (reg : IsRegular (p : S)) (h : S) : ∃ (V : Type) (_ : CommRing V) (π : S →+* V), w544874 p V ∧ w862183 p π ∧ IsUnit (π h) ∧
    (∀ b, ∃ a k, (p : V) ∣ π h ^ k * b - π a) ∧ (∀ a, (p : V) ∣ π a → ∃ k, (p : S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : S →+* T), IsAdicComplete (I p T) T → IsUnit (u h) → ∃! w : V →+* T, w.comp π = u := by
  let L := Localization.Away h
  obtain ⟨V, _, i, b, d⟩ := w619158 (map_natCast (algebraMap S L) p ▸ w692596 reg)
  refine ⟨V, _, i.comp (algebraMap S L), b, w723427.comp d.w368920, (IsLocalization.Away.algebraMap_isUnit h).map i, fun x => ?_,
    fun a q => ?_, fun T _ u t q => ?_⟩
  · obtain ⟨z, w, rfl⟩ := d.1 x
    obtain ⟨k, a, e⟩ := IsLocalization.Away.surj h z
    exact ⟨a, k, i (algebraMap S L h) ^ k * w, by simp only [RingHom.comp_apply, ← e, map_mul, map_pow]; ring⟩
  · obtain ⟨z, e⟩ := d.2 _ q
    obtain ⟨k, a', e'⟩ := IsLocalization.Away.surj h z
    obtain ⟨n, e⟩ := IsLocalization.Away.exists_of_eq (S := L) h (a := h ^ k * a) (b := p * a')
      (by simp only [map_mul, map_pow, map_natCast, e, ← e']; ring)
    exact ⟨n + k, h ^ n * a', by linear_combination e⟩
  obtain ⟨w, e, u'⟩ := v973109 b.1 d t pm (IsLocalization.Away.lift h q)
  exact ⟨w, (congrArg (RingHom.comp · (algebraMap S L)) e).trans (IsLocalization.Away.lift_comp h q), fun w' e' => u' w'
    (IsLocalization.ringHom_ext (.powers h) (e'.trans (IsLocalization.Away.lift_comp h q).symm))⟩

abbrev v424036 (p : ℕ) (j : W →+* S) (t : σ → S) : MvPolynomial σ (W ⧸ I p W) →+* S ⧸ I p S := eval₂Hom (v040221 p j) fun i => mk _ (t i)
variable {j : W →+* S} {t : σ → S}
theorem w393795 (f : MvPolynomial σ W) : v424036 p j t (f.map (mk _)) = mk _ (eval₂Hom j t f) :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (v424036 p j t).comp (MvPolynomial.map (mk _))) (g := (mk _).comp (eval₂Hom j t))
    (by simp; intro; rfl) (by simp)) f
theorem w807640 : w862183 p (eval₂Hom j t) ↔ (v424036 p j t).Etale := by
  let e : MvPolynomial σ W ⧸ I p _ →+* MvPolynomial σ (W ⧸ I p W) := Ideal.Quotient.lift _ (MvPolynomial.map (mk _)) fun a h => by
    obtain ⟨b, rfl⟩ := w552650.1 h
    rw [map_mul, map_natCast, ← map_natCast MvPolynomial.C, v918797 pm, map_zero, zero_mul]
  have b : e.Etale := .of_bijective ⟨Function.LeftInverse.injective (g := v424036 p MvPolynomial.C MvPolynomial.X) fun a => by
    obtain ⟨a, rfl⟩ := mk_surjective a
    exact (w393795 a).trans (by simp), Ideal.Quotient.lift_surjective_of_surjective _ _ (MvPolynomial.map_surjective _ mk_surjective)⟩
  rw [w033338, show v040221 p (eval₂Hom j t) = (v424036 p j t).comp e from Ideal.Quotient.ringHom_ext (RingHom.ext fun f => (w393795 f).symm)]
  exact ⟨v193183 b, RingHom.Etale.stableUnderComposition _ _ b⟩
theorem w785716 [Finite σ] (h : w862183 p (eval₂Hom j t)) : (v040221 p j).FiniteType := by
  rw [← MvPolynomial.eval₂Hom_comp_C (v040221 p j) fun i => mk _ (t i)]
  exact (RingHom.FiniteType.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 (w807640.1 h)).2.2).comp
    (RingHom.finiteType_algebraMap.2 inferInstance)

theorem w371044.ac (w : w371044 p W) : @IsAlgClosed (W ⧸ I p W) (@Ideal.Quotient.field _ _ _ w.2.2.1) := by
  have := w.2.2.1
  let := Ideal.Quotient.field (I p W)
  refine .of_exists_root _ fun f m i => ?_
  obtain ⟨g, rfl, d, m'⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective _ mk_surjective f) m
  obtain ⟨a, e⟩ := w.2.2.2 g m' (d ▸ Polynomial.degree_pos_of_irreducible i)
  exact ⟨mk _ a, by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, v708161.2 e]⟩
theorem w626910 (c : IsAdicComplete (I p W) W) (m : (I p W).IsMaximal) {a : W} : IsUnit a ↔ ¬ (p : W) ∣ a :=
  let := Ideal.Quotient.field (I p W)
  ⟨fun u d => m.ne_top (Ideal.eq_top_of_isUnit_mem _ (w552650.2 d) u), fun d => v791575 c (Ne.isUnit (mt v708161.1 d))⟩
theorem w371044.v791575 (w : w371044 p W) {a : W} : IsUnit a ↔ ¬ (p : W) ∣ a := w626910 w.2.1.2 w.2.2.1
theorem w946298 (c : IsAdicComplete (I p S) S) {𝔪 : Ideal S} (m : 𝔪.IsMaximal) : (p : S) ∈ 𝔪 :=
  (Ideal.mem_sInf.1 (IsAdicComplete.le_jacobson_bot (I p S) pm)) ⟨bot_le, m⟩

variable [Finite σ] (w : w371044 p W) (c : w544874 p S) (h : w862183 p (eval₂Hom j t))
include w h
theorem w881888 : IsNoetherianRing (S ⧸ I p S) ∧ IsJacobsonRing (S ⧸ I p S) := by
  have := w.2.2.1
  let := Ideal.Quotient.field (I p W)
  have f := w785716 h
  refine ⟨?_, f.isJacobsonRing⟩
  algebraize [v040221 p j]
  exact Algebra.FiniteType.isNoetherianRing (W ⧸ I p W) _
theorem w609299 : IsReduced (S ⧸ I p S) ∧
    ∃ (n : ℕ) (e : Fin n → S ⧸ I p S), CompleteOrthogonalIdempotents e ∧ ∀ i, (span {1 - e i}).IsPrime :=
  have := w.2.2.1
  let := Ideal.Quotient.field (I p W)
  w037300 (w807640.1 h)
theorem w570589 : (I p S).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).2 (w609299 w h).1
include c
theorem w165537 : IsNoetherianRing S := have := (w881888 w h).1; w318652 c.2
theorem w797147 : ∃ (n : ℕ) (ε : Fin n → S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : S), 1 - ε i}).IsPrime := by
  obtain ⟨n, e, a, b⟩ := (w609299 w h).2
  obtain ⟨ε, d, f⟩ := v252668 c.2 a
  refine ⟨n, ε, d, fun i => ?_⟩
  convert (b i).comap (mk (I p S))
  rw [← f, ← map_one (mk (I p S)), ← map_sub, ← Set.image_singleton (f := mk (I p S)), ← Ideal.map_span, Ideal.comap_map_of_surjective _ mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Ideal.span_insert, sup_comm]
variable [v742983]
theorem v749107 {𝔪 : Ideal S} (m : 𝔪.IsMaximal) : ∃ z : S →+* W, z.comp j = .id W ∧ 𝔪 = (I p W).comap z := by
  have := w.2.2.1
  let := Ideal.Quotient.field (I p W)
  let := Ideal.Quotient.field 𝔪
  have := w.ac
  have l := (Ideal.span_singleton_le_iff_mem _).2 (w946298 c.2 m)
  let a := RingEquiv.ofBijective _ (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.finite_iff_finiteType_of_isJacobsonRing.2
    ((w785716 h).comp_surjective (Ideal.Quotient.factor_surjective l))).to_isIntegral)
  choose τ e using fun i => mk_surjective (a.symm (mk 𝔪 (t i)))
  obtain ⟨z, ⟨w617143, w020316⟩, -⟩ := v602622 c h w.2.1.2 pm (eval₂Hom (.id W) τ) (a.symm.toRingHom.comp (mk 𝔪))
    (MvPolynomial.ringHom_ext (fun r => by simp; exact a.symm_apply_eq.2 rfl) (by simp [e]))
  refine ⟨z, RingHom.ext fun r => by simpa using DFunLike.congr_fun w020316 (.C r), Ideal.ext fun s => ?_⟩
  rw [Ideal.mem_comap, ← eq_zero_iff_mem, ← eq_zero_iff_mem, ← map_eq_zero_iff _ a.symm.injective]
  exact Eq.congr_left (DFunLike.congr_fun w617143 s).symm
theorem w430093 {Q : Ideal (S ⧸ I p S)} (q : Q.IsRadical) {f : S} (n : mk _ f ∉ Q) :
    ∃ z : S →+* W, z.comp j = .id W ∧ (∀ s, mk _ s ∈ Q → (p : W) ∣ z s) ∧ ¬ (p : W) ∣ z f := by
  rw [← isJacobsonRing_iff.1 (w881888 w h).2 Q q, Ideal.jacobson, Ideal.mem_sInf] at n
  push Not at n
  obtain ⟨M, ⟨l, m⟩, n⟩ := n
  obtain ⟨z, a, b⟩ := v749107 w c h (Ideal.comap_isMaximal_of_surjective (mk (I p S)) mk_surjective (K := M))
  exact ⟨z, a, fun s d => w552650.1 (b.le (l d)), fun d => n (b.ge (w552650.2 d))⟩
theorem w807418 (f : S) (d : ∀ z : S →+* W, z.comp j = .id W → (p : W) ∣ z f) : (p : S) ∣ f := by_contra fun n =>
  have := (w609299 w h).1
  let ⟨z, a, _, b⟩ := w430093 w c h Ideal.isRadical_bot (mt v708161.1 n)
  b (d z a)

end w581521.w556393.E
