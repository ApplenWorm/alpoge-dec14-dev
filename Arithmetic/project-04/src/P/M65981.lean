module
public import P.M46543
public import P.M25666
public import P.M73365
public import P.M61091
import P.M29589

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma w318596 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have w462571 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [w462571, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [w462571, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma w365356 {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have w038838 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 w038838)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma w482027 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra w713276
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 w713276)
  have w458178 : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have w220495 : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg w458178 j
    exact le_add_of_nonneg_left this
  have w446516 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν w220495
  rw [w446516, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma w569633 (p : ℕ) [NeZero p] (m : ℕ) (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T ^ (m : ℤ) • τ : ℍ) : ℂ) =
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ m * Function.Periodic.qParam p τ := by
  rw [ModularGroup.coe_T_zpow_smul_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Function.Periodic.qParam,
    Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma w375648 {p : ℕ} [NeZero p] {f f' : ℍ → ℂ} {β γ : ℕ → ℂ} (m : ℕ)
    (hf : w899367 p p f β) (hf' : w899367 p p f' γ)
    (he : ∀ τ, f' τ = f (ModularGroup.T ^ (m : ℤ) • τ)) :
    w899367 p p f' (fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (m * n)) := by
  refine ⟨hf'.1, fun τ => ?_⟩
  have h := hf.2 (ModularGroup.T ^ (m : ℤ) • τ)
  rw [w569633, ← he] at h
  have hp1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  convert h using 1
  · funext n
    beta_reduce
    rw [mul_pow, pow_mul]
    ring
  · rw [mul_pow, ← pow_mul, mul_comm m p, pow_mul, hp1, one_pow, one_mul]

private lemma w781373 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma w596060 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma w157339 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : w384601 e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (w267276 e k a) = w267276 e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, w596060]
  fin_cases k <;>
    simp [w267276, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

private lemma w376315 (w513829 : w207341) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : w478571 F L W p ι ζ) :
    w949631 P.τ = ι (algebraMap F L (w420111 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have w870431 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [w432647 w513829 _ w870431 Λ hΛ P.τ hτ]
  simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma w841371 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) {p : ℕ} (hp : p ≠ 0)
    (w626395 : w698702 v (6 * p : F) = 0) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have w911673 : v.valuation F (6 * p : F) = 1 := by
    have w713276 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold w698702 at w626395
    rw [← WithZero.exp_log w713276, neg_eq_zero.1 w626395, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have w458281 : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have w710571 : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt w458281
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, w911673] at this
    exact lt_irrefl _ this
  have w988482 : w698702 v (p : F) = 0 := by
    unfold w698702
    rw [w710571, WithZero.log_one, neg_zero]
  have w593241 : w698702 w (p : L) = 0 := by
    have := w835629 hwv (p : F)
    rwa [map_natCast, w988482, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, w593241, Int.cast_zero, WithTop.coe_zero] at this


theorem w775958
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w410659 : w210971) (w146387 : w670075)
    (w403273 : w356851) (w376242 : w205310)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0) (w573381 : 0 < -w698702 v (w420111 W) ∧ -w698702 v (w420111 W) < p)
    (σ : L ≃ₐ[F] L) (hσ : w432164 w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : w384601 P.e σ M) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ' : ∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y))
    (w312890 : ∀ z, ν (σ' z) = ν z) (κ : w012249 p →+* L) (hκ : ∀ z, ι (κ z) = z) :
    ∃ Λ : ℝ, ∀ (q : F) (x : Ω) (g : SL(2, ℤ)), w698702 v q = -w698702 v (w420111 W) →
      x ^ p = algebraMap L Ω (algebraMap F L q) → w087859 P.e ν κ x g Λ →
      ∃ ε r : ZMod p, (ε = 1 ∨ ε = -1) ∧
        σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) ^
          (-r).val * x ∧
        M = ε • ((g.1.map ((↑) : ℤ → ZMod p))⁻¹ * !![1, r; 0, 1] * g.1.map ((↑) : ℤ → ZMod p)) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨w586492, hg0⟩ : ∃ w586492 : w012249 p,
      w586492 = ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ := ⟨_, rfl⟩
  obtain ⟨w034203, w901455⟩ : ∃ z : L, z = κ w586492 := ⟨_, rfl⟩
  have w188232 : IsPrimitiveRoot w034203 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι)
      (by rw [w901455, hκ, hg0]; exact w318596 p) ι.injective
  have hω : IsPrimitiveRoot (algebraMap L Ω w034203) p :=
    w188232.map_of_injective (algebraMap L Ω).injective
  have w038838 : algebraMap L Ω w034203 ≠ 0 := hω.ne_zero hpP.ne_zero
  have w054308 : ν (p : Ω) = 0 := w841371 hwv hpP.ne_zero w626395 ν hν
  have w445839 : σ w034203 = w034203 := by
    have hle : w.valuation L w034203 ≤ 1 := by
      by_contra h
      push Not at h
      have h2 : w.valuation L w034203 ^ p = 1 := by rw [← map_pow, w188232.pow_eq_one, map_one]
      exact (one_lt_pow₀ h hpP.ne_zero).ne' h2
    by_contra w713276
    have w579870 : σ w034203 - w034203 ≠ 0 := sub_ne_zero.2 w713276
    have hpos : 0 < ν (algebraMap L Ω (σ w034203 - w034203)) := by
      have w961853 : w.valuation L (σ w034203 - w034203) ≠ 0 := (Valuation.ne_zero_iff _).2 w579870
      have hl : WithZero.log (w.valuation L (σ w034203 - w034203)) < 0 := by
        rw [WithZero.log_lt_iff_lt_exp w961853, WithZero.exp_zero]
        exact hσ w034203 hle
      have ho : (0 : ℝ) < (w698702 w (σ w034203 - w034203) : ℝ) := by
        unfold w698702
        exact_mod_cast (by omega : (0 : ℤ) < -WithZero.log (w.valuation L (σ w034203 - w034203)))
      rw [hν _ w579870]
      exact WithTop.coe_pos.2 ho
    have w205544 : (σ w034203) ^ p = 1 := by rw [← map_pow, w188232.pow_eq_one, map_one]
    have hη : algebraMap L Ω (σ w034203) * (algebraMap L Ω w034203)⁻¹ = 1 := by
      refine w482027 ν w054308 ?_ ?_
      · rw [mul_pow, ← map_pow, w205544, map_one, inv_pow, hω.pow_eq_one, inv_one, mul_one]
      · have e : algebraMap L Ω (σ w034203) * (algebraMap L Ω w034203)⁻¹ - 1 =
            algebraMap L Ω (σ w034203 - w034203) * (algebraMap L Ω w034203)⁻¹ := by
          rw [map_sub, sub_mul, mul_inv_cancel₀ w038838]
        rw [e, AddValuation.map_mul, AddValuation.map_inv,
          w365356 ν hp0 hω.pow_eq_one, neg_zero, add_zero]
        exact hpos
    rw [mul_inv_eq_one₀ w038838] at hη
    exact w713276 ((algebraMap L Ω).injective hη)
  have w722074 : ∀ z, σ (κ z) = κ z := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [w901455, hg0] at w445839
      exact w445839
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : w012249 p) = 0 := rfl
      rw [h, map_zero, map_zero]
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : w012249 p) = 1 := rfl
      rw [h, map_one, map_one]
    | add y y' hy hy' ih ih' =>
      have h : (⟨y + y', Subring.add_mem _ hy hy'⟩ : w012249 p) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
      rw [h, map_add, map_add, ih, ih']
    | neg y hy ih =>
      have h : (⟨-y, Subring.neg_mem _ hy⟩ : w012249 p) = -⟨y, hy⟩ := rfl
      rw [h, map_neg, map_neg, ih]
    | mul y y' hy hy' ih ih' =>
      have h : (⟨y * y', Subring.mul_mem _ hy hy'⟩ : w012249 p) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
      rw [h, map_mul, map_mul, ih, ih']
  have w632629 : w420111 W ≠ 0 := by
    intro h
    have h1 := w573381.1
    rw [h] at h1
    simp [w698702] at h1
  have w910804 : w420111 W ≠ 1728 := by
    intro h
    have h1 := w573381.1
    rw [h] at h1
    have hle : v.valuation F (1728 : F) ≤ 1 := by
      exact_mod_cast v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F)
    have w713276 : v.valuation F (1728 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (by norm_num)
    have hl : WithZero.log (v.valuation F (1728 : F)) ≤ 0 := by
      rwa [WithZero.log_le_iff_le_exp w713276, WithZero.exp_zero]
    unfold w698702 at h1
    omega
  have w610478 := w376315 w513829 hΔ P
  have hj0 : w949631 P.τ ≠ 0 := by
    rw [w610478]
    intro h
    exact w632629 ((map_eq_zero _).1 ((map_eq_zero _).1 h))
  have w548562 : w949631 P.τ ≠ 1728 := by
    rw [w610478]
    intro h
    apply w910804
    apply (ι.comp (algebraMap F L)).injective
    simp only [RingHom.comp_apply, map_ofNat]
    exact h
  have hL := w513829 P.τ
  have hD0 : w062041 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, w383786, h, div_zero]
  have w807787 : w235363 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, w383786, h]
    simp
  have w965693 : w325411 P.τ ≠ 0 := by
    intro h
    apply w548562
    have e : w062041 P.τ = w235363 P.τ ^ 3 / 1728 := by
      rw [w062041, h]
      ring
    rw [← hL, w383786, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 w807787)]
  have hX : ∀ b b', w709496 0 p b P.τ = w709496 0 p b' P.τ →
      w102959 p b P.τ = w102959 p b' P.τ := by
    intro b b' h
    simp only [w709496] at h
    have hc : w235363 P.τ * w325411 P.τ / w062041 P.τ ≠ 0 :=
      div_ne_zero (mul_ne_zero w807787 w965693) hD0
    refine mul_left_cancel₀ hc ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact h
  have w098827 : (w258430 0 p : L) ≠ 0 := Nat.cast_ne_zero.2 (by unfold w258430; positivity)
  obtain ⟨V, hV⟩ : ∃ V : (Fin 2 → ZMod p) → L,
      V = fun b => (w258430 0 p : L) * w267276 P.e 0 b := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun b : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => w698702 w (V b.1 - V b.2))).bddAbove
  have w896707 : ∀ b b', w698702 w (V b - V b') ≤ B := fun b b' => hB ⟨(b, b'), rfl⟩
  refine ⟨(B : ℝ) + ((w191320 (F := F) w * (-w698702 v (w420111 W)) : ℤ) : ℝ) + 1, ?_⟩
  intro q x g hq hxp hm
  have w190203 : q ≠ 0 := by
    rintro rfl
    have h1 := w573381.1
    rw [← hq] at h1
    simp [w698702] at h1
  have w017274 : algebraMap F L q ≠ 0 := (map_ne_zero _).2 w190203
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hxp
    exact w017274 ((algebraMap L Ω).injective (by rw [← hxp, map_zero]))
  have w035228 : ν (x ^ p) = ((w698702 w (algebraMap F L q) : ℝ) : WithTop ℝ) := by
    rw [hxp, hν _ w017274]
  have w504820 : w698702 w (algebraMap F L q) = w191320 (F := F) w * (-w698702 v (w420111 W)) := by
    rw [w835629 hwv, hq]
  have w880616 : (σ' x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hxp, hσ', AlgEquiv.commutes, div_self]
    exact (map_ne_zero _).2 w017274
  obtain ⟨i, hip, hi⟩ := hω.eq_pow_of_pow_eq_one w880616
  have w507174 : σ' x = algebraMap L Ω w034203 ^ i * x := by rw [hi, div_mul_cancel₀ _ hx0]
  have w144612 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hip
  have w130818 : g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
    rw [← w781373, mul_inv_cancel]
    simp
  have w284352 : (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
    rw [← w781373, inv_mul_cancel]
    simp
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set w452882 := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with w498175
  obtain ⟨t', ht'⟩ : ∃ t' : Matrix (Fin 2) (Fin 2) (ZMod p), t' = !![1, -(i : ZMod p); 0, 1] :=
    ⟨_, rfl⟩
  set Ti := (ModularGroup.T ^ (i : ℤ)).1.map ((↑) : ℤ → ZMod p) with hTi
  have w421401 : Ti * t' = 1 := by
    rw [hTi, ModularGroup.coe_T_zpow, ht']
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have w688041 : ∀ b, b ≠ 0 → G *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    rw [← one_mulVec b, ← w284352, ← mulVec_mulVec, h, mulVec_zero]
  have w515705 : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.w792893
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have w997474 : ∀ a, a ≠ 0 →
      M *ᵥ a = w452882 *ᵥ (t' *ᵥ (G *ᵥ a)) ∨ M *ᵥ a = -(w452882 *ᵥ (t' *ᵥ (G *ᵥ a))) := by
    intro a ha
    obtain ⟨a', ha'⟩ : ∃ a', a' = w452882 *ᵥ (t' *ᵥ (G *ᵥ a)) := ⟨_, rfl⟩
    rw [← ha']
    have w102386 : G *ᵥ a' = t' *ᵥ (G *ᵥ a) := by rw [ha', mulVec_mulVec, w130818, one_mulVec]
    have w292498 : G *ᵥ a = Ti *ᵥ (G *ᵥ a') := by rw [w102386, mulVec_mulVec, w421401, one_mulVec]
    have w916769 : a' ≠ 0 := by
      intro h0
      apply w688041 a ha
      rw [w292498, h0, mulVec_zero, mulVec_zero]
    obtain ⟨β, w971392, hβ⟩ := w445303 0 p (G *ᵥ a) (w688041 a ha)
    obtain ⟨γ, -, hγ⟩ := w445303 0 p (G *ᵥ a') (w688041 a' w916769)
    have w451795 : ∀ τ, (w258430 0 p : ℂ) * w709496 0 p (G *ᵥ a') τ =
        (w258430 0 p : ℂ) * w709496 0 p (G *ᵥ a) (ModularGroup.T ^ (i : ℤ) • τ) := by
      intro τ
      have h := w144036 0 p (ModularGroup.T ^ (i : ℤ)) (G *ᵥ a') τ
      rw [← hTi, ← w292498] at h
      rw [h]
    have hβ' := w375648 i hβ hγ w451795
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℕ → w012249 p, β₀ = fun j => ⟨β j, w971392 j⟩ := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℕ → w012249 p, β₁ = fun j => β₀ j * w586492 ^ (i * j) :=
      ⟨_, rfl⟩
    have w183792 : w899367 p p (fun τ => (w258430 0 p : ℂ) * w709496 0 p (G *ᵥ a) τ)
        (fun j => (β₀ j : ℂ)) := by
      rw [hβ₀]
      exact hβ
    have w792779 : w899367 p p (fun τ => (w258430 0 p : ℂ) * w709496 0 p (G *ᵥ a') τ)
        (fun j => (β₁ j : ℂ)) := by
      have e : (fun j => (β₁ j : ℂ)) =
          fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (i * n) := by
        funext j
        rw [hβ₁, hβ₀, hg0]
        simp
      rw [e]
      exact hβ'
    obtain ⟨D₀, w341762⟩ := hm 0 a β₀ ha w183792
    obtain ⟨D₁, w731726⟩ := hm 0 a' β₁ w916769 w792779
    have hE := w341762 (max D₀ D₁) (le_max_left _ _)
    have w745764 := w731726 (max D₀ D₁) (le_max_right _ _)
    obtain ⟨S, hS⟩ : ∃ S : Ω,
        S = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₀ j)) * x ^ j := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S' : Ω,
        S' = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₁ j)) * x ^ j := ⟨_, rfl⟩
    rw [← hS] at hE
    rw [← hS'] at w745764
    have w413779 : σ' S = S' := by
      rw [hS, hS', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hσ', w722074, w507174]
      simp only [hβ₁, map_mul, map_pow, ← w901455]
      ring
    have w454221 : σ' (algebraMap L Ω ((w258430 0 p : L) * w267276 P.e 0 a) * x ^ p -
        S) = algebraMap L Ω (V (M *ᵥ a)) * x ^ p - S' := by
      rw [map_sub, w413779, map_mul, map_pow, hσ', w507174, map_mul, map_natCast,
        w157339 hM, mul_pow, ← pow_mul, mul_comm i p, pow_mul,
        hω.pow_eq_one, one_pow, one_mul, hV]
    have e : σ' (algebraMap L Ω ((w258430 0 p : L) * w267276 P.e 0 a) * x ^ p -
        S) - (algebraMap L Ω ((w258430 0 p : L) * w267276 P.e 0 a') * x ^ p - S') =
        algebraMap L Ω (V (M *ᵥ a) - V a') * x ^ p := by
      rw [w454221, hV]
      simp only [map_sub]
      ring
    have w159613 := AddValuation.map_sub ν
      (σ' (algebraMap L Ω ((w258430 0 p : L) * w267276 P.e 0 a) * x ^ p - S))
      (algebraMap L Ω ((w258430 0 p : L) * w267276 P.e 0 a') * x ^ p - S')
    rw [w312890, e] at w159613
    have hdiff := le_trans (le_min hE w745764) w159613
    have hd : V (M *ᵥ a) - V a' = 0 := by
      by_contra hd
      rw [AddValuation.map_mul, hν _ hd, w035228, w504820, ← WithTop.coe_add, WithTop.coe_le_coe] at hdiff
      have h2 : ((w698702 w (V (M *ᵥ a) - V a') : ℤ) : ℝ) ≤ B := by exact_mod_cast w896707 (M *ᵥ a) a'
      push_cast at hdiff
      linarith
    have hV0 : w267276 P.e 0 (M *ᵥ a) = w267276 P.e 0 a' := by
      simp only [hV, sub_eq_zero] at hd
      exact mul_left_cancel₀ w098827 hd
    have hw := congrArg ι hV0
    rw [w667558 hΔ P 0 (w515705 a ha), w667558 hΔ P 0 w916769] at hw
    by_contra w713276
    push Not at w713276
    exact (w328628 p (M *ᵥ a) a' (w515705 a ha) w916769 w713276.1 w713276.2).1 P.τ (hX _ _ hw)
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    Finset.card_le_two.trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := w149453 p {1, -1} M (w452882 * t' * G) (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    · rcases w997474 a ha with h | h
      · exact ⟨1, by simp, by rw [h, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩
      · exact ⟨-1, by simp, by rw [h, neg_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩)
  have w073541 : G⁻¹ = w452882 := Matrix.inv_eq_left_inv w284352
  have hx' : σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ),
      Subring.subset_closure rfl⟩) ^ (-(-(i : ZMod p))).val * x := by
    rw [neg_neg, w144612, w507174, w901455, hg0]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl
  · exact ⟨1, -(i : ZMod p), Or.inl rfl, hx', by rw [hMU, one_mul, one_smul, w073541, ht']⟩
  · exact ⟨-1, -(i : ZMod p), Or.inr rfl, hx', by
      rw [hMU, neg_one_mul, neg_one_smul, w073541, ht']⟩

end w387988
