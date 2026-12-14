module
public import P.M46375
public import P.M29267
public import P.M31266
public import P.M77491
public import P.M37687
public import P.M76402

@[expose] public section

namespace w387988

open Matrix
open scoped MatrixGroups

namespace w853692

open w351061 UpperHalfPlane CongruenceSubgroup
open w387988.w516882 w387988.w516882.v502029
open scoped ModularForm

section Twist

variable {p : ℕ} [Fact p.Prime]

open Classical in
private def v224228 (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

open Classical in
private lemma w414888 (t : ZMod p) (a b : Fin 2 → ZMod p) :
    v224228 t (a + b) = v224228 t a + v224228 t b := by
  funext i
  fin_cases i <;> simp [v224228, mul_add]

open Classical in
private lemma w621189 (t : ZMod p) (a : Fin 2 → ZMod p) : v224228 t (-a) = -v224228 t a := by
  funext i
  fin_cases i <;> simp [v224228]

open Classical in
private def w757751 (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := v224228 t
  invFun := v224228 t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [v224228, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [v224228, mul_inv_cancel_left₀ ht]

open Classical in
private lemma w781534 :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp,
    Nat.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp p (by omega)

open Classical in
private lemma w755088 (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p :=
    w781534
  have w462571 : σ (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one w462571
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · intro h0
    have w802658 : i = 0 := by
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.eq_zero_of_dvd_of_lt h0 hi
    subst w802658
    have : σ (ZMod.stdAddChar (1 : ZMod p)) = σ 1 := by rw [← hi', pow_zero, map_one]
    have h1 := σ.injective this
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hp1 : p ∣ 1 := this.1 h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp1)
  · rw [← hi', ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

open Classical in
private lemma w234379 (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

open Classical in
private lemma w058781 (w272167 : v287046) (w731638 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * w731638 a τ = w369712 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (w731638 a)).coeff m) = (qExpansion p (w731638 ![a 0, t * a 1])).coeff m)
    (w120277 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (w199096 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * w120277 a τ = w369712 5 a τ)
    (w377287 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (w120277 a)).coeff m) = (qExpansion p (w120277 ![a 0, t * a 1])).coeff m)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0)
    (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : w556194 c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (w911673 : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * w731638 b τ) =
        μ ^ 3 * w731638 (v224228 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ b, σ (μ ^ 5 * w120277 b τ) =
        μ ^ 5 * w120277 (v224228 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) → ℕ := Sum.elim (fun _ => 3) fun _ => 5
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => w731638 a
    | .inr a => w120277 a
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p)) :=
    Equiv.sumCongr (w757751 t ht) (w757751 t ht)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := w272167 p _ wt G σ u hp1 (by rintro (a | a) <;> rfl) (by
    rintro (a | a) γ
    · refine Submodule.subset_span
        ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact w272732 3 w731638 hg3 a γ
    · refine Submodule.subset_span
        ⟨.inr (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact w272732 5 w120277 w199096 a γ) (by
    rintro (a | a) m
    · exact hc3 σ t hζ a m
    · exact w377287 σ t hζ a m) c₄ c₆ τ τ μ μ hM (by rw [h4, w911673]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (w272732 3 w731638 hg3 (v224228 t b) γ))
  · exact (hγ (.inr b)).trans
      (congrArg (fun f => μ ^ 5 * f τ) (w272732 5 w120277 w199096 (v224228 t b) γ))

open Classical in
private lemma w462154 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
    (w731638 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * w731638 a τ = w369712 3 a τ)
    (w120277 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (w199096 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * w120277 a τ = w369712 5 a τ) (a : Fin 2 → ZMod p)
    (hz : w030968 τ μ a ∉ (v973028.w322484 τ μ hμ).lattice)
    (hd : (v973028.w322484 τ μ hμ).derivWeierstrassP (w030968 τ μ a) ≠ 0) :
    (v973028.w322484 τ μ hμ).weierstrassP (w030968 τ μ a) * (μ ^ 3 * w731638 (-a) τ) =
      -(p : ℂ) ^ 2 * (μ ^ 5 * w120277 (-a) τ) ∧ μ ^ 3 * w731638 (-a) τ ≠ 0 := by
  set L := v973028.w322484 τ μ hμ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : ∀ (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k),
      (∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = w369712 k a τ) →
      L.sumInvPow (w030968 τ μ a) k = (μ * p * Complex.I) ^ k * g (-a) τ := by
    intro k g hg
    rw [w030968, v973028.w508824]
    change (μ * p / (2 * Real.pi)) ^ k * w369712 k (-a) τ = _
    rw [← hg, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hrel := v973028.w096293 L _ hz hd
  have w578794 : L.sumInvPow (w030968 τ μ a) 3 ≠ 0 := by
    intro h0
    apply hd
    rw [v973028.w409927, h0, mul_zero]
  have w568827 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have w164031 : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_succ, pow_add, Complex.I_sq]
    ring
  rw [hS 3 w731638 hg3, hS 5 w120277 w199096] at hrel
  rw [hS 3 w731638 hg3] at w578794
  simp only [mul_pow, w568827, w164031] at hrel w578794
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 3 hp))
    linear_combination hrel
  · intro h0
    apply w578794
    linear_combination (-(p : ℂ) ^ 3 * Complex.I) * h0

end Twist

open Classical in
private lemma w278680 {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

open Classical in
private lemma w408175 {K : Type*} [Field K] {W : WeierstrassCurve K}
    (P Q : W.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hxy =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' hxy' =>
      have hx : x = x' := h
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        subst hy
        rfl

open Classical in
private theorem w245968 (w272167 : v287046) (w863199 : w334250)
    (w468564 : w113605) (w109318 : w293809) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ)
    (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (hM : w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ) :
    ∃ (e : (Fin 2 → ZMod p) →+ w316265 W) (ζ : AlgebraicClosure F),
      w900482 W p e ∧ ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p)
        (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
          ∀ a, w465311 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  have hμ : μ ≠ 0 := hM.1
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have w739633 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left w739633
  obtain ⟨w731638, hg3, hc3⟩ := w863199 p 3 le_rfl
  obtain ⟨w120277, w199096, w377287⟩ := w863199 p 5 (by norm_num)
  set w905775 := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set w550517 := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine v651840.w310009 ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := w755088 (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, w278978⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let w595539 : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := v973028.w322484 τ μ hμ
  have hL : w266749 (W.baseChange ℂ) L := by
    constructor
    · rw [v973028.w617696]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = w905775 / 12
      rw [hM.2.1]
    · rw [v973028.w402144]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = w550517 / 216
      rw [hM.2.2]
  obtain ⟨φ, w398641, w441061, hx⟩ := w468564 (W.baseChange ℂ) L hL
  set ψ := w324497 (p := p) τ μ hμ φ w441061
  have w366857 := w279666 (p := p) τ μ hμ φ w441061
  obtain ⟨e', w681963, -⟩ := w109318 F W p hΔ hp3
  set w494994 := WeierstrassCurve.Affine.Point.map (W' := W) w595539
  have w088467 : Function.Injective w494994 := WeierstrassCurve.Affine.Point.map_injective w595539
  have hrange : ∀ b, ∃ a, ψ a = w494994 (e' b) := fun b => AddMonoidHom.mem_range.1
    (w264975 τ μ hμ φ w398641 w441061 _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M w618186 using hrange
  have w134602 : ∀ b c, M (b + c) = M b + M c := fun b c =>
    w366857 (by rw [map_add, w618186, w618186, w618186, map_add, map_add])
  have w483325 : Function.Injective M := fun b c h => w681963.1 (w088467 (by rw [← w618186, ← w618186, h]))
  let w588913 : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M w134602
  have hMb : Function.Bijective w588913 := ⟨w483325, Finite.injective_iff_surjective.1 w483325⟩
  let w706401 := AddEquiv.ofBijective w588913 hMb
  let e : (Fin 2 → ZMod p) →+ w316265 W := e'.comp w706401.symm.toAddMonoidHom
  have w626662 : ∀ a, w494994 (e a) = ψ a := by
    intro a
    change w494994 (e' (w706401.symm a)) = ψ a
    rw [← w618186]
    congr 1
    exact w706401.apply_symm_apply a
  have he : w900482 W p e := by
    refine ⟨w681963.1.comp w706401.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := w681963.2 T hT
    exact ⟨w706401 b, by change e' (w706401.symm (w706401 b)) = e' b; rw [w706401.symm_apply_apply]⟩
  have w774950 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h =>
    ha (w366857 (h.trans (map_zero ψ).symm))
  have w811480 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → w030968 τ μ a ∉ L.lattice := fun a ha h =>
    ha ((w399570 τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (w030968 τ μ a) ≠ 0 := by
    intro a ha h0
    have w320510 := w052536 _ L hL φ w441061 hx _ (w811480 a ha) h0
    apply ha (h2 a (w366857 _))
    rw [map_add, map_zero]
    change φ (w030968 τ μ a) + φ (w030968 τ μ a) = 0
    rw [← map_add, ← two_mul, w441061]
    exact w320510
  have w571236 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (w030968 τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (w811480 a ha)
  refine ⟨e, ζ, he, w278978, fun σ => ?_⟩
  obtain ⟨σ', hσ'⟩ := v651840.w564603 ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, w773971⟩ := w755088 (p := p) σ'
  obtain ⟨γ, h3, h5⟩ := w058781 w272167 w731638 hg3 hc3 w120277 w199096 w377287 σ' t ht w773971 w905775 w550517 τ μ hM
    (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => v224228 t a ᵥ* G.1) fun a b => by rw [w414888, Matrix.add_vecMul]
  have w908940 : Function.Injective A := fun a b h =>
    (w757751 t ht).injective (v146419 G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, w494994 (w465311 W σ P) =
      WeierstrassCurve.Affine.Point.map (W' := W) σA (w494994 P) := by
    intro P
    have hc : w595539.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp w595539 := by
      ext y
      exact (hσ' y).symm
    simp only [w465311, w494994, WeierstrassCurve.Affine.Point.map_map, hc]
  have w997474 : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (w908940 (h.trans (map_zero A).symm))
    apply w408175
    · exact fun h =>
        w774950 a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact w774950 _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [w278680 σA _ (w774950 a ha), w571236 a ha, w571236 _ hAa]
    obtain ⟨r1, -⟩ := w462154 τ μ hμ w731638 hg3 w120277 w199096 a (w811480 a ha) (hd a ha)
    obtain ⟨r2, w570428⟩ := w462154 τ μ hμ w731638 hg3 w120277 w199096 (A a) (w811480 _ hAa) (hd _ hAa)
    have hnA : v224228 t (-a) ᵥ* G.1 = -A a := by
      rw [w621189, Matrix.neg_vecMul]
      rfl
    have w694113 : σ' (μ ^ 3 * w731638 (-a) τ) = μ ^ 3 * w731638 (-A a) τ := by rw [h3, hnA]
    have w574061 : σ' (μ ^ 5 * w120277 (-a) τ) = μ ^ 5 * w120277 (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (w030968 τ μ a)) =
        L.weierstrassP (w030968 τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, w694113, map_mul, map_neg, map_pow, map_natCast, w574061] at this
      exact mul_right_cancel₀ w570428 (this.trans r2.symm)
    change σ' (L.weierstrassP (w030968 τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (w030968 τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have w077230 : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', w278978, w773971, map_pow, w278978, w234379])
  rcases w399959 ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A)
      (w366857.comp w908940) h2 w997474 with hpos | hneg
  · refine ⟨t, G, w077230, fun a => w088467 ?_⟩
    rw [hcomm, w626662, w626662]
    exact hpos a
  · refine ⟨t, -G, w077230, fun a => w088467 ?_⟩
    rw [hcomm, w626662, w626662]
    refine (hneg a).trans ?_
    change -ψ (A a) = ψ (v224228 t a ᵥ* (-G).1)
    rw [← map_neg]
    congr 1
    change -(v224228 t a ᵥ* G.1) = v224228 t a ᵥ* (-G).1
    rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]

end w853692

open Classical in
theorem w120199 (w468564 : w113605) (w109318 : w293809)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p) :
    ∃ (e : (Fin 2 → ZMod p) →+ w316265 W) (ζ : AlgebraicClosure F),
      w900482 W p e ∧ IsPrimitiveRoot ζ p ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
        σ ζ = ζ ^ t.val ∧ ∀ a, w465311 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  let := φ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have h0 : ι (algebraMap F _ (1728 * W.Δ)) = 0 := by
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    have h1 : (1728 : F) * W.Δ = 0 := (map_eq_zero _).1 ((map_eq_zero ι).1 h0)
    exact hΔ ((mul_eq_zero.1 h1).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, w423415, -⟩ := w532868 _ _ hc
  obtain ⟨e, ζ, he, hζ, hσ⟩ := w853692.w245968 w317922 w348286
    w468564 w109318 F W p ι τ μ hΔ hp w423415
  refine ⟨e, ζ, he, IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective, hσ⟩
  rw [hζ]
  exact w853692.w781534

end w387988
