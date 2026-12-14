module
public import P.M31420
public import P.M77491
public import P.M37687
public import P.M44519
public import P.M76402

@[expose] public section

namespace w387988.w516882

open w351061 UpperHalfPlane Matrix CongruenceSubgroup
open _root_.w387988.w516882.v502029
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def v224228 (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

lemma w414888 (t : ZMod p) (a b : Fin 2 → ZMod p) : v224228 t (a + b) = v224228 t a + v224228 t b := by
  funext i
  fin_cases i <;> simp [v224228, mul_add]

lemma w621189 (t : ZMod p) (a : Fin 2 → ZMod p) : v224228 t (-a) = -v224228 t a := by
  funext i
  fin_cases i <;> simp [v224228]

def w757751 (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := v224228 t
  invFun := v224228 t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [v224228, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [v224228, mul_inv_cancel_left₀ ht]

lemma w755088 (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hζ : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
    have := ZMod.stdAddChar_coe (N := p) 1
    simpa using this
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
    rw [hζ]
    exact Complex.isPrimitiveRoot_exp p hp0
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

lemma w234379 (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

lemma w274706 (hMod : w308295) (n s k : ℕ) (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p) (hT : w629690 p n s k)
    (hκ : w787283 n κ) (hρ : w106290 ρ) (w400292 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (w826614 : ∀ x, ⇑(w400292 x) = fun τ => w349535 κ s τ x) (x : Fin 3 → ZMod p) (γ : SL(2, ℤ)) :
    (w400292 x : ℍ → ℂ) ∣[(k : ℤ)] γ = ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (x i) (y i)) • (w400292 y : ℍ → ℂ) := by
  funext τ
  rw [w826614, (hMod p n s k κ ρ hp hT hκ hρ).1 γ τ x, w849359, Finset.sum_apply]
  simp [w826614]

lemma w293415 (hMod : w308295) (n s k : ℕ) (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p) (hT : w629690 p n s k)
    (hκ : w787283 n κ) (hρ : w106290 ρ) (w400292 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (w826614 : ∀ x, ⇑(w400292 x) = fun τ => w349535 κ s τ x) (x : Fin 3 → ZMod p) (γ : SL(2, ℤ)) (τ : ℍ)
    (μ : ℂ) :
    μ ^ k * ((w400292 x : ℍ → ℂ) ∣[(k : ℤ)] γ) τ = w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun y => μ ^ k * w400292 y τ) x := by
  rw [w274706 hMod n s k κ ρ hp hT hκ hρ w400292 w826614 x γ, w849359, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma w529444 (w272167 : v287046) (k : ℕ) (w731638 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * w731638 a τ = w369712 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (w731638 a)).coeff m) = (qExpansion p (w731638 ![a 0, t * a 1])).coeff m)
    (w120277 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (w199096 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * w120277 a τ = w369712 5 a τ)
    (w377287 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (w120277 a)).coeff m) = (qExpansion p (w120277 ![a 0, t * a 1])).coeff m)
    (w400292 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (w970007 : ∀ x (γ : SL(2, ℤ)), (w400292 x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (w400292 y : ℍ → ℂ)))
    (w478185 : ∀ x m, ∃ c : ℤ, (qExpansion p (w400292 x)).coeff m = c)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0) (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : w556194 c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (w911673 : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * w731638 b τ) =
        μ ^ 3 * w731638 (v224228 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      (∀ b, σ (μ ^ 5 * w120277 b τ) =
        μ ^ 5 * w120277 (v224228 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ x, σ (μ ^ k * w400292 x τ) = μ ^ k * ((w400292 x : ℍ → ℂ) ∣[(k : ℤ)] γ) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) ⊕ (Fin 3 → ZMod p) → ℕ :=
    Sum.elim (fun _ => 3) (Sum.elim (fun _ => 5) fun _ => k)
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => w731638 a
    | .inr (.inl a) => w120277 a
    | .inr (.inr x) => w400292 x
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) ⊕ (Fin 3 → ZMod p)) :=
    Equiv.sumCongr (w757751 t ht) (Equiv.sumCongr (w757751 t ht) (Equiv.refl _))
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := w272167 p _ wt G σ u hp1 (by rintro (a | a | x) <;> rfl) (by
    rintro (a | a | x) γ
    · refine Submodule.subset_span ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1),
        rfl, ?_⟩
      exact w272732 3 w731638 hg3 a γ
    · refine Submodule.subset_span ⟨.inr (.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)),
        rfl, ?_⟩
      exact w272732 5 w120277 w199096 a γ
    · refine Submodule.span_mono ?_ (w970007 x γ)
      rintro _ ⟨y, rfl⟩
      exact ⟨.inr (.inr y), rfl, rfl⟩) (by
    rintro (a | a | x) m
    · exact hc3 σ t hζ a m
    · exact w377287 σ t hζ a m
    · obtain ⟨c, hc⟩ := w478185 x m
      change σ ((qExpansion p (w400292 x)).coeff m) = (qExpansion p (w400292 x)).coeff m
      rw [hc, map_intCast]) c₄ c₆ τ τ μ μ hM (by rw [h4, w911673]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_, fun x => hγ (.inr (.inr x))⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (w272732 3 w731638 hg3 (v224228 t b) γ))
  · exact (hγ (.inr (.inl b))).trans
      (congrArg (fun f => μ ^ 5 * f τ) (w272732 5 w120277 w199096 (v224228 t b) γ))

lemma w462154 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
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

lemma w278680 {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

lemma w408175 {K : Type*} [Field K] {W : WeierstrassCurve K} (P Q : W.toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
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

end w387988.w516882

namespace w387988

open w516882 w516882.v502029 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

theorem w277260 : w516882 := by
  intro w272167 w863199 w241762 w468564 w109318 F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hκ hρ hM
  have hμ : μ ≠ 0 := hM.1
  have hp3 : 3 ≤ p := by omega
  have w996627 : Even k := by
    rcases hT.2.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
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
  choose w400292 w826614 w478185 using fun x => w799186.w045362 w241762 p n s k κ ρ hp hT hκ hρ x
  have w970007 : ∀ x (γ : SL(2, ℤ)), (w400292 x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (w400292 y : ℍ → ℂ)) := by
    intro x γ
    rw [w274706 w241762 n s k κ ρ hp hT hκ hρ w400292 w826614 x γ]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  set w905775 := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set w550517 := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hf : ∀ x, μ ^ k * w400292 x τ ∈ Set.range ι := by
    intro x
    refine v651840.w310009 ι _ (Set.range fun g : SL(2, ZMod p) =>
      w849359 ρ g (fun y => μ ^ k * w400292 y τ) x) (Set.finite_range _) fun σ hσ => ?_
    obtain ⟨t, ht, hζ⟩ := w755088 (p := p) σ
    obtain ⟨γ, -, -, hγ⟩ := w529444 w272167 k w731638 hg3 hc3 w120277 w199096 w377287 w400292 w970007 w478185 σ t ht hζ w905775 w550517 τ μ hM
      (hσ _) (hσ _)
    exact ⟨_, (w293415 w241762 n s k κ ρ hp hT hκ hρ w400292 w826614 x γ τ μ).symm.trans (hγ x).symm⟩
  choose f w876090 using hf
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
  have w774950 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h => ha (w366857 (h.trans (map_zero ψ).symm))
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
  refine ⟨e, f, ζ, he, fun x => by rw [w876090, w826614], w278978, fun σ => ?_⟩
  obtain ⟨σ', hσ'⟩ := v651840.w564603 ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, w773971⟩ := w755088 (p := p) σ'
  obtain ⟨γ, h3, h5, hθ⟩ := w529444 w272167 k w731638 hg3 hc3 w120277 w199096 w377287 w400292 w970007 w478185 σ' t ht w773971 w905775 w550517 τ μ
    hM (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ with hG
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => v224228 t a ᵥ* G.1) fun a b => by rw [w414888, Matrix.add_vecMul]
  have w908940 : Function.Injective A := fun a b h =>
    (w757751 t ht).injective (v146419 G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, w494994 (w465311 W σ P) = WeierstrassCurve.Affine.Point.map (W' := W) σA (w494994 P) := by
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
    · exact fun h => w774950 a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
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
    have key : σ' (L.weierstrassP (w030968 τ μ a)) = L.weierstrassP (w030968 τ μ (A a)) := by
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
  have w990265 : (fun y => ι (f y)) = fun y => μ ^ k * w400292 y τ := funext w876090
  rcases w399959 ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A) (w366857.comp w908940) h2
      w997474 with hpos | hneg
  · refine ⟨t, G, w077230, fun a => w088467 ?_, fun x => ?_⟩
    · rw [hcomm, w626662, w626662]
      exact hpos a
    · rw [← hσ', w876090, hθ x, w990265, w293415 w241762 n s k κ ρ hp hT hκ hρ w400292 w826614 x γ τ μ]
  · have w675976 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-γ) = -G := by
      ext i j
      simp [hG]
    refine ⟨t, -G, w077230, fun a => w088467 ?_, fun x => ?_⟩
    · rw [hcomm, w626662, w626662]
      refine (hneg a).trans ?_
      change -ψ (A a) = ψ (v224228 t a ᵥ* (-G).1)
      rw [← map_neg]
      congr 1
      change -(v224228 t a ᵥ* G.1) = v224228 t a ᵥ* (-G).1
      rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]
    · rw [← hσ', w876090, hθ x, ← w896547 _ k w996627 γ, w990265,
        w293415 w241762 n s k κ ρ hp hT hκ hρ w400292 w826614 x (-γ) τ μ, w675976]

end w387988
