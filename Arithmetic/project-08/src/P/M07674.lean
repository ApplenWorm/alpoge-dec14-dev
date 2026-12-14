module
public import P.M87500
public import P.M75244

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane Matrix CongruenceSubgroup
open w516882 w516882.v502029
open scoped MatrixGroups ModularForm Classical

theorem w424082 : w878367 := by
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
  set L := v973028.w322484 τ μ hμ with w842274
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
  have w310887 : ∀ L' : PeriodPair, L'.ω₁ = 2 * π / μ * τ → L'.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) =
        L'.weierstrassP (w734033 L' p a) - ι (algebraMap F (AlgebraicClosure F) W.b₂) / 12 := by
    intro L' h1 h2 a ha
    have w257914 : L' = L := by
      obtain ⟨w247127, w187560, hi⟩ := L'
      simp only at h1 h2
      subst h1 h2
      rw [w842274, v973028.w322484, PeriodPair.mk.injEq]
      constructor <;> ring
    have w284325 : e a ≠ 0 := fun h => ha (he.1 (h.trans (map_zero e).symm))
    have h3 := w278680 w595539 (e a) w284325
    have h4 : w734033 L p a = w030968 τ μ a := by
      rw [w734033, w030968, w842274, v973028.w322484]
      ring
    rw [w257914, h4]
    change w595539 ((e a).xRep 0) = _
    rw [← h3, w626662, w571236 a ha]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    rfl
  refine ⟨e, f, ζ, he, fun x => by rw [w876090, w826614], w278978, fun σ => ?_, w310887⟩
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
