module
public import P.M50496

public section

namespace w387988.w875162.w947916

open w351061 Module NumberField

namespace w988714

lemma w895780 {K : Type} [Field K] (f : K →+* ℂ) (c₄ c₆ : K) :
    (w923474 c₄ c₆).map f = w923474 (f c₄) (f c₆) := by
  simp [w923474, WeierstrassCurve.map, map_ofNat f 27, map_ofNat f 54]

lemma w340372 {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (W : WeierstrassCurve K)
    (W' : WeierstrassCurve ℂ) (hW : W.map f = W') {x y : K} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (f x) (f y)) (n : ℕ)
    (hn : n • (.some _ _ h' : W'.toAffine.Point) = 0) :
    n • (.some x y h : W.toAffine.Point) = 0 := by
  subst hW
  let := f.toAlgebra
  have e :=
    map_nsmul (WeierstrassCurve.Affine.Point.map (W' := W) (F := K) (Algebra.ofId K ℂ)) n
      (WeierstrassCurve.Affine.Point.some x y h : (W.baseChange K).toAffine.Point)
  exact WeierstrassCurve.Affine.Point.map_injective (W' := W) (F := K) (Algebra.ofId K ℂ)
    (e.trans hn)

lemma w563893 {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (c₄ c₆ x y : K)
    (C₄ C₆ X Y : ℂ) (h₄ : f c₄ = C₄) (h₆ : f c₆ = C₆) (hx : f x = X) (hy : f y = Y) (n : ℕ)
    (hC : ∃ h, n • (.some X Y h : (w923474 C₄ C₆).toAffine.Point) = 0) :
    ∃ h : (w923474 c₄ c₆).toAffine.Nonsingular x y,
      n • (.some x y h : (w923474 c₄ c₆).toAffine.Point) = 0 := by
  subst h₄ h₆ hx hy
  obtain ⟨h', hn⟩ := hC
  have h : (w923474 c₄ c₆).toAffine.Nonsingular x y := by
    rw [← WeierstrassCurve.Affine.map_nonsingular (W := (w923474 c₄ c₆).toAffine) f.injective]
    rwa [WeierstrassCurve.Affine.map, w895780]
  exact ⟨h, w340372 f _ _ (w895780 f c₄ c₆) h h' n hn⟩

lemma w699737 {p : ℕ} [NeZero p] (Λ : PeriodPair) (h : Fin 2 → ZMod 2)
    (a : Fin 2 → ZMod p) : ((2 * p : ℕ) : ℂ) * w734033 Λ h a ∈ Λ.lattice := by
  rw [PeriodPair.mem_lattice]
  refine ⟨p * (h 0).val + 2 * (a 0).val, p * (h 1).val + 2 * (a 1).val, ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [w734033, w030968]
  push_cast
  field_simp
  ring

end w988714

open w988714 in
theorem w583359 : w988714 := by
  intro hW p _ L _ j Λ A _ hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hdisc, -, ⟨u, v, hu, w573381⟩, x, y, hxy, -⟩ := hL
  let S : Set v864631 :=
    Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => x q.1 q.2) ∪
      Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => y q.1 q.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let M : IntermediateField ℚ v864631 := L ⊔ IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  have : NumberField M := ⟨⟩
  have w944725 : L ≤ M := le_sup_left
  have hSM : ∀ z ∈ S, z ∈ M := fun z hz => le_sup_right (a := L) (IntermediateField.subset_adjoin ℚ S hz)
  let f : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hf : ∀ z : M, f z = ((z : v864631) : ℂ) := fun _ => rfl
  let c₄ : M := IntermediateField.inclusion w944725 u / 108
  let c₆ : M := IntermediateField.inclusion w944725 v / 216
  have h₄ : f c₄ = Λ.g₂ / 108 := by
    simp only [c₄, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 108) hu
  have h₆ : f c₆ = Λ.g₃ / 216 := by
    simp only [c₆, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 216) w573381
  refine ⟨M, inferInstance, c₄, c₆, w944725, h₄, h₆, fun h a hz => ?_⟩
  let xM : M := ⟨x h a, hSM _ (Or.inl ⟨(h, a), rfl⟩)⟩
  let w220987 : M := ⟨y h a, hSM _ (Or.inr ⟨(h, a), rfl⟩)⟩ / 2
  have hx : f xM = Λ.weierstrassP (w734033 Λ h a) := (hxy h a).1
  have hy : f w220987 = Λ.derivWeierstrassP (w734033 Λ h a) / 2 := by
    simp only [w220987, map_div₀, map_ofNat]
    exact congrArg (· / 2) (hxy h a).2
  have w331450 : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 := by rw [hdisc]; norm_num
  obtain ⟨hP, hn⟩ := w563893 f c₄ c₆ xM w220987 _ _ _ _ h₄ h₆ hx hy (2 * p)
    (hW Λ _ (2 * p) w331450 hz (w699737 Λ h a))
  exact ⟨xM, w220987, hP, hx, hy, hn⟩

end w387988.w875162.w947916
