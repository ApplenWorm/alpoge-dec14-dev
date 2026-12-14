module
public import P.M78551
public import P.M30465
public import P.M02546
public import P.M53456
public import P.M43155
public import P.M29212

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private abbrev w203432 (p : ℕ) : Type :=
  {x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) // x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2}

private instance (p : ℕ) [Fact (1 < p)] : Fintype (w203432 p) := Subtype.fintype _

private instance (p : ℕ) : DecidableEq (w203432 p) := Subtype.instDecidableEq

private lemma w137344 (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma w311518 (p : ℕ) : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma w603146 (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)).mulVec) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← w137344, inv_mul_cancel, w311518,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'

private def w101535 (p : ℕ) (g : SL(2, ℤ)) (x : w203432 p) : w203432 p :=
  ⟨((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2), by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    have hi := w603146 p g
    refine ⟨fun h => h₁ (hi (h.trans (Matrix.mulVec_zero _).symm)),
      fun h => h₂ (hi (h.trans (Matrix.mulVec_zero _).symm)), fun h => h₃ (hi h),
      fun h => h₄ (hi (by rw [Matrix.mulVec_neg]; exact h))⟩⟩

private instance w867089 (p : ℕ) : MulAction SL(2, ℤ) (w203432 p) where
  smul := w101535 p
  one_smul x := by
    change w101535 p 1 x = x
    apply Subtype.ext
    simp only [w101535, w311518, Matrix.one_mulVec]
  mul_smul g h x := by
    change w101535 p (g * h) x = w101535 p g (w101535 p h x)
    apply Subtype.ext
    simp only [w101535, w137344, Matrix.mulVec_mulVec]

private lemma w178102 (p : ℕ) (g : SL(2, ℤ)) (x : w203432 p) :
    (g • x).1 = ((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1,
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2) := rfl

private lemma w458072 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    w579167 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b)
      (g • τ) = w579167 p a b τ := by
  have hΔ := (w392639 g τ).2.2
  have hF : w071800 g τ ≠ 0 := by
    intro h
    have := w803799 (g • τ)
    rw [hΔ, h] at this
    simp at this
  have hD := w803799 τ
  simp only [w579167, w556463, hΔ]
  field_simp

private lemma w999312 (p : ℕ) [Fact (1 < p)] (x : w203432 p) (τ : ℍ) :
    (p : ℂ) ^ 24 * w579167 p x.1.1 x.1.2 τ ≠ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (w571196 p).ne_zero
  refine mul_ne_zero (pow_ne_zero _ hp) (div_ne_zero (pow_ne_zero _ ?_)
    (pow_ne_zero _ (w803799 τ)))
  exact sub_ne_zero.2 (w475658 p _ _ h₁ h₂ h₃ h₄ τ)

private lemma w774143 (P : Polynomial ℂ) (h : ∀ z, P.eval z ≠ 0) (z : ℂ) :
    P.eval z = P.coeff 0 := by
  have hd : P.degree ≤ 0 := by
    by_contra hd
    obtain ⟨w, hw⟩ := Complex.exists_root (lt_of_not_ge hd)
    exact h w hw
  rw [Polynomial.eq_C_of_degree_le_zero hd]
  simp

private lemma w535027 {ι : Type} [Fintype ι] (A : Subring ℂ)
    (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (f (e a) τ)) = MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (w949631 τ)) H)
    (w513829 : ∀ z : ℂ, ∃ τ : ℍ, w949631 τ = z) (w713276 : ∀ y τ, f y τ ≠ 0) (y : ι) :
    ∃ c : ℂ, ∀ τ, ∏ e ∈ E, f (e y) τ = c := by
  classical
  let v : Option ι → ℂ := fun i => if i = some y then 1 else 0
  let P : Polynomial ℂ := MvPolynomial.eval₂ (Polynomial.mapRingHom A.subtype)
    (fun i => Polynomial.C (v i)) H
  have hP : ∀ τ, ∏ e ∈ E, -f (e y) τ = P.eval (w949631 τ) := by
    intro τ
    have h := congrArg (MvPolynomial.eval v) (hH τ)
    rw [map_prod, MvPolynomial.eval_map] at h
    have hL : ∀ e : Equiv.Perm ι, MvPolynomial.eval v (MvPolynomial.X none -
        ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) = -f (e y) τ := by
      intro e
      simp [v, Finset.sum_ite_eq']
    rw [Finset.prod_congr rfl (fun e _ => hL e)] at h
    rw [h, Polynomial.eval, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext q <;> simp
    · ext i
      simp
  have w407867 : ∀ z, P.eval z ≠ 0 := by
    intro z
    obtain ⟨τ, rfl⟩ := w513829 z
    rw [← hP τ, Finset.prod_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.2 fun e _ => w713276 (e y) τ)
  refine ⟨(-1) ^ E.card * P.coeff 0, fun τ => ?_⟩
  rw [← w774143 P w407867 (w949631 τ), ← hP τ, Finset.prod_neg, ← mul_assoc, ← mul_pow]
  simp

private lemma w103490 {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι))
    (c : ι → ℂ) (hc : ∀ y τ, ∏ e ∈ E, f (e y) τ = c y) (τ : ℍ) :
    (∏ y, f y τ) ^ E.card = ∏ y, c y := by
  rw [← Finset.prod_const, ← Finset.prod_congr rfl (fun e _ => Equiv.prod_comp e (f · τ)),
    Finset.prod_comm]
  exact Finset.prod_congr rfl fun y _ => hc y τ

private lemma w805420 {ι : Type} [MulAction SL(2, ℤ) ι] {F : Fintype (Equiv.Perm ι)}
    {D : DecidablePred fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a} :
    (1 : Equiv.Perm ι) ∈
      @Finset.filter _ (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a) D
        (@Finset.univ _ F) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩

theorem w411464 (hS : w039463) (w513829 : w871048) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k : ℕ) (c : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * w579167 p x.1 x.2 τ) ^ k = c := by
  have hp : 0 < p := (w571196 p).pos
  let f : w203432 p → ℍ → ℂ := fun x τ => (p : ℂ) ^ 24 * w579167 p x.1.1 x.1.2 τ
  have w354342 : ∀ x : w203432 p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧
      w935909 p (2 * p) (f x) β := by
    intro x
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    obtain ⟨β, -, -, -, hβ, w819663, -⟩ := w158410 p x.1.1 x.1.2 h₁ h₂ h₃ h₄
    exact ⟨fun n => PowerSeries.coeff n β, hβ, w819663.w634477 hp, w819663⟩
  have w451795 : ∀ (g : SL(2, ℤ)) x τ, f (g • x) (g • τ) = f x τ := fun g x τ => by
    simp only [f, w178102, w458072]
  obtain ⟨H, hH⟩ := hS (w012249 p) (w203432 p) p (2 * p) f hp w354342 w451795
  choose c hc using w535027 _ f _ H hH w513829.1 (fun y τ => w999312 p y τ)
  obtain ⟨k, w860707, hk⟩ : ∃ k, (∀ τ, (∏ y, f y τ) ^ k = ∏ y, c y) ∧ 0 < k :=
    ⟨_, w103490 f _ c hc, Finset.card_pos.2 ⟨1, w805420 (ι := w203432 p)⟩⟩
  refine ⟨(Finset.univ : Finset (w203432 p)).map (Function.Embedding.subtype _), k, ∏ y, c y,
    Finset.mem_map.2 ⟨⟨(a, b), ha, hb, hab, hab'⟩, Finset.mem_univ _, rfl⟩, hk, ?_, fun τ => ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  · rw [Finset.prod_map]
    exact w860707 τ

end w387988.v752461
