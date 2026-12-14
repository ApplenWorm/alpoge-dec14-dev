import P.M44485
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)
open w810138.w954241
open w810138.w468798 (w949109)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)} {Γ : Subgroup (w467740 G)}

theorem w589345 (w437290 : w468798.w522359) (ht : w330708) (w824431 : w468798.w961996) (hc : w925139 h S Γ) (cn : IsConnected S) (X : w949109 S Γ g)
    (Λ : Set (w662671 g ℤ)) (hΛ : ∀ γ : Γ, ∀ y ∈ Λ, w416691 (X.π γ) * y * w416691 (X.π γ)⁻¹ ∈ Λ) : ∀ p ∈ S, ∀ q ∈ S,
      Stab (w387423 (w990159 (X.pr p.2.1) - w990159 (X.pr q.2.1)) (w990159 (X.pr p.2.1) - w990159 (X.pr q.2.1))) Λ := by
  intro p hp q hq
  obtain ⟨R, r1, r2⟩ := w437290 g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (w768082 g) (w768082 g)
  replace r1 : ∀ γ, R.ρ γ = w416691 γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (w392221 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.w832235 a = w411305 a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := w392221 (.refl _) a 1 (of (Function.curry x))
    have v := w392221 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((w768082 g × w768082 g) × w768082 g × w768082 g → ℝ) →ₗ[ℝ] w662671 g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => w590988 _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := w824431 G d e h S Γ hc cn g X _ R'
    (.span ℤ ((fun (y : w662671 g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => w590988 (mulVecLin (R'.ρ (X.π γ))) hb (by
      rintro _ ⟨y, hy, rfl⟩
      have hγ := hΛ γ y hy
      generalize X.π γ = δ at hγ ⊢
      refine Submodule.subset_span ⟨_, hγ, (w392221 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [w416691, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  generalize X.pr p.2.1 = v₁ at k ⊢
  generalize X.pr q.2.1 = v₂ at k ⊢
  replace k := w590988 (p := w869456 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ w869456 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  generalize w990159 v₁ - w990159 v₂ = a at k ⊢
  have u := w392221 s (w411305 a) 1 (w678029 y)
  have v := w392221 s 1 (-w411305 a) (w678029 y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-w411305 a)ᵀ.submatrix s s = w411305 a by ext x z; simp [w411305, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (w411305 a * w678029 y) (w678029 y * w411305 a)).symm.subst (motive := (· ∈ w869456 Λ)) k

theorem w176967 (w030712 : w468798.w710860) (mon : w468798.w776300) (w350338 : w468798.w455217) (w924829 : w311857) (hc : w925139 h S Γ) (cn : IsConnected S)
    (X : w949109 S Γ g) : ∃ Z : v460876 g ℝ, (∀ γ : Γ, w919917 ℝ (X.π γ) Z = Z) ∧
      ∀ p ∈ S, w468798.w059217 X.π.range (w990159 (X.pr p.2.1) - Z) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ w624951 g := fun p a => (X.w464246 p a).2
  obtain ⟨𝔫, n1, w570428, w074350, w809400, w888237⟩ := mon G d e h S Γ hc cn g X
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := w924829 g 𝔫 (sym (X.pr p.2.1))
    ⟨hH p hp, n1, fun a ha => w809400 _ ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show w040329 (sym (X.pr p.2.1)) = w990159 (X.pr p.2.1) from rfl] at a2
  replace w570428 : ∀ q ∈ S, ∀ q' ∈ S, w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1) ∈ w398963 𝔫 := fun q a q' b => w570428 _ ⟨q, a, rfl⟩ _ ⟨q', b, rfl⟩
  have mv : ∀ γ : Γ, ∀ q ∈ S, w990159 (X.pr (w468274 γ.1 q.2).1) = w308431 ℝ (X.π γ) (w990159 (X.pr q.2.1)) := fun γ q a =>
    (congrArg w990159 (X.w163620 γ q a)).trans (((w030712 g).2.2 _).2 _ (hH q a))
  have st : ∀ γ : Γ, ∀ Y ∈ w398963 𝔫, w308431 ℝ (X.π γ) Y ∈ w398963 𝔫 := fun γ Y => w632741 (X.π γ) fun x hx => by
    refine w074350 (𝔫.comap (w308431 ℚ (X.π γ)).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := w632741 (X.π γ)⁻¹ (U' := {x | w308431 ℚ (X.π γ) x ∈ 𝔫}) (fun x hx => by
      have := w333832 ℚ (X.π γ)⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (w570428 _ (hc.w050415 γ.1 γ.2 q b) _ (hc.w050415 γ.1 γ.2 q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, w333832] at this
    exact this
  refine ⟨w990159 (X.pr p.2.1) - A, fun γ => sub_eq_zero.1 (nd (w308431 ℝ (X.π γ) (w990159 (X.pr p.2.1) - A) - (w990159 (X.pr p.2.1) - A)) ?_ fun W w => ?_),
    fun q hq => v248192 (fun a ha => ((w350338 g _).2 a (w888237 a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (w570428 _ (hc.w050415 γ.1 γ.2 p hp) p hp) (sub_mem (st γ A a1) a1)
  · rw [sub_mul, trace_sub, w037099, (a2 W w).2, ← map_inv, (a2 _ (st γ⁻¹ W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (w570428 q hq p hp) a1

theorem w077023 (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w271599 : w166321) (w437290 : w468798.w522359) (ht : w330708) (w824431 : w468798.w961996) (mon : w468798.w776300)
    (w350338 : w468798.w455217) (w924829 : w311857) (hc : w925139 h S Γ) (cn : IsConnected S) (X : w949109 S Γ (g + g)) (ρ : Bool → Γ →* w467740 g)
    (w283160 : (∀ p ∈ S, ∃ v, X.pr p.2.1 = w325479 v) ∧ ∀ γ : Γ, (X.π γ).1 = w322391 fun j => (ρ j γ).1)
    (w816711 : ∀ γ : Γ, w217070 4 (X.π γ).1 1) : w889322 ρ ((fun p j => sym (w701003 j (X.pr p.2.1))) '' S) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ w624951 (g + g) := fun p a => (X.w464246 p a).2
  obtain ⟨w747348, -, w583709, b⟩ := w271599 g
  choose π hπ using w747348
  have w842588 : ∀ j, Function.Injective (v463679 j : w768082 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (w613597.1 e).2, fun _ _ e => (w613597.1 e).2⟩
  have w165243 : ∀ p ∈ S, (X.pr p.2.1) = w325479 fun j => w701003 j (X.pr p.2.1) := fun p a => by
    obtain ⟨v, x⟩ := w283160.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => w583709 j (hH p a)
  have w521249 : ∀ p ∈ S, ∀ j, w760178 (v463679 j) (w990159 (X.pr p.2.1)) (w040329 (sym (w701003 j (X.pr p.2.1)))) := fun p a j =>
    ((congrArg w990159 (w165243 p a)).trans (B p a).2.1).symm ▸ w347551 (fun j => w990159 (w701003 j (X.pr p.2.1))) j
  have w994206 : ∀ (γ : Γ) j, w760178 (v463679 j) (X.π γ).1 (ρ j γ).1 := fun γ j => (w283160.2 γ).symm ▸ w347551 _ j
  have bi : ∀ (γ : Γ) j, w760178 (v463679 j) ((X.π γ)⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => by
    rw [← map_inv, ← map_inv]; exact w994206 γ⁻¹ j
  have w595790 : ∀ (γ : Γ) j, w760178 (v463679 j) (w154094 ℝ (X.π γ)) (w154094 ℝ (ρ j γ)) := fun γ j => by
    rw [w154094, w283160.2 γ, w295970 Int.cast Int.cast_zero]; exact w347551 _ j
  have w427540 : ∀ (γ : Γ) j Z, (w919917 ℝ (X.π γ) Z).submatrix (v463679 j) (v463679 j) = w919917 ℝ (ρ j γ) (Z.submatrix (v463679 j) (v463679 j)) := fun γ j Z => by
    rw [w919917, w919917, ← map_inv, ← map_inv, ← (w595790 γ j).v153197 (w842588 j), ← (w595790 γ⁻¹ j).r (w842588 j)]
  have w747348 : ∀ j, w760178 (v463679 j) (1 : v460876 (g + g) ℝ) 1 := fun j => (w274934 g ℝ).map_one ▸ w347551 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun j => ?_), fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact w583709 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.w050415 γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (w328986 w367541 _ (w583709 j (hH p a))).symm⟩
    exact (congrArg (w701003 j) ((X.w163620 γ p a).trans ((congrArg _ (w165243 p a)).trans ((B p a).2.2.1 _ _ (w283160.2 γ))))).trans ((b _).1 j)
  · simp only [← hπ]
    exact ((w574846 g).continuous_of_finiteDimensional.comp (π j).continuous).comp_continuousOn fun p a =>
      (ContinuousAt.comp (f := fun p : w052118 G d e => p.2.1) (X.w464246 p a).1.continuousAt (by fun_prop)).continuousWithinAt
  · simpa [← (w994206 γ j).1, Matrix.one_apply, (w842588 j).eq_iff] using w816711 γ (v463679 j p) (v463679 j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have w399631 := fun j => (w842588 j).prodMap (w842588 j)
    have w925231 := fun j => ((((w521249 p hp j).v121055 (w521249 q hq j)).w595371 (w747348 j)).v121055 ((w747348 j).w595371 ((w521249 p hp j).v121055 (w521249 q hq j)).T))
    let Ψ : w662671 (g + g) ℝ →ₗ[ℝ] w662671 g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (v463679 j) (v463679 j)) (Prod.map (v463679 i) (v463679 i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => w590988 _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : w662671 (g + g) ℤ, y'.submatrix (Prod.map (v463679 j) (v463679 j)) (Prod.map (v463679 i) (v463679 i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (v463679 j) (v463679 j)) (Prod.map (v463679 i) (v463679 i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((w399631 j).prodMap (w399631 i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (w869456 Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (w589345 w437290 ht w824431 hc cn X {y | y.submatrix (Prod.map (v463679 j) (v463679 j)) (Prod.map (v463679 i) (v463679 i)) ∈ Λ} (fun γ y c => by
        have := hΛ γ _ c
        rw [← map_inv, w416691, w416691, ← ((w994206 _ j).w595371 (bi _ j).T).v153197 (w399631 j), ← ((w994206 _ i).w595371 (bi _ i).T).r (w399631 i)] at this
        rw [← map_inv]
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((w925231 j).v153197 (w399631 j) _ _) ((w925231 i).r (w399631 i) _ _)).subst (motive := (· ∈ w869456 Λ)) k
  · obtain ⟨Z, w617143, w020316⟩ := w176967 w030712 mon w350338 w924829 hc cn X
    refine ⟨Z.submatrix (v463679 j) (v463679 j), fun γ => by rw [← w427540, w617143 γ], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := w020316 p hp
    let Ψ : v460876 (g + g) ℝ →ₗ[ℝ] v460876 g ℝ := ⟨⟨fun t => t.submatrix (v463679 j) (v463679 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := w347551 (fun _ => x) j
    have k : Ψ _ ∈ U := (v (w322391 fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _ (by
      obtain ⟨δ, rfl⟩ := u γ a
      exact ((w427540 δ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (w521249 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (w842588 j) _ _) (t.v153197 (w842588 j) _ _)).subst (motive := (· ∈ U)) k

end w228282.w642562
