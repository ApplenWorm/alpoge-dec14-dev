module
public import P.M60912
public import P.M29318
public import P.M58616
public import P.M17258

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w607049

theorem w473788.w693411 (w927910 : w300647)
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ) (hω : ω.v556251)
    (hD : w607049.w605312 g θ _ ω.w387973)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (w884877 : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w439130.V.w618655.w991101 T w528699 x) (m : ℕ)
    (hm : ∀ i ∉ T, w439130.V.w618655.v992012 m (w528699 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (w972207 : Fin (r + 1) → ι) (w178794 : ι) (hxc : ∀ l, x (w972207 l) = z l) (w272242 : x w178794 = algebraMap k F θ)
    (hcov : ∀ i, i = w178794 ∨ ∃ l, i = w972207 l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794))
    (Z : v963597 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (w068361 : Z.o = o) (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l)))
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (w064593 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.v015178 (fun a i => Z.v489398 ω.w387973 a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, w439130.V.w618655.v992012 (w618655.w673006 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (hnot : ¬ (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.v015178 (fun a i => Z.v489398 ω.w387973 a (Z.D i)) I / Z.v015178 (fun a i => Z.v489398 ω.w387973 a (Z.D i)) I₀))
        (Z.ξ l))) :
    ω.w733592 fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  have hinj : Function.Injective
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) :=
    IsFractionRing.injective _ _
  have he : Function.Injective e := (e : Z.K →+* FractionRing (MvPowerSeries T F)).injective
  have w512847 : ω.w402805 Z.o Z.ξ := ⟨by rw [w068361]; exact hΛ, Z.one, w064593⟩
  have hnot' : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.v455516 ω.w387973 I₀))) (Z.ξ l) :=
    hnot
  obtain ⟨c, d, R, C, hd, hμK, w441061, w685657⟩ :=
    w958446 (ω := ω.w387973) (Z := Z) w927910 (ω.w123448 hω Z w512847) I₀ hI₀ hnot'
  have w365541 := w557651 ω.w387973 o Z T w w972207 e w068361 w654995 ν w070465
  have hf₀ : w030988 ω.w387973 o w w972207 ν I₀ ≠ 0 := by
    intro h
    apply hI₀
    apply he
    rw [w025233 ω.w387973 o Z T w w972207 e w068361 w654995 ν w070465, h, map_zero, map_zero]
  have h₀ := w772743 ω.w387973 hD o T w528699 x hx m hm hcard hgm w972207 w178794 w272242 w hw0
    w738511 hw w162378 hnew ν I₀ hf₀
  have w502249 := fun I => w888234 ω.w387973 o Z T w w972207 e w068361 w654995 ν w070465 I₀ I h₀
  have hμ0 : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (w094978 ω.w387973 o w w972207 ν I₀ (R i))).det ≠ 0 := by
    intro h
    apply hμK
    apply he
    rw [map_zero, AlgHom.map_det]
    have hM : e.mapMatrix (Matrix.of fun i j => Z.D (C (.inl j)) (Z.v455516 ω.w387973 I₀ (R i))) =
        (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).mapMatrix
          (Matrix.of fun i j =>
            MvPowerSeries.pderiv (ν (C (.inl j))) (w094978 ω.w387973 o w w972207 ν I₀ (R i))) := by
      ext i j
      exact w070465 _ _ _ (w502249 _)
    rw [hM, ← RingHom.map_det, h, map_zero]
  have hμ := w240330 ω.w387973 hD o T w528699 x hx m hm hcard hgm w972207 w178794
    w272242 w hw0 w738511 hw w162378 hnew ν I₀ h₀ R (fun j => ν (C (.inl j))) hμ0
  obtain ⟨P, V, w441057, hcU, hV, w070712, w685455⟩ :=
    w594187 ω.w387973 o Z T w528699 x hx w hw0 w738511 hw w972207 e ν w070465 I₀ w365541 w502249 h₀ R C w441061 hμ
  obtain ⟨hcomm, hconst⟩ := w685657 P V w070712 w685455
  have w639332 := w412028 Z T w w972207 e w654995 w178794 hcov x w738511 w162378 V w441057 hV hcomm
  let U : Fin d → Derivation F (MvPowerSeries T F) (MvPowerSeries T F) :=
    fun j => ∑ t, w441057 j t • MvPowerSeries.pderiv t
  have hU (j : Fin d) (f : MvPowerSeries T F) : U j f = ∑ t, w441057 j t * MvPowerSeries.pderiv t f := by
    simp [U]
  have hUc : ∀ i j f, U i (U j f) = U j (U i f) := w196133 w441057 w639332
  let ε : MvPowerSeries T F →ₐ[F] AlgebraicClosure F :=
    { (algebraMap F (AlgebraicClosure F)).comp MvPowerSeries.constantCoeff with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  obtain ⟨Φ, w120671, w355875⟩ := w074330 U hUc ε
  have w127002 : ∀ i j, ∑ t, w441057 j t * MvPowerSeries.pderiv t (w094978 ω.w387973 o w w972207 ν I₀ (R i)) = 0 := by
    intro i j
    apply hinj
    rw [← hV j _ _ (w502249 _), w070712, map_zero, map_zero]
  have hP : ∀ i j, ∑ t, w441057 j t * w639837 ω.w387973 o w w972207 (P i) t = if i = j then 1 else 0 := by
    intro i j
    apply hinj
    rw [← w293547 ω.w387973 o Z T w w972207 e w068361 w654995 (V j) (w441057 j) (hV j), w685455]
    split_ifs <;> simp
  have hκ : ∀ i j a,
      ∑ t, w441057 i t * MvPowerSeries.pderiv t (∑ t', w441057 j t' * w639837 ω.w387973 o w w972207 a t') = 0 := by
    intro i j a
    apply hinj
    rw [← hV i _ _ (w293547 ω.w387973 o Z T w w972207 e w068361 w654995 (V j) (w441057 j) (hV j) a), hconst,
      map_zero, map_zero]
  have w013895 : ∀ i, aeval (fun l => w (w972207 l)) (ρ i) = 0 := by
    intro i
    apply hinj
    have h1 := MvPolynomial.comp_aeval_apply (fun l => w (w972207 l))
      (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) (ρ i)
    have h2 := MvPolynomial.comp_aeval_apply Z.ξ e (ρ i)
    rw [IsScalarTower.coe_toAlgHom'] at h1
    rw [map_zero, h1, ← map_zero e, ← w064593 i, h2]
    simp only [w654995]
  have hwo : w (w972207 o) = 1 := by
    apply hinj
    rw [map_one, ← w654995, ← w068361, Z.one, map_one]
  exact ω.w724220 z o w884877 hΛ T w528699 x hx w972207 w178794 hxc hcov w hw0 w738511 hw w162378 hwo w013895 hd (C.trans ν)
    w441057 hcU Φ (fun f => w120671 f) (fun j f => by rw [w355875, hU])
    (fun i => w094978 ω.w387973 o w w972207 ν I₀ (R i))
    (fun i => w238041 ω.w387973 o hx hw0 w738511 hw w972207 ν I₀ (R i) h₀) w127002 hμ P hP hκ

end w387988.w430892
