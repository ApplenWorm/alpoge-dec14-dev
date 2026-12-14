module
public import P.M53833
public import P.M72365
public import P.M28082

noncomputable section
namespace w439130.w611278.w561494
open Filter AlgebraicGeometry Dual

namespace v809032

theorem w322128 (hPL : w953830) {K : Type} [Field K] {A : w864268 K} {i : K →+* ℂ}
    {P : A.v566686 i} {χ : A.v777681 →+* ℂ} (hP : w405265 P χ) (σ : ℂ →+* ℂ) (h : σ.comp i = i) :
    A.w565484 σ h P = P ↔ σ.comp χ = χ := by
  have w775050 := ((hPL K ℂ A i).2.2.2 ℂ σ i h).2 P χ hP
  constructor
  · intro he
    rw [he] at w775050
    exact ((hPL K ℂ A i).2.1 P χ hP).2 _ w775050
  · intro he
    rw [he] at w775050
    exact ((hPL K ℂ A i).1 χ ((hPL K ℂ A i).2.1 P χ hP).1).unique w775050 hP

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem w555774 (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • w443008 τ q = w443008 τ fun j => c * q j := by
  simp only [w443008, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem w237770 (q q' : Fin g ⊕ Fin g → ℚ) : w443008 τ (fun j => q j + q' j) = w443008 τ q + w443008 τ q' := by
  simp only [w443008, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

theorem w546989 {M : ℕ} {p p' : Fin g → ℂ} (h : w836993 τ M p) (h' : w836993 τ M p') :
    w836993 τ M (p + p') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  refine ⟨n + n', ?_⟩
  rw [← w237770]
  congr 1
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

theorem w098119 {m M : ℕ} (hmM : m ∣ M) {p : Fin g → ℂ} (h : w836993 τ M p) : w836993 τ m p := by
  obtain ⟨k, rfl⟩ := hmM
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => k * n j, ?_⟩
  congr 1
  funext j
  push_cast
  ring

theorem w884468 {M : ℕ} {p : Fin g → ℂ} (h : w836993 τ M p) : w836993 τ 4 ((4 : ℂ) • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => M * n j, ?_⟩
  have := w555774 (τ := τ) 4 fun j => (M : ℚ) * n j
  push_cast at this ⊢
  rw [this]

theorem w231663 (m : ℕ) {p : Fin g → ℂ} (h : w836993 τ 1 p) : w836993 τ m (m • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  have := w555774 (τ := τ) (m : ℚ) fun j => ((1 : ℕ) : ℚ) * n j
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

theorem w961744 {w w' : Fin g → ℂ} (h : w836993 τ 4 ((4 : ℂ) • w - (4 : ℂ) • w')) :
    w836993 τ 1 (w - w') := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, smul_right_injective (Fin g → ℂ) (by norm_num : (4 : ℂ) ≠ 0) ?_⟩
  have := w555774 (τ := τ) 4 fun j => ((1 : ℕ) : ℚ) * n j
  simp only
  rw [smul_sub, hn]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

variable [Algebra w687479 ℂ]

theorem w422932 {M : ℕ} (w713276 : ∀ z, w304546 M τ z ≠ 0)
    (hper : ∀ z w, (∃ κ : ℂ, w304546 M τ z = κ • w304546 M τ w) ↔ w836993 τ M (z - w))
    {σ : ℂ ≃ₐ[w687479] ℂ} {z w w' : Fin g → ℂ} (h : w492574 τ M σ z w) (h' : w492574 τ M σ z w') :
    w836993 τ M (w - w') := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨κ', hκ'⟩ := h'
  have w336326 : κ ≠ 0 := by
    rintro rfl
    apply w713276 z
    funext c
    have := congrFun hκ c
    simp only [zero_smul, Pi.zero_apply] at this
    exact (map_eq_zero_iff σ σ.injective).1 this
  refine (hper w w').1 ⟨κ⁻¹ * κ', ?_⟩
  rw [mul_smul, ← hκ', hκ, smul_smul, inv_mul_cancel₀ w336326, one_smul]

theorem w241425 {M : ℕ} {K : Type} [Field K] {A : w864268 K} {a : K →+* w687479} {m : ℕ}
    {u : (Fin g → ℂ) →+ A.v566686 ((algebraMap w687479 ℂ).comp a)} (hU : w089917 A a τ m u) (hm : 0 < m)
    (hmM : m ∣ M) (w763016 : ∀ z, w304546 M τ z ≠ 0)
    (w615399 : ∀ z w, (∃ κ : ℂ, w304546 M τ z = κ • w304546 M τ w) ↔ w836993 τ M (z - w))
    (w039026 : ∀ z, w304546 4 τ z ≠ 0)
    (w628228 : ∀ z w, (∃ κ : ℂ, w304546 4 τ z = κ • w304546 4 τ w) ↔ w836993 τ 4 (z - w))
    (σ : ℂ ≃ₐ[w687479] ℂ) (w248070 : ∀ z, ∃ w, w492574 τ M σ z w)
    (hsum : ∀ z₁ z₂ w₁ w₂, w492574 τ M σ z₁ w₁ → w492574 τ M σ z₂ w₂ → w492574 τ M σ (z₁ + z₂) (w₁ + w₂))
    (w098009 : ∀ z w, w492574 τ M σ z w → w492574 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w))
    (h : (σ : ℂ →+* ℂ).comp ((algebraMap w687479 ℂ).comp a) = (algebraMap w687479 ℂ).comp a)
    {z w : Fin g → ℂ} (hzw : w492574 τ M σ z w) : A.w565484 (σ : ℂ →+* ℂ) h (u z) = u w := by
  choose W hW using w248070
  have w225853 : ∀ p, w836993 τ m p → u p = 0 := hU.high
  have w716100 : ∀ z w, w492574 τ M σ z w → u w = u (W z) := fun z w h' => by
    rw [← sub_eq_zero, ← map_sub]
    exact w225853 _ (w098119 hmM (w422932 w763016 w615399 h' (hW z)))
  let D : (Fin g → ℂ) →+ A.v566686 ((algebraMap w687479 ℂ).comp a) :=
    AddMonoidHom.mk' (fun z => A.w565484 (σ : ℂ →+* ℂ) h (u z) - u (W z)) fun z₁ z₂ => by
      simp only [map_add]
      rw [← w716100 _ _ (hsum _ _ _ _ (hW z₁) (hW z₂)), map_add]
      abel
  have hD : ∀ z, m • D z = 0 := fun z => by
    obtain ⟨w', hw', h4⟩ := hU.w727026 σ h z
    have hp : w836993 τ 1 (w' - W z) :=
      w961744 (w422932 w039026 w628228 h4 (w098009 _ _ (hW z)))
    show m • (A.w565484 (σ : ℂ →+* ℂ) h (u z) - u (W z)) = 0
    rw [hw', ← map_sub, ← map_nsmul]
    exact w225853 _ (w231663 m hp)
  have hD0 : D z = 0 := by
    have hz : z = m • ((m : ℂ)⁻¹ • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hz, map_nsmul]
    exact hD _
  have : A.w565484 (σ : ℂ →+* ℂ) h (u z) - u (W z) = 0 := hD0
  rw [sub_eq_zero] at this
  rw [this, w716100 z w hzw]

end v809032

open v809032 in
public theorem w056985 : w939165 := by
  intro hF hPL _ g M hM τ hEven hAlg E _ _ x hx K _ _ A a m u hU hmM
  have w900837 := hF.w895507
  haveI : NeZero (M ^ 2) := ⟨by positivity⟩
  obtain ⟨Θ, hΘ⟩ := hF.w468503 g M hM τ hEven hAlg E x hx
  obtain ⟨ν, w946490⟩ := hF.w614971 g M hM τ hEven hAlg E x hx Θ hΘ
  obtain ⟨G, -, -, w365639, -⟩ := hF.w388153 g M hM τ hEven hAlg E x hx Θ u.ker hΘ hU.low
    fun z hz => hU.high z (w098119 hmM hz)
  obtain ⟨fix, -⟩ := hF.w504070 E _ Θ
  obtain ⟨F, w683842⟩ := fix G
  obtain ⟨k, -⟩ := w043134 F.val ν fun y => (w683842 _).2 fun c _ => w946490 c y
  obtain ⟨w763016, w615399, w703297, -⟩ := hF.w334175 g M hM τ hEven hAlg
  obtain ⟨w039026, w628228, -⟩ := hF.w334175 g 4 (by norm_num) τ ⟨2, rfl⟩ hAlg
  obtain ⟨w131366, w415612⟩ := hF.w630204 g M hM τ hEven hAlg E x hx
  obtain ⟨w970075, -, -⟩ := hF.w267358 K A ((algebraMap w687479 ℂ).comp a)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmM hM
  have hsum : ∀ σ z₁ z₂ w₁ w₂, w492574 τ M σ z₁ w₁ → w492574 τ M σ z₂ w₂ → w492574 τ M σ (z₁ + z₂) (w₁ + w₂) := by
    intro σ z₁ z₂ w₁ w₂ h₁ h₂
    let T : (Bool → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => v false + v true
        map_add' := fun v v' => by simp only [Pi.add_apply]; abel
        map_smul' := fun c v => by simp only [Pi.smul_apply, smul_add, RingHom.id_apply] }
    exact hF.w429530 g M hM τ hEven hAlg g M τ Bool T hM hEven hAlg
      (fun v w573381 => w546989 (w573381 false) (w573381 true)) σ (fun b => bif b then z₂ else z₁)
      (fun b => bif b then w₂ else w₁) (fun b => by cases b; exacts [h₁, h₂])
  have w098009 : ∀ σ z w, w492574 τ M σ z w → w492574 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w) := by
    intro σ z w h
    let T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => (4 : ℂ) • v ()
        map_add' := fun v v' => smul_add _ _ _
        map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _ }
    exact hF.w429530 g M hM τ hEven hAlg g 4 τ Unit T (by norm_num) ⟨2, rfl⟩ hAlg
      (fun v w573381 => w884468 (w573381 ())) σ (fun _ => z) (fun _ => w) (fun _ => h)
  have hσ : ∀ σ : ℂ ≃ₐ[w687479] ℂ, (σ : ℂ →+* ℂ).comp ((algebraMap w687479 ℂ).comp a) = (algebraMap w687479 ℂ).comp a :=
    fun σ => RingHom.ext fun c => by simp
  have hgen : ∀ᶠ z in residual (Fin g → ℂ), (∃ ev : E →ₐ[w687479] ℂ, w078688 τ x z ev) ∧
      ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O := by
    refine Filter.Eventually.and ?_ ?_
    · rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
      exact Filter.eventually_map.2 ((w415612 Unit).mono fun z ⟨ev, w573381, _⟩ => ⟨ev (), w573381 ()⟩)
    · haveI := w970075
      refine eventually_countable_forall.2 fun O => ?_
      by_cases hO : Nonempty O
      · exact (hU.dense O hO).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hO
  obtain ⟨z, ⟨ev, w573381⟩, hd⟩ := (dense_of_mem_residual hgen).nonempty
  obtain ⟨χ, hχ⟩ := (hPL K ℂ A ((algebraMap w687479 ℂ).comp a)).2.2.1 (u z) hd
  have w219009 := ((hPL K ℂ A ((algebraMap w687479 ℂ).comp a)).2.1 (u z) χ hχ).1
  let e : F →ₐ[w687479] ℂ := ev.comp F.val
  have hinj : Function.Injective e := (e : F →+* ℂ).injective
  haveI : Countable E := w131366
  haveI : Countable F := Function.Injective.countable (F.val : F →+* E).injective
  have key : ∀ σ : ℂ ≃ₐ[w687479] ℂ, (σ : ℂ →+* ℂ).comp χ = χ ↔ ∀ f, σ (e f) = e f := fun σ => by
    obtain ⟨w, hw⟩ := w703297 σ z
    have w428092 := w241425 hU hm hmM w763016 w615399 w039026 w628228 σ (w703297 σ) (hsum σ) (w098009 σ) (hσ σ) hw
    have h1 : (σ : ℂ →+* ℂ).comp χ = χ ↔ w - z ∈ u.ker := by
      rw [← w322128 hPL hχ (σ : ℂ →+* ℂ) (hσ σ), w428092, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine h1.trans ((hF.w294194 g M hM τ hEven hAlg E x hx Θ (· ∈ u.ker) G z ev σ w hΘ w365639 w573381 hw).symm.trans ?_)
    constructor
    · intro h f
      exact h (F.val f) ((w683842 (F.val f)).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (w683842 y).2 hy
      exact h f
  have hrange : ∀ y, χ y ∈ e.range := fun y =>
    (AlgHom.mem_range e).2 ((w900837 F e).1 (χ y) fun σ w001928 => RingHom.congr_fun ((key σ).2 w001928) y)
  let ψ : A.v777681 →+* F :=
    (AlgEquiv.ofInjective e hinj).symm.toAlgHom.toRingHom.comp (χ.codRestrict e.range hrange)
  have he : ∀ y, e (ψ y) = χ y := fun y => by
    rw [← AlgEquiv.ofInjective_apply e hinj (ψ y)]
    show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨χ y, hrange y⟩) : ℂ) = χ y
    rw [AlgEquiv.apply_symm_apply]
  have hcomp : ψ.comp (algebraMap K A.v777681) = (algebraMap w687479 F).comp a := by
    refine RingHom.ext fun c => hinj ?_
    change e (ψ (algebraMap K A.v777681 c)) = e (algebraMap w687479 F (a c))
    rw [he, AlgHom.commutes]
    exact RingHom.congr_fun w219009 c
  have hadj : IntermediateField.adjoin w687479 (Set.range ψ) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    set Φ := IntermediateField.adjoin w687479 (Set.range ψ)
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (w900837 Φ (e.comp Φ.val)).1 (e f) fun σ w221642 => by
      have hfix : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => by
        have := w221642 ⟨ψ y, IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩⟩
        simp only [AlgHom.comp_apply, IntermediateField.val_mk, he] at this
        exact this
      exact (key σ).1 hfix f
    have : (φ : F) = f := hinj hφ
    exact this ▸ φ.2
  have w682047 := hF.w476331 K A.v777681 F a ψ
    (fun y hy => w439130.w611278.w221130 K A y hy) hcomp hadj
  refine ⟨F, inferInstance, inferInstance, ψ, F.val, ⟨w682047, ⟨k⟩, fun z' w521630 hv' => ?_⟩⟩
  obtain ⟨σ, w420003⟩ := (w900837 E ev).2 w521630
  have w495259 : w492574 τ M σ z z' := by
    refine ((hF.w225687 g M hM τ hEven hAlg E x hx z ev w573381).2.1 σ z').2 ?_
    have hc : (σ : ℂ →ₐ[w687479] ℂ).comp ev = w521630 := AlgHom.ext w420003
    rwa [hc]
  have w428092 := w241425 hU hm hmM w763016 w615399 w039026 w628228 σ (w703297 σ) (hsum σ) (w098009 σ) (hσ σ) w495259
  have hP := ((hPL K ℂ A ((algebraMap w687479 ℂ).comp a)).2.2.2 ℂ (σ : ℂ →+* ℂ) _ (hσ σ)).2 (u z) χ hχ
  rw [w428092] at hP
  convert hP using 1
  ext y
  show w521630 (F.val (ψ y)) = σ (χ y)
  rw [← he y]
  exact (w420003 _).symm

end w439130.w611278.w561494
