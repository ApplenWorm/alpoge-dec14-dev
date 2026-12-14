import P.M24506
import P.M20678
import P.M68019
import P.M92083
import P.M06903

set_option autoImplicit false
noncomputable section
namespace w174642.w154149
open Matrix Complex v805736 v805736.w693728 v805736.w418758 v805736.w473844
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w814766 w496948 v460018)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

variable {𝔥 : Lie g}

theorem w876205 (δ δ' : w467740 g) : w041377 (δ * δ') = w041377 δ * w041377 δ' := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem w684665 : w041377 (1 : w467740 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w637391 {δ : w467740 g} (h : δ ∈ w070671 𝔥) : w536022 𝔥 (w041377 δ) := by
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact fun A a => ⟨A, a, by rw [w684665, one_mul, mul_one]⟩
  | mul x y _ _ hx hy =>
    intro A a
    obtain ⟨B, b, e⟩ := hy A a
    obtain ⟨C, c, e'⟩ := hx B b
    exact ⟨C, c, by rw [w876205, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
  | inv x _ hx =>
    have w674330 : w041377 x * w041377 x⁻¹ = 1 := by rw [← w876205, mul_inv_cancel, w684665]
    have w399631 : w041377 x⁻¹ * w041377 x = 1 := by rw [← w876205, inv_mul_cancel, w684665]
    have inj : Function.Injective (toR (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
    let f := (LinearMap.mulLeft ℚ (v886128 x.1)).comp (LinearMap.mulRight ℚ (v886128 (x⁻¹).1))
    have z : ∀ y : w467740 g, toR (v886128 y.1) = w041377 y := fun y => Matrix.ext fun _ _ => Rat.cast_intCast _
    have w222759 : ∀ A B : v460876 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
    have e : ∀ A, toR (f A) = w041377 x * (toR A * w041377 x⁻¹) := fun A => by rw [← z, ← z, ← w222759, ← w222759]; rfl
    have e' : ∀ A, w041377 x⁻¹ * toR (f A) = toR A * w041377 x⁻¹ := fun A => by rw [e, ← mul_assoc, w399631, one_mul]
    have mp : ∀ A ∈ 𝔥.toSubmodule, f A ∈ 𝔥.toSubmodule := fun A a => by
      obtain ⟨B, b, u⟩ := hx A a
      rwa [inj ((e A).trans (((mul_assoc _ _ _).symm.trans (congrArg (· * w041377 x⁻¹) u)).trans
        ((mul_assoc _ _ _).trans (by rw [w674330]; exact mul_one (toR B)))))]
    intro A a
    obtain ⟨B, u⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (f.restrict mp) from fun B B' u =>
      Subtype.ext (inj (by
        rw [← mul_one (toR B.1), ← w399631, ← mul_assoc, ← e', show f B.1 = f B'.1 from congrArg Subtype.val u, e', mul_assoc,
          w399631, mul_one]))) ⟨A, a⟩
    exact ⟨B.1, B.2, (show f B.1 = A from congrArg Subtype.val u) ▸ e' B.1⟩

theorem w335355 (ac : w550012) (w293067 : w402773) {τ₀ : w300491 g} (h : w668408 𝔥 τ₀) (h0 : τ₀ ∈ v232593 𝔥) :
    w194980 𝔥 (fun δ : w070671 𝔥 => v089970 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 := by
  obtain ⟨a1, a2, -⟩ := ac g
  let ι : w070671 𝔥 →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨w041377 δ.1, a2 _⟩) fun _ _ => Subtype.ext (w876205 _ _)
  have d := w293067 g 𝔥 ι.range h.2.1 ⟨_, h0⟩ (by rintro _ ⟨δ, rfl⟩; exact w637391 δ.2)
    ⟨{1}, fun ⟨_, δ, e⟩ => ⟨1, Finset.mem_singleton_self _, δ.1, by rw [inv_one, mul_one]; exact congrArg Subtype.val e.symm⟩⟩
    ⟨1, one_pos, fun δ _ u => ⟨ι.rangeRestrict ⟨δ, Subgroup.subset_closure u⟩, rfl⟩⟩
  have e1 : (fun δ : w070671 𝔥 => v089970 δ.1.1) = fun δ => w399316 (ι.rangeRestrict δ).1.1 := funext₂ fun δ τ => (a1 δ.1 τ).1.symm
  have e2 : (fun (δ : w070671 𝔥) τ => (den δ.1.1 τ).det) = fun δ τ => (w955545 (ι.rangeRestrict δ).1.1 τ).det :=
    funext₂ fun δ τ => congrArg det (a1 δ.1 τ).2.symm
  rw [e1, e2]
  refine ⟨d.sp, d.ne, one_pos, fun τ u => ⟨?_, fun γ => ⟨((d.mul τ u).2 _).1, fun δ => ?_⟩⟩, fun γ => d.w499379 _,
    fun γ => d.rat _, fun γ => d.w317477 _, ⊤, 1, inferInstance, inferInstance, one_pos, fun γ _ => ⟨γ.1, fun τ _ =>
      ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩, fun δ _ u => ⟨⟨δ, Subgroup.subset_closure u⟩,
        trivial, fun τ _ => ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩⟩
  · simp only [map_one]
    exact (d.mul τ u).1
  · simp only [map_mul]
    exact ((d.mul τ u).2 _).2 _

theorem w802926 (τ : w300491 g) : v594492 τ = 1 + ((w814766 τ)ᵀ * w814766 τ).trace := by
  rw [w814766, transpose_neg, neg_mul_neg, transpose_mul, J_transpose, mul_assoc, ← mul_assoc (-_), neg_mul, J_squared, neg_neg,
    one_mul, v594492]

theorem v885041 {τ₀ : w300491 g} (h : τ₀ ∈ w499241 g) : w373012 𝔥 fun τ => (τ.map im).det / ‖v475459 τ τ₀‖ ^ 2 := by
  obtain ⟨κ, w450000, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ τ ∈ w499241 g, (τ.map im).det / ‖v475459 τ τ₀‖ ^ 2 = (κ * w026565 (w814766 τ) (w814766 τ₀))⁻¹ :=
    ⟨2 ^ g * o153732 τ₀ ^ 2, mul_pos (by positivity) (pow_pos (w003788 h).1 2), fun τ u => by
      have a := (w003788 h).1.ne'
      have b := u.2.det_pos.ne'
      rw [← (w324234 ⟨τ, u⟩ ⟨τ₀, h⟩).1, w156232, w687699, div_pow, mul_pow, sq (o153732 τ), (w003788 u).2, ← inv_div]
      congr 1
      field_simp⟩
  have en : ∀ τ : w300491 g, 1 ≤ v594492 τ ∧ ∀ i j, |w814766 τ i j| ≤ v594492 τ := fun τ => w802926 τ ▸ w182246.w701199 (w814766 τ)
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (w613553 g) := ⟨_, rfl⟩
  have t0 := (en τ₀).1
  refine ⟨κ * (N.factorial * v594492 τ₀ ^ N) + κ⁻¹ ^ (N + 4) * (1 + N * (N * (8 * v594492 τ₀) ^ 2)), N + 4, by omega, fun τ u => ?_⟩
  obtain ⟨d1, -, d2, -⟩ := w845097 h u.1
  rw [w030273] at d1 d2
  have t1 := (en τ).1
  have d3 : w026565 (w814766 τ) (w814766 τ₀) ≤ N.factorial * v594492 τ₀ ^ N * v594492 τ ^ (N + 4) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := (2 : ℝ)⁻¹ • (w814766 τ + w814766 τ₀)) (x := v594492 τ₀ * v594492 τ) fun i j => by
      have a := abs_le.1 ((en τ).2 i j)
      have b := abs_le.1 ((en τ₀).2 i j)
      have c := mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)
      exact abs_le.2 (show -(v594492 τ₀ * v594492 τ) ≤ 2⁻¹ * (w814766 τ i j + w814766 τ₀ i j) ∧ 2⁻¹ * (w814766 τ i j + w814766 τ₀ i j) ≤ v594492 τ₀ * v594492 τ from
        ⟨by nlinarith, by nlinarith⟩)
    rw [← hN, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact ((le_abs_self _).trans this).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by omega)) (by positivity))
  have w485701 : v594492 τ ≤ (1 + N * (N * (8 * v594492 τ₀) ^ 2)) * w026565 (w814766 τ) (w814766 τ₀) ^ 4 := by
    have p := ((w810138.w550940 g).1 τ u.1).2.2.1
    have dg : ∀ i, w814766 τ i i ≤ 4 * w026565 (w814766 τ) (w814766 τ₀) ^ 2 * v594492 τ₀ := fun i => le_trans (by simpa using d2 (Pi.single i 1))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((en τ₀).2 i i)) (by positivity))
    have of : ∀ i j, w814766 τ i j * w814766 τ i j ≤ (8 * v594492 τ₀) ^ 2 * w026565 (w814766 τ) (w814766 τ₀) ^ 4 := fun i j => by
      have s : w814766 τ j i = w814766 τ i j := p.1.apply i j
      have a := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
      have b := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
        mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, s] at a b
      have c : 0 ≤ w026565 (w814766 τ) (w814766 τ₀) ^ 2 * v594492 τ₀ := by positivity
      exact (sq _).ge.trans ((sq_le_sq' (b := 8 * v594492 τ₀ * w026565 (w814766 τ) (w814766 τ₀) ^ 2) (by linarith [dg i, dg j])
        (by linarith [dg i, dg j])).trans_eq (by ring))
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => of i j
    rw [Finset.card_univ, ← hN, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [w802926, add_mul, one_mul]
    exact add_le_add (one_le_pow₀ d1) (le_trans this (le_of_eq (by ring)))
  beta_reduce
  rw [hκ τ u.1]
  generalize w026565 (w814766 τ) (w814766 τ₀) = D at *
  refine ⟨by positivity, ?_, le_trans ?_ (le_add_of_nonneg_left (by positivity))⟩
  · rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity), add_mul, mul_assoc κ]
    exact (mul_le_mul_of_nonneg_left d3 w450000.le).trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_inv, mul_pow, mul_assoc, inv_pow D]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀' (by positivity)).2 (w485701.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by omega)) (by positivity)))) (by positivity)

theorem w508402 (w293067 : w402773) : w770974 := by
  intro ac w398010 g 𝔥 τ₀ h
  have l1 := w810138.w550940
  have w745847 : ∀ τ ∈ v232593 𝔥, w408147 τ (w040329 τ) := fun τ u => (((l1 g).1 τ u.1).2.2.2.2 _).2 rfl
  have h0 : τ₀ ∈ v232593 𝔥 := ⟨h.1, _, h.2.2, (((l1 g).1 τ₀ h.1).2.2.2.2 _).2 rfl⟩
  have d := w335355 ac w293067 h h0
  have K := v569334 (fun γ τ u => by
    rw [← ((ac g).1 γ τ).1, ← ((ac g).1 γ τ).2]; exact ((((ac g).2.2.2 _ ((ac g).2.1 γ)).2.2 τ u).2.2.1)) (w070671 𝔥)
  have hn : ∀ τ ∈ v232593 𝔥, v475459 τ τ₀ ≠ 0 := fun τ u => K.w713276 ⟨τ, u.1⟩ ⟨τ₀, h.1⟩
  have hh : Differentiable ℂ fun τ : Fin g → Fin g → ℂ => v475459 (of τ) τ₀ := by
    simp only [v475459, det_apply', Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fun_prop
  have D : w704127 𝔥 (fun δ : w070671 𝔥 => v089970 δ.1.1) (fun δ τ => (den δ.1.1 τ).det * v475459 (v089970 δ.1.1 τ) τ₀ * (v475459 τ τ₀)⁻¹)
      fun τ => (τ.map im).det / ‖v475459 τ τ₀‖ ^ 2 := by
    refine ⟨d.sp, d.ne, fun τ u => ⟨(d.mul τ u).1, fun γ => ⟨w222501 d γ u, fun δ => ⟨w487337 d δ γ u, ?_⟩⟩⟩,
      fun γ => ⟨(DifferentiableOn.mul (d.w499379 γ).1 (hh.comp_differentiableOn (differentiableOn_pi.2 fun p =>
        differentiableOn_pi.2 fun q => (d.w499379 γ).2 p q))).mul (hh.differentiableOn.inv fun τ u => hn _ u), (d.w499379 γ).2⟩,
      fun γ => (d.rat γ).imp fun φ ⟨ψ, u, v⟩ => ⟨ψ, u, fun τ w =>
        ((((l1 g).1 _ (w222501 d γ w).1).2.2.2.2 _).1 (v τ w _ (w745847 τ w))).symm⟩, fun γ τ u => ?_, v885041 h.1,
      Set.Finite.subset (s := (MulAction.stabilizer (w070671 𝔥) (⟨τ₀, h.1⟩ : w499241 g) : Set (w070671 𝔥))) (K.fin ⟨τ₀, h.1⟩)
        fun δ u => Subtype.ext (u τ₀ h0),
      ⊤, inferInstance, fun γ _ => ⟨γ.1, γ.2, fun _ _ => rfl⟩⟩
    · obtain ⟨e1, e2⟩ := ((d.mul τ u).2 γ).2 δ
      have := hn _ (w222501 d γ u)
      beta_reduce at e1 e2 this ⊢
      rw [e1, e2]
      field_simp
    · have e := d.w317477 γ τ u
      have := norm_ne_zero_iff.2 (hn _ (w222501 d γ u))
      beta_reduce at e this ⊢
      rw [pow_one, pow_one] at e
      rw [← e, norm_mul, norm_mul, norm_inv]
      field_simp
  refine ⟨d, fun Γ W => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨c1, c2⟩ := w278335.1 c
    refine ⟨w278335.2 ⟨c1, fun τ u v => (c2 τ u v).imp fun f w => ⟨?_, w.2⟩⟩,
      (w722763 d c1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨k, f1, -, C, e, w207706⟩ := w.1
      refine ⟨f1, 1 + |C| * g.factorial ^ k, e + g * k, fun τ u => ?_⟩
      obtain ⟨t1, t2⟩ : 1 ≤ v594492 τ ∧ ∀ i j, |w040329 τ i j| ≤ v594492 τ := w182246.w701199 (w040329 τ)
      have p := u.1.2.det_pos
      have a : ‖f τ‖ ^ 2 * (τ.map im).det ^ (1 * k) ≤ C * v594492 τ ^ e := w207706 τ u _ (w745847 τ u)
      have b := Matrix.det_le (abv := AbsoluteValue.abs) (A := (τ.map im)⁻¹) fun i j => t2 (.inr i) (.inl j)
      rw [det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, nsmul_eq_mul] at b
      rw [one_mul, ← le_mul_inv_iff₀ (by positivity), ← inv_pow] at a
      have c : ‖f τ‖ ^ 2 ≤ |C| * v594492 τ ^ e * (g.factorial * v594492 τ ^ g) ^ k := a.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (pow_le_pow_left₀ (by positivity)
          ((le_abs_self _).trans b) k) (by positivity) (by positivity))
      rw [add_mul, one_mul]
      exact le_trans (b := 1 + ‖f τ‖ ^ 2) (by nlinarith [sq_nonneg (‖f τ‖ - 1), norm_nonneg (f τ)])
        (add_le_add (one_le_pow₀ t1) (c.trans_eq (by ring)))
    · obtain ⟨f, ⟨k, f1⟩, f2, w207706⟩ := c2 _ (w222501 d γ (c1 v)) n
      exact f2 ((f1.inv γ u τ (c1 v)).trans (mul_eq_zero_of_right _ (w207706 τ v)))
  obtain ⟨c1, c2⟩ := w278335.1 ((w398010 g 𝔥 _ _ _ _ D Γ W).2 c)
  refine w278335.2 ⟨c1, fun τ u v => ?_⟩
  obtain ⟨f, ⟨k, f1, f2, C, w207706⟩, w247127, w187560⟩ := c2 τ u v
  refine ⟨fun σ => f σ * (v475459 σ τ₀)⁻¹ ^ k, ⟨k, DifferentiableOn.mul f1 ((hh.differentiableOn.inv fun τ u => hn _ u).pow k),
    fun γ x σ y => ?_, C, 0, fun σ y _ _ => ?_⟩, mul_ne_zero w247127 (pow_ne_zero k (inv_ne_zero (hn τ u))),
    fun σ y => mul_eq_zero_of_left (w187560 σ y) _⟩
  · have e := f2 γ x σ y
    have := hn _ (w222501 d γ y)
    beta_reduce at e this ⊢
    rw [e, mul_pow, mul_pow, inv_pow (v475459 (v089970 _ _) _)]
    field_simp
  · refine le_trans (le_of_eq ?_) ((w207706 σ y).trans_eq (by rw [pow_zero, mul_one]))
    beta_reduce
    rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
    ring

end w174642.w154149
