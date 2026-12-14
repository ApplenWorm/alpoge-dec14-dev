import P.M12834
import P.M03641
import P.M76441

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix K A
open w933418 (w940399 v159054 v083616)
variable {D : w063846} {𝒞 : D.v410370} {p n : ℕ} {𝔱 : w508236 D.n} {X θ : w427199 D.n ℚ}
theorem w067874 {l : ℕ} {H : w692049.w555103 n l} {Λ : w476069.v574918 l} (σ : w476069.Std H) {F : Type} [Field F] [CharZero F] {S : Subring F} {g : w427199 n F}
    (h : g ∈ w476069.G H Λ S) : g⁻¹ ∈ w476069.G H Λ S ∧ Lie.v298013 H.L g := by
  have γ : w476069.w161820 H F := σ.w113447 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', a, b, -⟩ := γ.w086024 h
  exact ⟨(inv_eq_right_inv b).symm ▸ a, γ.w667625 h⟩
theorem v620471 {R S : Type} [CommRing R] [CommRing S] (L : w148367 n) (φ : R →+* S) (x : w295602 n R) : (ad L R x).map φ = ad L S (φ ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem w578470 {y : w295602 D.n ℝ} (hy : y ∈ w398963 𝔱) (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) : v159054 θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem w225901 {W : Submodule ℂ (w295602 D.n ℂ)} (h : ∀ a ∈ 𝔱, Rat.castHom ℂ ∘ a ∈ W) :
    Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ))) ≤ W := Submodule.span_le.2 (by
  rintro _ ⟨y, hy, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact (show Rat.castHom ℂ ∘ a = v337716 (w729349 a) from funext fun i => (Complex.ofReal_ratCast _).symm) ▸ h a ha
  | zero => exact (show 0 = v337716 0 from funext fun i => Complex.ofReal_zero.symm) ▸ W.zero_mem
  | add x y _ _ a b => exact (show v337716 x + v337716 y = v337716 (x + y) from funext fun i => (Complex.ofReal_add _ _).symm) ▸ W.add_mem a b
  | smul c x _ a => exact (show (c : ℂ) • v337716 x = v337716 (c • x) from funext fun i => (Complex.ofReal_mul _ _).symm) ▸ W.smul_mem _ a)
theorem w665062 (g : w837581 D 𝒞) (hX : ∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) (f : w036862 D g.𝔱 θ) : X * θ = θ * X := by
  obtain ⟨s, u, -, l, t⟩ := g.w763651
  obtain ⟨c, -, -, γ⟩ := s.w507285
  obtain ⟨h, d, e, h0, -, sep⟩ := (γ c le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).v675756
  replace u := (isUnit_iff_isUnit_det _).1 u
  have key : ∀ {X : w427199 D.n ℚ}, (∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) → ∀ i j, (g.P₀⁻¹ * (v083616 X * g.P₀)) i j ≠ 0 →
      g.H₀.wt i = g.H₀.wt j := fun {X} hX i j z => by_contra fun w => z (by
    have a : v083616 X * ad D.L ℂ (g.P₀ *ᵥ h) = ad D.L ℂ (g.P₀ *ᵥ h) * v083616 X :=
      w225901 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (v083616 X) ∘ₗ L.w447472 D.L ℂ) (LinearMap.mulRight ℂ (v083616 X) ∘ₗ L.w447472 D.L ℂ))
        (fun a m => show v083616 X * ad D.L ℂ _ = ad D.L ℂ _ * v083616 X by
          rw [← v620471]; exact (w728465 _ _).symm.trans ((congrArg v083616 (hX a m)).trans (w728465 _ _))) (t h h0)
    have b : g.P₀⁻¹ * (v083616 X * g.P₀) * diagonal d = diagonal d * (g.P₀⁻¹ * (v083616 X * g.P₀)) := by
      rw [← e, ← nonsing_inv_mul_cancel_left _ (ad g.H₀.L ℂ h * _) u, ← Matrix.mul_assoc g.P₀, Matrix.mul_assoc, Matrix.mul_assoc, l,
        Matrix.mul_assoc _ g.P₀, mul_nonsing_inv_cancel_left _ _ u, ← Matrix.mul_assoc (v083616 X), a, Matrix.mul_assoc]
    have := congrFun₂ b i j
    rw [mul_diagonal, diagonal_mul] at this
    exact (sep i j w).mul_right_eq_zero.1 (by linear_combination -this))
  have k := key fun a m => by rw [f.1.1, f.2.2 a m]
  have col : ∀ i j, g.H₀.wt j = 0 → (g.P₀⁻¹ * (v083616 θ * g.P₀)) i j = (Pi.single j 1 : w295602 D.n ℂ) i := fun i j z => by
    have : v083616 θ *ᵥ (g.P₀ *ᵥ Pi.single j 1) = g.P₀ *ᵥ Pi.single j 1 :=
      w225901 (W := LinearMap.eqLocus (v083616 θ).mulVecLin LinearMap.id) (fun a m => funext fun i =>
        (RingHom.map_mulVec (Rat.castHom ℂ) θ a i).symm.trans (by rw [f.2.2 a m]; rfl))
        (t _ fun i w => Pi.single_eq_of_ne (fun e : i = j => w (e ▸ z)) _)
    have := congrFun (congrArg (g.P₀⁻¹ *ᵥ ·) this) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
    rw [← this, mulVec_single_one]; rfl
  generalize hT : g.P₀⁻¹ * (v083616 θ * g.P₀) = T at k col
  have dg : T = diagonal fun i => T i i := Matrix.ext fun i j => by
    by_cases c : i = j
    · rw [c, diagonal_apply_eq]
    rw [diagonal_apply_ne _ c]
    exact by_contra fun z => c (g.H₀.one i j (k i j z) fun w => z (by rw [col i j (k i j z ▸ w), Pi.single_eq_of_ne c]))
  have : g.P₀⁻¹ * (v083616 X * g.P₀) * T = T * (g.P₀⁻¹ * (v083616 X * g.P₀)) := Matrix.ext fun i j => by
    rw [dg, mul_diagonal, diagonal_mul]
    by_cases z : (g.P₀⁻¹ * (v083616 X * g.P₀)) i j = 0
    · rw [z, mul_zero, zero_mul]
    by_cases w : g.H₀.wt i = 0
    · rw [col i i w, col j j (key hX i j z ▸ w), Pi.single_eq_same, Pi.single_eq_same, mul_comm]
    · rw [g.H₀.one i j (key hX i j z) w, mul_comm]
  have := congrArg (g.P₀ * · * g.P₀⁻¹) this
  simp only [← hT, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, Matrix.mul_one, ← w728465] at this
  exact Matrix.map_injective Rat.cast_injective this
theorem v054334 (φ : w119390 p →ₗ[ℚ] ℚ) (α : w427199 n ℚ) (u : w427199 n (w119390 p)) : (w342685 p α * u).map φ = α * u.map φ ∧ (u * w342685 p α).map φ = u.map φ * α := by
  have : ∀ i j w, φ (w342685 p α i j * w) = α i j * φ w := fun i j w => by
    rw [← smul_eq_mul (α i j), ← map_smul]; exact congrArg φ (funext fun q => (Rat.smul_def _ _).symm)
  exact ⟨Matrix.ext fun i j => by simp only [map_apply, mul_apply, map_sum, this],
    Matrix.ext fun i j => by
      simp only [map_apply, mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, this, mul_comm]⟩
theorem w110703 {v : w933418.v921748 p} {m h} (t : w933418.v261831 v 𝔱 m h θ) : w036862 D 𝔱 θ := let ⟨⟨_, k⟩, f, _⟩ := t
  ⟨k.2.1, (isUnit_det_of_right_inverse (w518282 k)).ne_zero, f⟩
theorem w559180 [Fact p.Prime] (h3 : 3 < p) (w482155 : w700457) (g : w837581 D 𝒞) {u : w427199 D.n (w119390 p)} {τ} (h : w138400 𝒞 D.y₀ D.y₀ u τ) (f : w036862 D g.𝔱 θ) :
    u * w342685 p θ = w342685 p θ * u := by
  obtain ⟨-, w, m, l⟩ := h
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have := w665062 g (X := u.map φ) (fun a ha => ?_) f
  · rw [← (v054334 φ θ u).1, ← (v054334 φ θ u).2] at this
    rw [Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)
  obtain ⟨d, A, -, d0, e, -⟩ := w234091.w404253 a a
  have z : (ad D.L ℤ A).map (Int.cast : ℤ → ℚ) = (d : ℚ) • ad D.L ℚ a := (v620471 D.L (Int.castRingHom ℚ) A).trans (by
    rw [← L.w758509, ← e]; rfl)
  have y : ad D.L ℝ D.y₀ *ᵥ w729349 (w684624 A) = 0 := by
    rw [L.w605519, neg_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (w729349 (w684624 A))).mulVecLin)).2 ?_ g.w641148.1.2.2
    rintro _ ⟨b, hb, rfl⟩
    refine funext fun i => ?_
    have := RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ (w684624 A)) b i
    rw [(g.w641148.2.1 _).1 (e ▸ g.𝔱.smul_mem _ ha) b hb, v620471] at this
    exact this.symm.trans (map_zero _)
  rw [← (v054334 φ _ u).1, ← (v054334 φ _ u).2, w472098 h3 ⟨d, _, _, d0, z, z, fun N n0 => w245270.2 ?_⟩ l l]
  rw [w245270.1 (((𝒞.wf _ _ _ _ m).2.2.2.2 N n0 A).1), map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply _ (ad _ _ _),
    v620471, v620471]
  exact congrArg (ad D.L _ · * _) (funext fun i => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 (w482155 D 𝒞 τ _ w m A y N i n0)).symm)

end w581521.w380013.Y
