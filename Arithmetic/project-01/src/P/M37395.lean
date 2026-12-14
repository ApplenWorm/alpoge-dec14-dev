import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.w449001
open Matrix Complex ComplexConjugate

variable {g : ℕ}

def v458770 (R : Type) [Ring R] (g : ℕ) : w810138.v460876 g R := diagonal (Sum.elim (fun _ => -1) (fun _ => 1))

theorem w559290 (R : Type) [Ring R] : v458770 R g * v458770 R g = 1 := by
  unfold v458770; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; cases i <;> simp

theorem w488746 (R : Type) [Ring R] : (v458770 R g)ᵀ = v458770 R g := diagonal_transpose _

theorem w596394 (R : Type) [Ring R] : v930430 R (v458770 ℤ g) = v458770 R g := by
  unfold v930430 v458770; rw [diagonal_map (by simp)]; congr 1; funext i; cases i <;> simp

theorem w177482 (R : Type) [CommRing R] : v458770 R g * J (Fin g) R * v458770 R g = -J (Fin g) R := by
  unfold v458770; ext (i | i) (j | j) <;> simp [Matrix.J, diagonal_mul, mul_diagonal]

def v687841 (w : w810138.w613553 g → ℚ) : w810138.w613553 g → ℚ := Sum.elim (fun j => -w (.inl j)) (fun j => w (.inr j))

theorem w928654 (z : ℂ) : conj (w810138.ex z) = w810138.ex (-conj z) := by
  unfold w810138.ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem w881410 (z : ℂ) : w810138.ex (-z) = (w810138.ex z)⁻¹ := by
  unfold w810138.ex; rw [← Complex.exp_neg]; congr 1; ring

theorem w939614 {z : ℂ} (h : conj z = z) : conj (w810138.ex z) = (w810138.ex z)⁻¹ := by
  rw [w928654, h, w881410]

theorem w130973 (τ : w810138.w300491 g) (w : w810138.w613553 g → ℚ) : w810138.w456816 (-(τ.map conj)) (v687841 w) = conj (w810138.w456816 τ w) := by
  unfold w810138.w456816
  rw [Complex.conj_tsum]
  congr 1; funext n
  dsimp only
  rw [w928654]
  congr 1
  simp only [v687841, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_add, map_div₀, map_sum, map_mul, map_neg, map_intCast, map_ratCast, map_ofNat,
    Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_sub]
  ring

theorem w253302 (τ : w810138.w300491 g) : (-(τ.map conj)).map re = -(τ.map re) := by ext; simp
theorem w207598 (τ : w810138.w300491 g) : (-(τ.map conj)).map im = τ.map im := by ext; simp

theorem w082334 {τ : w810138.w300491 g} (h : τ ∈ w810138.w499241 g) : -(τ.map conj) ∈ w810138.w499241 g := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold Matrix.IsSymm at h1 ⊢
    rw [transpose_neg, ← transpose_map, h1]
  · rw [w207598]; exact h.2

theorem w810796 (τ : w810138.w300491 g) : w810138.w040329 (-(τ.map conj)) = -(v458770 ℝ g * w810138.w040329 τ * v458770 ℝ g) := by
  unfold w810138.w040329; rw [w253302, w207598]
  unfold v458770
  ext (i | i) (j | j) <;> simp [diagonal_mul, mul_diagonal]

theorem w904567 {N : ℕ} {A B : w810138.v460876 g ℤ} (h : w810138.w217070 N A B) (X Y : w810138.v460876 g ℤ) :
    w810138.w217070 N (X * A * Y) (X * B * Y) := by
  intro i j
  have e : X * A * Y - X * B * Y = X * (A - B) * Y := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  simp only [mul_apply]
  apply Finset.dvd_sum; intro k _
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum; intro l _
  exact Dvd.dvd.mul_left (h l k) _

theorem w302595 {N : ℕ} {A B : w810138.v460876 g ℤ} (h : w810138.w217070 N A B) : w810138.w217070 N (-A) (-B) := by
  intro i j
  rw [show -A - -B = -(A - B) by abel, Matrix.neg_apply]
  exact (dvd_neg).mpr (h i j)

theorem w472204 (N : ℕ) (v : w810138.w613553 g → ℤ) :
    (fun i => (((v458770 ℤ g *ᵥ v) i : ℤ) : ℚ) / (N : ℚ)) = v687841 (fun i => ((v i : ℤ) : ℚ) / (N : ℚ)) := by
  funext i; cases i <;> simp [v687841, v458770, mulVec_diagonal, neg_div]

theorem w806581 {σ σ₀ : ℂ ≃+* ℂ} (hc : ∀ z, σ₀ z = conj (σ (conj z))) {τ : w810138.w300491 g}
    {u : ℕ → w810138.v460876 g ℤ} (m : w810138.w180751 σ₀ τ τ u) :
    w810138.w180751 σ (-(τ.map conj)) (-(τ.map conj)) (fun N => v458770 ℤ g * u N * v458770 ℤ g) where
  src := w082334 m.src
  tgt := w082334 m.src
  w555095 N N' h0 hd := w904567 (m.w555095 N N' h0 hd) _ _
  mul N hN := by
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    obtain ⟨k, hk, hk'⟩ := m.mul N hN
    refine ⟨k, ?_, ?_⟩
    · rw [hs, w939614 (by simp), map_inv₀, hk, map_inv₀, w939614 (by simp), inv_inv]
    · have e1 : (v458770 ℤ g * u N * v458770 ℤ g)ᵀ * J (Fin g) ℤ * (v458770 ℤ g * u N * v458770 ℤ g) =
          -(v458770 ℤ g * ((u N)ᵀ * J (Fin g) ℤ * u N) * v458770 ℤ g) := by
        rw [transpose_mul, transpose_mul, w488746]
        have e2 : v458770 ℤ g * ((u N)ᵀ * v458770 ℤ g) * J (Fin g) ℤ * (v458770 ℤ g * u N * v458770 ℤ g) =
            v458770 ℤ g * (u N)ᵀ * (v458770 ℤ g * J (Fin g) ℤ * v458770 ℤ g) * u N * v458770 ℤ g := by
          simp only [Matrix.mul_assoc]
        rw [e2, w177482]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have w694113 : -(v458770 ℤ g * (k • J (Fin g) ℤ) * v458770 ℤ g) = k • J (Fin g) ℤ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, w177482, smul_neg, neg_neg]
      rw [e1, ← w694113]
      exact w302595 (w904567 hk' _ _)
  val := by
    obtain ⟨κ, hκ, w573381⟩ := m.val
    refine ⟨conj κ, by simpa using hκ, fun N N' hN' hd y => ?_⟩
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    have hy : y = v458770 ℤ g *ᵥ (v458770 ℤ g *ᵥ y) := by rw [mulVec_mulVec, w559290, one_mulVec]
    have hu : (v458770 ℤ g * u N' * v458770 ℤ g) *ᵥ y = v458770 ℤ g *ᵥ (u N' *ᵥ (v458770 ℤ g *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have l1 : (fun i => ((y i : ℤ) : ℚ) / (N : ℚ)) = v687841 (fun i => (((v458770 ℤ g *ᵥ y) i : ℤ) : ℚ) / (N : ℚ)) := by
      conv_lhs => rw [hy]
      exact w472204 N _
    rw [hu, w472204, l1, w130973, hs, Complex.conj_conj, w573381 N N' hN' hd, map_mul, w130973]

theorem w305434 {κ ι μ : Type} [Fintype ι] (n : ℕ+) (a : Matrix κ ι w872523.w603599) (b : Matrix ι μ w872523.w603599) :
    w872523.w293067 n (a * b) = w872523.w293067 n a * w872523.w293067 n b := by
  ext i j; simp [w872523.w293067, mul_apply]

theorem w393610 {κ ι : Type} (n : ℕ+) (a : Matrix κ ι ℤ) : w872523.w293067 n (v930430 w872523.w603599 a) = v930430 (ZMod n) a := by
  ext i j; simp [w872523.w293067, v930430]

end w872523.P.w449001

open Matrix ComplexConjugate w872523.P.w449001 in
theorem w872523.P.w783170 : w872523.w014681 := by
  intro k ι _ _ L c hc hL
  obtain ⟨h, τ, E, φ, hh, hτ, hE, w513829, hj, hm⟩ := hL
  refine ⟨h, -(τ.map conj), -E, fun i => φ i * v458770 ℤ h, hh, w082334 hτ, by rw [transpose_neg, hE], ?_, ?_, ?_⟩
  · have e : ∀ i, (w872523.v930430 ℚ (φ i * v458770 ℤ h))ᵀ * -E * w872523.v930430 ℚ (φ i * v458770 ℤ h) =
        -(v458770 ℚ h * ((w872523.v930430 ℚ (φ i))ᵀ * E * w872523.v930430 ℚ (φ i)) * v458770 ℚ h) := by
      intro i; rw [w872523.w099627, w596394, transpose_mul, w488746]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, w513829,
      w177482, neg_neg]
  · intro i
    dsimp only
    rw [show (L.w199037 c).j = -L.j from rfl]
    rw [w872523.w099627, w596394, w810796, neg_neg]
    have e := hj i
    calc w872523.v930430 ℝ (φ i) * v458770 ℝ h * (v458770 ℝ h * w810138.w040329 τ * v458770 ℝ h)
        = -(w872523.v930430 ℝ (φ i) * -w810138.w040329 τ) * v458770 ℝ h := by
          rw [Matrix.mul_neg, neg_neg]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (w872523.v930430 ℝ (φ i)) (v458770 ℝ h) (v458770 ℝ h), w559290, Matrix.mul_one]
      _ = -L.j * (w872523.v930430 ℝ (φ i) * v458770 ℝ h) := by
          rw [e]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, ⟨u', w062960, hrd⟩, hu⟩ := hm (c σ)
    refine ⟨w872523.v930430 w872523.w603599 (v458770 ℤ h) * u * w872523.v930430 w872523.w603599 (v458770 ℤ h), ⟨fun N => v458770 ℤ h * u' N * v458770 ℤ h, w806581 (hc σ) w062960, ?_⟩, ?_⟩
    · intro N
      rw [w305434, w305434, w393610, hrd N]
      dsimp only
      rw [w872523.w099627, w872523.w099627]
    · intro i
      dsimp only
      rw [show (L.w199037 c).ρ σ = L.ρ (c σ) from rfl]
      rw [w872523.w099627, w596394]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (w872523.v930430 w872523.w603599 (φ i)) (v458770 w872523.w603599 h) (v458770 w872523.w603599 h), w559290, Matrix.mul_one, hu i]
