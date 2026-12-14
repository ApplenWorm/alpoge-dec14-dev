import Mathlib
import P.M35830
import P.M40600

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)

theorem w617669 {n : ℕ} (A : w427199 n ℝ) (z : w295602 n ℝ) : A.map ofReal *ᵥ v337716 z = v337716 (A *ᵥ z) := by
  ext i
  simp [v337716, Matrix.mulVec, dotProduct]

theorem w194928 (D : w063846) (y : w295602 D.n ℝ) : D.w046811 y = (ad D.L ℝ y).map ofReal := by
  ext i j
  simp [w063846.w046811, ad, v337716, Matrix.sum_apply]

theorem w388279 (D : w063846) : ad D.L ℝ (0 : w295602 D.n ℝ) = 0 := by
  simp [ad]

theorem w764274 (D : w063846) (t : w427199 D.n ℝ)
    (ht : ∀ x, t * ad D.L ℝ x = ad D.L ℝ (t *ᵥ x) * t) (w722735 : t *ᵥ D.y₀ = D.y₀)
    (h0 : ∀ ξ : w295602 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0)
    (v : w295602 D.n ℝ) (w573381 : v ∈ D.pp D.y₀) (htv : t *ᵥ v = v) : v = 0 := by
  have h3 : ad D.L ℝ D.y₀ ^ 3 = -ad D.L ℝ D.y₀ := D.mem.1
  have hc : t * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ * t := by
    have := ht D.y₀
    rwa [w722735] at this
  rw [w063846.pp, LinearMap.mem_range] at w573381
  obtain ⟨w, hw⟩ := w573381
  simp only [Matrix.mulVecLin_apply] at hw
  have hAv : ad D.L ℝ D.y₀ *ᵥ (ad D.L ℝ D.y₀ *ᵥ v) = -v := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_three', h3, Matrix.neg_mulVec]
  set u := ad D.L ℝ D.y₀ *ᵥ v with hu
  have w350689 : D.w046811 D.y₀ *ᵥ v337716 v = v337716 u := by rw [w194928, w617669]
  have w158765 : D.w046811 D.y₀ *ᵥ v337716 u = -v337716 v := by
    rw [w194928, w617669, hAv]
    ext i
    simp [v337716]
  have htu : t *ᵥ u = u := by
    rw [hu, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, htv]
  set ξ : w295602 D.n ℂ := (2 : ℂ)⁻¹ • (I • v337716 u + v337716 v) with hξ
  have w000888 : D.w046811 D.y₀ *ᵥ ξ = (2 : ℂ)⁻¹ • (-(I • v337716 v) + v337716 u) := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, w350689, w158765]
    simp
  have w903736 : D.w046811 D.y₀ *ᵥ (D.w046811 D.y₀ *ᵥ ξ) = -ξ := by
    rw [w000888, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, w350689, w158765, hξ]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have w527694 : D.pm D.y₀ *ᵥ ξ = ξ := by
    rw [w063846.pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec,
      w903736, w000888]
    ext i
    simp only [hξ, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(1 / 4 : ℂ) * v337716 v i) * Complex.I_sq
  have hT : t.map ofReal *ᵥ ξ = ξ := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, w617669, w617669, htu, htv]
  have hz := h0 ξ w527694 hT
  ext i
  have hi := congrFun hz i
  simp [hξ, v337716] at hi
  have w795422 := congrArg Complex.re hi
  simpa using w795422

theorem w528884 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : w427199 n ℝ) (w : Fin j → ℝ) :
    (B *ᵥ w) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = w ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem w357455 (D : w063846) (t P : w427199 D.n ℝ) (hI : v601406 D t D.y₀)
    (hW : ∀ W : Submodule ℝ (w295602 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c : ℕ) (β : (Fin 0 → ℂ) →L[ℂ] w295602 D.n ℂ) (χ : (Fin 0 → ℂ) → w295602 D.n ℝ)
    (hch : w151962 c D t D.y₀ (d := 0) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * w825663 D.L ℝ * B = 0) (hA : ∃ A : w427199 j ℝ, P * B = B * A) : P * B = 0 := by
  have h0 : ∀ ξ : w295602 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0 := by
    intro ξ h1 h2
    obtain ⟨a, rfl⟩ := (hch.w370625 ξ).2 ⟨h1, h2⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hfix : ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → v = 0 := fun v w573381 htv =>
    w764274 D t hI.1.1.2 hI.2.2.1 h0 v w573381 htv
  obtain ⟨A, hA⟩ := hA
  have w703229 := hW (LinearMap.range (P * B).mulVecLin) (by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP]
    · rw [hA, ← Matrix.mulVec_mulVec, w528884, hB]
      simp
    · intro v w573381 htv
      rw [hfix v w573381 htv, w388279, Matrix.zero_mulVec]
      exact Submodule.zero_mem _)
  have hz : ∀ u, (P * B) *ᵥ u = 0 := fun u => by
    have hm : (P * B) *ᵥ u ∈ LinearMap.range (P * B).mulVecLin := ⟨u, rfl⟩
    rw [w703229] at hm
    exact (Submodule.mem_bot ℝ).1 hm
  ext i k
  have := congrFun (hz (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem w614055 (D : w063846) (t P : w427199 D.n ℝ) (hI : v601406 D t D.y₀)
    (hW : ∀ W : Submodule ℝ (w295602 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c d : ℕ) (β : (Fin d → ℂ) →L[ℂ] w295602 D.n ℂ) (χ : (Fin d → ℂ) → w295602 D.n ℝ)
    (hch : w151962 c D t D.y₀ (d := d) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * w825663 D.L ℝ * B = 0) (hA : ∃ A : w427199 j ℝ, P * B = B * A) (w982678 : P * B ≠ 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd (w357455 D t P hI hW hP c β χ hch j B hB hA) w982678
  · exact hd


theorem w263444 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : w427199 n ℝ) (v w : Fin j → ℝ) :
    (B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = v ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem w592606 (D : w063846) (i j : Fin D.n) :
    ((D.L.c i).map (Int.cast : ℤ → ℝ) * (D.L.c j).map (Int.cast : ℤ → ℝ)).trace =
      (((D.L.c i * D.L.c j).trace : ℤ) : ℝ) := by
  have h := Matrix.map_mul (L := D.L.c i) (M := D.L.c j) (f := Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom] at h
  rw [← h]
  simp [Matrix.trace, Matrix.diag]

theorem w757975 (D : w063846) (x y : w295602 D.n ℝ) :
    x ⬝ᵥ (w825663 D.L ℝ *ᵥ y) = (ad D.L ℝ x * ad D.L ℝ y).trace := by
  have rhs : (ad D.L ℝ x * ad D.L ℝ y).trace =
      ∑ i, ∑ j, x i * (y j * (((D.L.c i * D.L.c j).trace : ℤ) : ℝ)) := by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, w592606]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [rhs]
  simp only [dotProduct, Matrix.mulVec, w825663, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w864406 (D : w063846) (g : w427199 D.n ℝ) (hg : N.v298013 D g) : gᵀ * w825663 D.L ℝ * g = w825663 D.L ℝ := by
  obtain ⟨hu, hc⟩ := hg
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hinv' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have w437290 : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g⁻¹ := by
    intro x
    calc ad D.L ℝ (g *ᵥ x) = ad D.L ℝ (g *ᵥ x) * (g * g⁻¹) := by rw [hinv, mul_one]
      _ = (ad D.L ℝ (g *ᵥ x) * g) * g⁻¹ := by rw [mul_assoc]
      _ = g * ad D.L ℝ x * g⁻¹ := by rw [← hc x]
  have w365541 : ∀ x y, x ⬝ᵥ ((gᵀ * w825663 D.L ℝ * g) *ᵥ y) = x ⬝ᵥ (w825663 D.L ℝ *ᵥ y) := by
    intro x y
    rw [← w263444, w757975, w757975, w437290, w437290]
    have e : g * ad D.L ℝ x * g⁻¹ * (g * ad D.L ℝ y * g⁻¹) = g * (ad D.L ℝ x * ad D.L ℝ y) * g⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc g⁻¹ g, hinv', one_mul]
    rw [e, Matrix.trace_mul_cycle, hinv', one_mul]
  ext a b
  have := w365541 (Pi.single a 1) (Pi.single b 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem w328631 (D : w063846) (g : w427199 D.n ℝ) (hg : N.v298013 D g) (y : w295602 D.n ℝ) :
    gᵀ * D.w569409 (g *ᵥ y) * g = D.w569409 y := by
  have hk := w864406 D g hg
  have w437290 : ad D.L ℝ (g *ᵥ y) * g = g * ad D.L ℝ y := (hg.2 y).symm
  have hA2 : ad D.L ℝ (g *ᵥ y) ^ 2 * g = g * ad D.L ℝ y ^ 2 := by
    calc ad D.L ℝ (g *ᵥ y) ^ 2 * g = ad D.L ℝ (g *ᵥ y) * (ad D.L ℝ (g *ᵥ y) * g) := by rw [pow_two, mul_assoc]
      _ = ad D.L ℝ (g *ᵥ y) * (g * ad D.L ℝ y) := by rw [w437290]
      _ = (ad D.L ℝ (g *ᵥ y) * g) * ad D.L ℝ y := by rw [mul_assoc]
      _ = (g * ad D.L ℝ y) * ad D.L ℝ y := by rw [w437290]
      _ = g * ad D.L ℝ y ^ 2 := by rw [mul_assoc, pow_two]
  have h2 : (1 + (2 : ℝ) • ad D.L ℝ (g *ᵥ y) ^ 2) * g = g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA2]
  simp only [w063846.w569409, mul_neg, neg_mul, neg_inj, mul_assoc]
  rw [h2]
  simp only [← mul_assoc]
  rw [hk]


theorem w726800 (hG : w041642) (D : w063846) (x : w295602 D.n ℝ) (hx : x ∈ D.X) (hx' : N.w456816 D D.y₀ *ᵥ x ∈ D.X)
    (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ) (hB : B.rank = j) :
    w113447 (D.w569409 D.y₀) B ^ 2 ≤ w113447 (D.w569409 x) B * w113447 (D.w569409 (N.w456816 D D.y₀ *ᵥ x)) B ∧
    (w113447 (D.w569409 x) B * w113447 (D.w569409 (N.w456816 D D.y₀ *ᵥ x)) B ≤ w113447 (D.w569409 D.y₀) B ^ 2 →
      ∃ A : w427199 j ℝ, (L.w178655 D.L D.y₀ * L.w178655 D.L x) * B = B * A) := by
  have hy : D.y₀ ∈ w715738 D.L := D.mem
  have hxp : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hx
  have w778419 : N.w456816 D D.y₀ *ᵥ x ∈ w715738 D.L := connectedComponentIn_subset _ _ hx'
  have w962639 : (L.w178655 D.L D.y₀ * L.w178655 D.L x) * (L.w178655 D.L x * L.w178655 D.L D.y₀) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (L.w178655 D.L x) (L.w178655 D.L x), L.w310680 hxp.1, one_mul, L.w310680 hy.1]
  have hinv : (L.w178655 D.L D.y₀ * L.w178655 D.L x)⁻¹ = L.w178655 D.L x * L.w178655 D.L D.y₀ := Matrix.inv_eq_right_inv w962639
  have h1 : D.w569409 D.y₀ * (L.w178655 D.L D.y₀ * L.w178655 D.L x) = D.w569409 x := by
    have q := w240050.w347935.v385319 (L := D.L) (x := x) (y := D.y₀) hxp
    show L.w814766 D.L D.y₀ * (L.w178655 D.L D.y₀ * L.w178655 D.L x) = L.w814766 D.L x
    rw [← q]
    simp only [mul_assoc]
    rw [← mul_assoc (L.w178655 D.L D.y₀) (L.w178655 D.L D.y₀), L.w310680 hy.1, one_mul, L.w310680 hxp.1, mul_one]
  have htx : L.w178655 D.L (L.w178655 D.L D.y₀ *ᵥ x) = L.w178655 D.L D.y₀ * L.w178655 D.L x * L.w178655 D.L D.y₀ :=
    L.w954675.w178655 (L.w582246 hy.1) (L.w310680 hy.1)
  have h2 : D.w569409 D.y₀ * (L.w178655 D.L x * L.w178655 D.L D.y₀) = D.w569409 (N.w456816 D D.y₀ *ᵥ x) := by
    have q := w240050.w347935.v385319 (L := D.L) (x := N.w456816 D D.y₀ *ᵥ x) (y := D.y₀) w778419
    show L.w814766 D.L D.y₀ * (L.w178655 D.L x * L.w178655 D.L D.y₀) = L.w814766 D.L (L.w178655 D.L D.y₀ *ᵥ x)
    have q' : L.w814766 D.L (L.w178655 D.L D.y₀ *ᵥ x) * (L.w178655 D.L (L.w178655 D.L D.y₀ *ᵥ x) * L.w178655 D.L D.y₀) =
      L.w814766 D.L D.y₀ := q
    rw [← q', htx]
    simp only [mul_assoc]
    rw [← mul_assoc (L.w178655 D.L D.y₀) (L.w178655 D.L D.y₀), L.w310680 hy.1, one_mul,
      ← mul_assoc (L.w178655 D.L x) (L.w178655 D.L x), L.w310680 hxp.1, one_mul, L.w310680 hy.1, mul_one]
  have hQ : (D.w569409 D.y₀).PosDef := hy.2
  have w403273 : (D.w569409 D.y₀ * (L.w178655 D.L D.y₀ * L.w178655 D.L x)).PosDef := by rw [h1]; exact hxp.2
  have g := hG D.n j (D.w569409 D.y₀) (L.w178655 D.L D.y₀ * L.w178655 D.L x) B hQ w403273 hB
  rw [hinv, h1, h2] at g
  exact g

end w581521.w926680
