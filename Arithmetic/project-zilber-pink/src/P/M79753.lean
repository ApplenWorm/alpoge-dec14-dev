import Mathlib
import P.M94191

set_option autoImplicit false
noncomputable section
namespace w581521.w704916
open Matrix
open w933418 (v083616)

section
variable {n : ℕ} (L : w148367 n) {R : Type} [CommRing R]

theorem w079082 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem w480297 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := by
  simp [ad, sub_smul, Finset.sum_sub_distrib]

theorem w850598 (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem w556168 (i j a b : Fin n) :
    ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) =
      ∑ m, ((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R) - ∑ m, ((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R) := by
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [← h']

theorem w887253 {M : Type} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → M) :
    ∑ k, ∑ i, ∑ j, F k i j = ∑ i, ∑ j, ∑ k, F k i j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem w013220 (z x : Fin n → R) :
    ad L R (ad L R z *ᵥ x) = ad L R z * ad L R x - ad L R x * ad L R z := by
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    mulVec, dotProduct, smul_eq_mul]
  have e1 : ∀ m, (∑ i, z i * ((L.c i a m : ℤ) : R)) * (∑ j, x j * ((L.c j m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ m, (∑ j, x j * ((L.c j a m : ℤ) : R)) * (∑ i, z i * ((L.c i m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have w694113 : ∀ k, (∑ j, (∑ i, z i * ((L.c i k j : ℤ) : R)) * x j) * ((L.c k a b : ℤ) : R) =
      ∑ i, ∑ j, z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R)) := by
    intro k; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2, w694113]
  rw [w887253 (fun k i j => z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R))),
    w887253 (fun m i j => z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R))),
    w887253 (fun m i j => z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, w556168]
end

section
variable {n : ℕ} (L : w148367 n)

theorem w962970 (R : Type) [CommRing R] : ad L R (0 : Fin n → R) = 0 := by simp [ad]

theorem w586883 (Z : Fin n → ℂ) (h3 : ad L ℂ Z ^ 3 = 0) : Lie.v298013 L (Lie.w100606 L Z) := by
  unfold Lie.w100606
  set D := ad L ℂ Z with hD
  have d3 : D * (D * D) = 0 := by rw [← h3, pow_succ, pow_two, mul_assoc]
  have w092027 : ∀ X : w427199 n ℂ, D * (D * (D * X)) = 0 := fun X => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc D D D, d3, zero_mul]
  have w484735 : D * D * D = 0 := by rw [mul_assoc, d3]
  have w573381 : ∀ y, ad L ℂ (D *ᵥ y) = D * ad L ℂ y - ad L ℂ y * D := fun y => w013220 L Z y
  constructor
  · refine ⟨⟨1 + D + (2:ℂ)⁻¹ • D ^ 2, 1 - D + (2:ℂ)⁻¹ • D ^ 2, ?_, ?_⟩, rfl⟩ <;>
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc, d3, w092027, smul_zero, mul_zero, zero_mul, add_zero] <;> module
  · intro x
    have h0 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ x))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, w484735, zero_mulVec, w962970]
    have h1 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ (D *ᵥ x)))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, w484735, zero_mul, zero_mulVec, w962970]
    rw [w573381, w573381, w573381] at h0
    rw [w573381, w573381, w573381, w573381] at h1
    have a3 : D * (D * (ad L ℂ x * D)) = D * (ad L ℂ x * (D * D)) := by
      have e : (3:ℂ) • (D * (ad L ℂ x * (D * D)) - D * (D * (ad L ℂ x * D))) = 0 := by
        rw [← h0]; simp only [mul_sub, sub_mul, mul_assoc, d3, w092027, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact (sub_eq_zero.mp e).symm
    have w485701 : D * (D * (ad L ℂ x * (D * D))) = 0 := by
      have e : (6:ℂ) • (D * (D * (ad L ℂ x * (D * D)))) = 0 := by
        rw [← h1]; simp only [mul_sub, sub_mul, mul_assoc, d3, w092027, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact e
    have w507285 : (1 + D + (2:ℂ)⁻¹ • D ^ 2) *ᵥ x = x + D *ᵥ x + (2:ℂ)⁻¹ • (D *ᵥ (D *ᵥ x)) := by
      rw [add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
    rw [w507285, w079082, w079082, w850598, w573381, w573381, w573381]
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_sub, smul_add, mul_assoc, d3, w092027, w485701, a3, smul_zero, mul_zero, zero_mul]
    module
end

section
theorem w134717 {N : ℕ} (L : w148367 N) {R : Type} [CommRing R] (g : w427199 N R) (hg : Lie.v298013 L g) :
    Lie.v298013 L g⁻¹ := by
  obtain ⟨hu, hc⟩ := hg
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hu
  have e : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu, fun x => ?_⟩
  have h1 := hc (g⁻¹ *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at h1
  calc g⁻¹ * ad L R x = g⁻¹ * (ad L R x * g) * g⁻¹ := by simp only [mul_assoc, e, mul_one]
    _ = g⁻¹ * (g * ad L R (g⁻¹ *ᵥ x)) * g⁻¹ := by rw [h1]
    _ = ad L R (g⁻¹ *ᵥ x) * g⁻¹ := by simp only [← mul_assoc, e', one_mul]

theorem w433621 (m : ℕ) : w476069.v364617 m (⊤ : Subring ℂ) :=
  ⟨((m.factorial : ℂ))⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m)⟩

theorem w850179 (hR : w476069.w243048) (hA : w476069.w781405) {N l : ℕ} (H : w692049.w555103 N l) (hs : w476069.Std H) :
    ∃ S : Finset (w427199 N ℚ), ∀ g : w427199 N ℂ, Lie.v298013 H.L g → ∃ δ ∈ S, ∃ k ∈ w476069.G H ⊤ ⊤, g = k * v083616 δ := by
  classical
  obtain ⟨c, -, hc⟩ := hR N l H hs
  obtain ⟨c', -, hc'⟩ := hA N l H hs
  obtain ⟨𝒟, -, w438711⟩ := hc' ⊤
  refine ⟨𝒟.image fun δ => ((c'.factorial : ℚ)) • (δ.map (Int.cast : ℤ → ℚ))⁻¹, fun g hg => ?_⟩
  obtain ⟨δ, ⟨hδ, k, hk, e⟩, -⟩ := (w438711 ℂ (w433621 c') g⁻¹).mp (w134717 H.L g hg)
  obtain ⟨hKG, hG, -⟩ := hc ⊤ ℂ ⊤ (w433621 c)
  rw [hKG] at hk
  obtain ⟨-, -, k', hk', hkk'⟩ := hG k hk
  have w168132 : k' * k = 1 := mul_eq_one_comm.mp hkk'
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg.1
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  set w496545 : w427199 N ℚ := δ.map (Int.cast : ℤ → ℚ) with w633327
  have hC : w496545.map (Rat.cast : ℚ → ℂ) = δ.map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [w633327]
  set f : ℂ := (c'.factorial : ℂ) with hf
  have w029106 : f ≠ 0 := by rw [hf]; exact_mod_cast Nat.factorial_ne_zero c'
  have hB : δ.map (Int.cast : ℤ → ℂ) * (k * g) = f • 1 := by
    rw [← mul_assoc, ← e, smul_mul_assoc, e']
  have w591501 : (δ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ w029106 this.symm
  have w223737 : IsUnit w496545.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => w591501 ?_
    have hm := RingHom.map_det (Rat.castHom ℂ) w496545
    rw [RingHom.mapMatrix_apply, Rat.coe_castHom, hC] at hm
    rw [← hm, h0, Rat.cast_zero]
  refine ⟨(c'.factorial : ℚ) • w496545⁻¹, Finset.mem_image.mpr ⟨δ, hδ, rfl⟩, k', hk', ?_⟩
  have hq : v083616 ((c'.factorial : ℚ) • w496545⁻¹) = k * g := by
    have hu : IsUnit (δ.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr w591501
    have h2 : δ.map (Int.cast : ℤ → ℂ) * v083616 ((c'.factorial : ℚ) • w496545⁻¹) = f • 1 := by
      have : v083616 ((c'.factorial : ℚ) • w496545⁻¹) = f • (w496545⁻¹).map (Rat.cast : ℚ → ℂ) := by
        ext i j; simp [v083616, hf]
      have hmul : (w496545 * w496545⁻¹).map (Rat.castHom ℂ) = w496545.map (Rat.castHom ℂ) * (w496545⁻¹).map (Rat.castHom ℂ) :=
        Matrix.map_mul
      rw [Matrix.mul_nonsing_inv _ w223737, Matrix.map_one _ (map_zero _) (map_one _)] at hmul
      simp only [Rat.coe_castHom] at hmul
      rw [this, mul_smul_comm, ← hC, ← hmul]
    calc v083616 ((c'.factorial : ℚ) • w496545⁻¹) = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * v083616 ((c'.factorial : ℚ) • w496545⁻¹)) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * (k * g)) := by rw [h2, hB]
      _ = k * g := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [hq, ← mul_assoc, w168132, one_mul]
end

section
variable {N l : ℕ} (H : w692049.w555103 N l) {R : Type} [CommRing R] (μ : Fin l → ℤ)

def w961310 (g : w427199 N R) : Prop := ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ

variable {H μ}

theorem w258171 {g h : w427199 N R} (hg : w961310 H μ g) (hh : w961310 H μ h) : w961310 H μ (g * h) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk), hh k j (right_ne_zero_of_mul hk)]

theorem w278531 {g h : w427199 N R} (hg : w961310 H μ g) (hh : w961310 H μ h) : w961310 H μ (g + h) := by
  intro i j hij
  by_cases hgij : g i j = 0
  · exact hh i j (by simpa [hgij] using hij)
  · exact hg i j hgij

theorem w273744 (a : R) {g : w427199 N R} (hg : w961310 H μ g) : w961310 H μ (a • g) := by
  intro i j hij
  exact hg i j (right_ne_zero_of_mul (by simpa using hij))

theorem w736548 (d : Fin N → R) : w961310 H μ (diagonal d) := by
  intro i j hij
  by_cases e : i = j
  · rw [e]
  · exact absurd (diagonal_apply_ne d e) hij

theorem w702507 : w961310 H μ (1 : w427199 N R) := by
  rw [← diagonal_one]; exact w736548 _

theorem w078480 (L : w148367 N) (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

theorem w048294 (i : Fin N) (hi : H.wt i ⬝ᵥ μ = 0) : w961310 H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [w078480, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.w779923 i j k hc, add_dotProduct, hi, zero_add]

variable (H μ R) in
def w832056 : Submonoid (w427199 N R) where
  carrier := {g | w961310 H μ g}
  one_mem' := w702507
  mul_mem' := w258171

theorem w762163 (Λ : w476069.v574918 l) (A : Subring R) (hΛ : ∀ v ∈ Λ, v ⬝ᵥ μ = 0) :
    w476069.G H Λ A ≤ w832056 H R μ := by
  unfold w476069.G w476069.T w476069.U
  refine sup_le (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro g ⟨ν, u, -, -, rfl⟩
    unfold w692049.w555103.w857491
    exact w736548 _
  · rintro g ⟨i, -, w552620, a, -, rfl⟩
    have h0 := w048294 (R := R) i (hΛ _ w552620)
    unfold w476069.x
    exact w278531 (w278531 w702507 (w273744 _ h0)) (w273744 _ (show w961310 H μ (ad H.L R (Pi.single i 1) ^ 2) by rw [pow_two]; exact w258171 h0 h0))

theorem w789133 {Λ Λ' : w476069.v574918 l} (h : Λ ≤ Λ') (A : Subring R) : w476069.G H Λ A ≤ w476069.G H Λ' A := by
  unfold w476069.G w476069.U
  refine sup_le_sup_left (Submonoid.closure_mono ?_) _
  rintro g ⟨i, h1, h2, w433116⟩
  exact ⟨i, h1, h h2, w433116⟩

theorem w491314 (A : Subring R) (g : w427199 N R) (hg : g ∈ w476069.G H (w476069.w095070 ⊤ μ) A) :
    g ∈ w476069.G H ⊤ A ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := by
  refine ⟨w789133 le_top A hg, w762163 (w476069.w095070 ⊤ μ) A ?_ hg⟩
  intro v w573381
  have := (AddSubgroup.mem_inf.mp w573381).2
  simpa using this
end

section
theorem w399924 {N : ℕ} {k : Type} [CommRing k] (g : w427199 N k) (Q : MvPolynomial (Fin N) ℤ) (y : Fin N → k) :
    MvPolynomial.eval y (w582664 (Int.castRingHom k) g Q) = MvPolynomial.aeval (g *ᵥ y) Q := by
  unfold w582664
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    simp [mulVec, dotProduct, Matrix.map_apply, map_sum]

theorem w587902 {N : ℕ} {k : Type} [Field k] [Infinite k] (g : w427199 N k) (Q : MvPolynomial (Fin N) ℤ) :
    w582664 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q ↔
      ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q := by
  have hm : ∀ y, MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom k) Q) = MvPolynomial.aeval y Q := by
    intro y; rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; congr 1
  constructor
  · intro h y
    rw [← w399924, h, hm]
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [w399924, hm, h]

theorem w494226 {c c' : ℕ} (h : c ≤ c') {R : Type} [CommRing R] {A : Subring R} (hc : w476069.v364617 c' A) : w476069.v364617 c A := by
  obtain ⟨b, hb, e⟩ := hc
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  refine ⟨b * m, A.mul_mem hb (natCast_mem A m), ?_⟩
  rw [hm, Nat.cast_mul] at e
  rw [← e]; ring

theorem w125997 (hR : w476069.w243048) (hI : w476069.w763814) {N l : ℕ} (H : w692049.w555103 N l) (hs : w476069.Std H) :
    ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)), ∀ (k : Type) [Field k] [Infinite k], w476069.v364617 c (⊤ : Subring k) →
      ∀ g ∈ w476069.G H ⊤ (⊤ : Subring k), Lie.v298013 H.L g ∧
        ∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, w009678⟩ := hI N l H hs
  obtain ⟨𝒬, w384668⟩ := w009678 ⊤
  refine ⟨max c1 c2, 𝒬, fun k _ _ w112801 g hg => ?_⟩
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ (w494226 (le_max_left _ _) w112801)
  refine ⟨(hG g hg).1, fun Q hQ => (w587902 g Q).mpr fun y => ?_⟩
  exact (w384668 k (w494226 (le_max_right _ _) w112801)).1 Q hQ g (hKG ▸ hg) y
end

section
variable {N l : ℕ} {H : w692049.w555103 N l} {R : Type} [CommRing R] {μ : Fin l → ℤ}

variable (H μ) in
def w706374 (X : w427199 N R) : Prop := ∀ i j, X i j ≠ 0 → H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ

theorem w589613 : w706374 H μ (0 : w427199 N R) := fun _ _ h => absurd rfl h

theorem w266177 {X Y : w427199 N R} (hX : w706374 H μ X) (hY : w706374 H μ Y) : w706374 H μ (X + Y) := by
  intro i j hij
  by_cases h : X i j = 0
  · exact hY i j (by simpa [h] using hij)
  · exact hX i j h

theorem w238777 (a : R) {X : w427199 N R} (hX : w706374 H μ X) : w706374 H μ (a • X) :=
  fun i j hij => hX i j (right_ne_zero_of_mul (by simpa using hij))

theorem w005519 {X Y : w427199 N R} (hX : w706374 H μ X) (hY : w706374 H μ Y) : w706374 H μ (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (hY k j (right_ne_zero_of_mul hk)).trans (hX i k (left_ne_zero_of_mul hk))

theorem w019192 {g X : w427199 N R} (hg : w961310 H μ g) (hX : w706374 H μ X) : w706374 H μ (g * X) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk)]; exact hX k j (right_ne_zero_of_mul hk)

theorem w374151 {g X : w427199 N R} (hX : w706374 H μ X) (hg : w961310 H μ g) : w706374 H μ (X * g) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [← hg k j (right_ne_zero_of_mul hk)]; exact hX i k (left_ne_zero_of_mul hk)

theorem w673307 (i : Fin N) (hi : 0 < H.wt i ⬝ᵥ μ) : w706374 H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [w078480, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.w779923 i j k hc, add_dotProduct]; linarith

theorem w524935 (A : Subring R) (Λ : w476069.v574918 l) (ν : Fin l → ℤ) (u : w427199 N R) (hu : u ∈ w476069.w938593 H Λ A ν) :
    w706374 H ν (u - 1) := by
  unfold w476069.w938593 w476069.U at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, -, ⟨-, hpos⟩, a, -, rfl⟩ := hx
    have h0 := w673307 (R := R) (μ := ν) (H := H) i hpos
    unfold w476069.x
    rw [show ∀ (X : w427199 N R) (b : R), 1 + a • X + b • X ^ 2 - 1 = a • X + b • (X * X) from
      fun X b => by rw [pow_two]; abel]
    exact w266177 (w238777 _ h0) (w238777 _ (w005519 h0 h0))
  | one => simpa using (w589613 : w706374 H ν (0 : w427199 N R))
  | mul x y _ _ hx hy =>
    rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
    exact w266177 (w266177 hx hy) (w005519 hx hy)

theorem w992024 (hx : ∀ i, H.wt i ≠ 0 → ∀ a b : R, w476069.x H i a * w476069.x H i b = w476069.x H i (a + b))
    (A : Subring R) (Λ : w476069.v574918 l) (ν : Fin l → ℤ) (u : w427199 N R) (hu : u ∈ w476069.w938593 H Λ A ν) :
    ∃ v ∈ w476069.w938593 H Λ A ν, v * u = 1 := by
  unfold w476069.w938593 w476069.U at hu ⊢
  induction hu using Submonoid.closure_induction with
  | mem x hx' =>
    obtain ⟨i, hi, hΨ, a, ha, rfl⟩ := hx'
    refine ⟨w476069.x H i (-a), Submonoid.subset_closure ⟨i, hi, hΨ, -a, A.neg_mem ha, rfl⟩, ?_⟩
    rw [hx i hi, neg_add_cancel]
    simp [w476069.x]
  | one => exact ⟨1, one_mem _, one_mul 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v1, hv1, e1⟩ := hx
    obtain ⟨v2, w291978, e2⟩ := hy
    exact ⟨v2 * v1, mul_mem w291978 hv1, by rw [mul_assoc, ← mul_assoc v1, e1, one_mul, e2]⟩

theorem w593143 (ν : Fin l → ℤ) (g : w427199 N R) (hg : w961310 H ν g) (hu : IsUnit g.det) :
    IsUnit (w476069.lead H ν g) := by
  classical
  have e := Matrix.twoBlockTriangular_det g (fun i => 0 ≤ H.wt i ⬝ᵥ ν) (fun i hi j hj => by
    by_contra h
    exact hi (hg i j h ▸ hj))
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem w459178 (hR : w476069.w243048) (hB : w476069.w710439) (H : w692049.w555103 N l) (hs : w476069.Std H) :
    ∃ c : ℕ, ∀ (k : Type) [Field k], w476069.v364617 c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : w427199 N k),
      g ∈ w476069.G H ⊤ (⊤ : Subring k) → w961310 H μ g → g ∈ w476069.G H (w476069.w095070 ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, w009678⟩ := hB N l H hs
  refine ⟨max c1 c2, fun k _ w112801 μ g hg hgr => ?_⟩
  have w656333 := w494226 (le_max_left _ _) w112801
  have w927031 := w494226 (le_max_right _ _) w112801
  obtain ⟨-, w417284, hx1⟩ := hc1 ⊤ k ⊤ w656333
  obtain ⟨-, w137131, -⟩ := hc1 (w476069.w095070 ⊤ μ) k ⊤ w656333
  obtain ⟨w760305, -, g', -, hgg'⟩ := w417284 g hg
  have w557112 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, w566702⟩ := (w009678 ⊤ k w927031 μ g w760305).2 inferInstance hg (w593143 μ g hgr w557112)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, w476069.x H i a * w476069.x H i b = w476069.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, w573381, w411760⟩ := w992024 hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp w411760
  obtain ⟨-, -, m', hm', hmm'⟩ := w137131 m hm
  have w690053 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have w147096 : w961310 H μ m' := (w491314 ⊤ m' hm').2
  have w577635 : w706374 H (-μ) (u - 1) := w524935 ⊤ ⊤ (-μ) u hu
  have w403388 : w706374 H μ (v - 1) := w524935 ⊤ ⊤ μ v w573381
  have w955374 : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [w566702]; simp only [mul_assoc]
  have w561988 : w706374 H μ (g * (v - 1) * m') := w374151 (w019192 hgr w403388) w147096
  have e : u = g * m' + g * (v - 1) * m' := by rw [w955374]; noncomm_ring
  have hg' : w961310 H μ (g * m') := w258171 hgr w147096
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := w577635 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := w561988 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, w690053, mul_one]
  rw [this]; exact hm
end

def w350810 : Prop := ∀ N l (H : w692049.w555103 N l), w476069.Std H → ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k],
  w476069.v364617 c (⊤ : Subring k) → ∀ ψ : w427199 N k, Lie.v298013 H.L ψ → (∀ y, w476069.w111766 H y → ψ *ᵥ y = y) → ψ ∈ w476069.G H ⊤ ⊤

section
variable {N l : ℕ} {H : w692049.w555103 N l}

theorem w104923 {R : Type} [CommRing R] {g h : w427199 N R} (hg : Lie.v298013 H.L g) (hh : Lie.v298013 H.L h) :
    Lie.v298013 H.L (g * h) := by
  refine ⟨hg.1.mul hh.1, fun x => ?_⟩
  rw [mul_assoc, hh.2 x, ← mul_assoc, hg.2 (h *ᵥ x), mulVec_mulVec, mul_assoc]

theorem w901150 (hs : w476069.Std H) (i : Fin N) (h : H.wt i ⬝ᵥ 1 = 0) : H.wt i = 0 := by
  have hsum : ∑ k, H.wt i k = 0 := by simpa [dotProduct] using h
  rcases hs.base.2 i with hp | hn
  · funext k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hsum k (Finset.mem_univ k)
  · funext k
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp hsum k (Finset.mem_univ k)
    simpa using this

theorem w397205 (hs : w476069.Std H) {R : Type} [CommRing R] (φ : w427199 N R)
    (hφ : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) (y : w295602 N R) (hy : w476069.w111766 H y) : w476069.w111766 H (φ *ᵥ y) := by
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases w931535 : y j = 0
  · rw [w931535, mul_zero]
  · have w192477 : H.wt j = 0 := by by_contra h; exact w931535 (hy j h)
    by_cases w706513 : φ i j = 0
    · rw [w706513, zero_mul]
    · exact absurd (w901150 hs i     (by rw [hφ i j w706513, w192477, zero_dotProduct])) hi

theorem w400643 {R : Type} [CommRing R] (A : Subring R) (t : w427199 N R) (ht : t ∈ w476069.T H A) (y : w295602 N R)
    (hy : w476069.w111766 H y) : t *ᵥ y = y := by
  unfold w476069.T at ht
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨ν, u, -, -, rfl⟩ := hx
    funext i
    unfold w692049.w555103.w857491
    rw [mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [hi, zero_dotProduct, zpow_zero, Units.val_one, one_mul]
    · rw [hy i hi, mul_zero]
  | one => exact one_mulVec y
  | mul x x' _ _ hx hx' => rw [← mulVec_mulVec, hx', hx]

theorem w535973 (hR : w476069.w243048) (hA : w476069.w781405) (hI : w476069.w763814) (w816854 : w476069.w879561) (hF : w350810)
    (H : w692049.w555103 N l) (hs : w476069.Std H) : ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)),
      ∀ (k : Type) [Field k] [IsAlgClosed k], w476069.v364617 c (⊤ : Subring k) → ∀ g : w427199 N k,
        (g ∈ w476069.G H ⊤ ⊤ ↔ Lie.v298013 H.L g ∧ ∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, w009678⟩ := hA N l H hs
  obtain ⟨w915672, -, hc3⟩ := hI N l H hs
  obtain ⟨w905775, -, w148024⟩ := w816854 N l H hs
  obtain ⟨w383179, w377287⟩ := hF N l H hs
  obtain ⟨𝒟, w196587, w438711⟩ := w009678 ⊤
  obtain ⟨𝒬, w384668⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max w915672 w905775)) w383179, 𝒬, fun k _ _ w112801 g => ?_⟩
  have w656333 : w476069.v364617 c1 (⊤ : Subring k) := w494226 (by omega) w112801
  have w927031 : w476069.v364617 c2 (⊤ : Subring k) := w494226 (by omega) w112801
  have w861008 : w476069.v364617 w915672 (⊤ : Subring k) := w494226 (by omega) w112801
  have w496323 : w476069.v364617 w905775 (⊤ : Subring k) := w494226 (by omega) w112801
  have w849472 : w476069.v364617 w383179 (⊤ : Subring k) := w494226 (by omega) w112801
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ w656333
  obtain ⟨w375737, w314142⟩ := w384668 k w861008
  have w180066 : ∀ h ∈ w476069.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => w375737 Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (w587902 g Q).mpr (w180066 g hg Q hQ)⟩
  rintro ⟨w760305, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (w587902 g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, w219224, w058584, e⟩, -⟩ := (w438711 k w927031 g).mp w760305
  rw [hKG] at w058584
  obtain ⟨-, -, w449888, hkk', w611000⟩ := hG w219224 w058584
  have w168132 : w449888 * w219224 = 1 := mul_eq_one_comm.mp w611000
  set φ := g * w449888 with hφ
  have hφg : φ * w219224 = g := by rw [hφ, mul_assoc, w168132, mul_one]
  have w858653 : Lie.v298013 H.L φ := w104923 w760305 (hG w449888 hkk').1
  have w985744 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q w544475 y
    rw [hφ, ← mulVec_mulVec, hQ' Q w544475, w180066 w449888 hkk' Q w544475]
  obtain ⟨b, -, hb⟩ := w927031
  have w792448 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, w611000, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have w697945 : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [w792448] at hij
    refine w196587 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, w073455, w610743⟩ := (w148024 ⊤ k w496323).2.2
  have w167635 : ∀ y, w476069.w111766 H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, w627839, hw⟩ := w314142 y (φ *ᵥ y) hy (w397205 hs φ w697945 y hy) fun P hP => (w985744 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := w610743 w w627839
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, w400643 ⊤ t ht y hy]⟩
  set P : w427199 N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, w476069.w111766 H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have w595624 : ∀ y, w476069.w111766 H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, w870478⟩ : ∃ w ∈ 𝒩, ∀ y, w476069.w111766 H y → φ *ᵥ y = w *ᵥ y := by
    by_contra w713276
    push_neg at w713276
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, w865456⟩ := w713276 w.1 w.2
      apply w865456
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, w595624 y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := w167635 (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have w500528 : w₀ ∈ w476069.G H ⊤ (⊤ : Subring k) := (w073455 hw₀).1
  obtain ⟨w123552, -, w₀', w568473, w190037⟩ := hG w₀ w500528
  have w366646 : w₀' * w₀ = 1 := mul_eq_one_comm.mp w190037
  have hψ : w₀' * φ ∈ w476069.G H ⊤ (⊤ : Subring k) := by
    refine w377287 k w849472 (w₀' * φ) (w104923 (hG w₀' w568473).1 w858653) fun y hy => ?_
    rw [← mulVec_mulVec, w870478 y hy, mulVec_mulVec, w366646, one_mulVec]
  have : g = w₀ * (w₀' * φ) * w219224 := by rw [← mul_assoc, w190037, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem w500528 hψ) w058584
end

section
variable {N l : ℕ}

theorem w388479 (Q : MvPolynomial (Fin N) ℤ) (v : Fin N → Polynomial ℂ) (t : ℂ) :
    (MvPolynomial.aeval v Q).eval t = MvPolynomial.aeval (fun i => (v i).eval t) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

theorem w337903 (hR : w476069.w243048) (hA : w476069.w781405) (hI : w476069.w763814) (w816854 : w476069.w879561) (hF : w350810)
    (H : w692049.w555103 N l) (hs : w476069.Std H) : ∀ Z : w295602 N ℂ, ad H.L ℂ Z ^ 3 = 0 → Lie.w100606 H.L Z ∈ w476069.G H ⊤ ⊤ := by
  classical
  obtain ⟨c, 𝒬, hsep⟩ := w535973 hR hA hI w816854 hF H hs
  obtain ⟨S, hS⟩ := w850179 hR hA H hs
  intro Z w512847
  have hiff := hsep ℂ (w433621 c)
  refine (hiff _).mpr ⟨w586883 H.L Z w512847, fun Q hQ => (w587902 _ Q).mpr fun y => ?_⟩
  have w180066 : ∀ h ∈ w476069.G H ⊤ (⊤ : Subring ℂ), ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh y => (w587902 h Q).mp (((hiff h).mp hh).2 Q hQ) y
  set D := ad H.L ℂ Z with hD
  set v : Fin N → Polynomial ℂ := fun i => Polynomial.C (y i) + Polynomial.X * Polynomial.C ((D *ᵥ y) i) +
    Polynomial.X ^ 2 * Polynomial.C ((2:ℂ)⁻¹ * ((D * D) *ᵥ y) i) with w573381
  set F := MvPolynomial.aeval v Q with w517647
  have w000881 : ∀ t : ℂ, F.eval t = MvPolynomial.aeval (Lie.w100606 H.L (t • Z) *ᵥ y) Q := by
    intro t
    rw [w517647, w388479]
    refine congrArg (fun w => MvPolynomial.aeval w Q) (funext fun i => ?_)
    simp only [w573381, Lie.w100606, w850598, smul_pow, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, pow_two, smul_smul, smul_mul_assoc, mul_smul_comm, ← hD]
    ring
  have w107972 : ∀ t : ℂ, F.eval t ∈ S.image fun δ => MvPolynomial.aeval (v083616 δ *ᵥ y) Q := by
    intro t
    have w760305 : Lie.v298013 H.L (Lie.w100606 H.L (t • Z)) :=
      w586883 H.L (t • Z) (by rw [w850598, smul_pow, w512847, smul_zero])
    obtain ⟨δ, hδ, w219224, w058584, e⟩ := hS _ w760305
    rw [w000881, e, ← mulVec_mulVec, w180066 w219224 w058584]
    exact Finset.mem_image_of_mem _ hδ
  have w728137 : ∏ s ∈ S.image (fun δ => MvPolynomial.aeval (v083616 δ *ᵥ y) Q), (F - Polynomial.C s) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert Set.infinite_univ (α := ℂ)
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    exact Finset.prod_eq_zero (w107972 t) (sub_self _)
  obtain ⟨s, -, hs0⟩ := Finset.prod_eq_zero_iff.mp w728137
  have hFc : F = Polynomial.C s := sub_eq_zero.mp hs0
  have h1 := w000881 1
  have h0 := w000881 0
  rw [one_smul] at h1
  have e0 : Lie.w100606 H.L ((0 : ℂ) • Z) = 1 := by
    simp [Lie.w100606, w962970]
  rw [e0, one_mulVec] at h0
  rw [← h1, ← h0, hFc, Polynomial.eval_C, Polynomial.eval_C]

theorem w954885 (hR : w476069.w243048) (hB : w476069.w710439) (w816854 : w476069.w879561) (hA : w476069.w781405) (hI : w476069.w763814) (hF : w350810) :
    w979363 := by
  intro N l H hs
  obtain ⟨c, 𝒬, hsep⟩ := w535973 hR hA hI w816854 hF H hs
  obtain ⟨c', w052155⟩ := w459178 hR hB H hs
  obtain ⟨S, hS⟩ := w850179 hR hA H hs
  refine ⟨𝒬, ⟨max c c', fun k _ _ w112801 g => ⟨hsep k (w494226 (le_max_left _ _) w112801) g, fun μ =>
    ⟨fun h => w491314 ⊤ g h, fun h => w052155 k (w494226 (le_max_right _ _) w112801) μ g h.1 h.2⟩⟩⟩,
    ⟨S, hS⟩, w337903 hR hA hI w816854 hF H hs⟩
end

end w581521.w704916
