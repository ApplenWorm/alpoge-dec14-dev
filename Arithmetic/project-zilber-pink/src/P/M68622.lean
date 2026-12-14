import P.M73985
import P.M79382
import P.M89253
import P.M96084

set_option autoImplicit false
noncomputable section
namespace w399838.W
open Matrix
open w810138.N (v040221)

def w704268 (c : ℝ) (n : ℕ) : Prop := 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), w810138.w654877 c ((w810138.w163463 P.1)ᵀ * Q * w810138.w163463 P.1) χ
open w810138 w581521.R in
theorem w690332 (w079641 : v972529) {n : ℕ} {c : ℝ} (hc : 0 < c) (H : ∀ τ ∈ w499241 n, ∃ γ : w467740 n, v354052 c (v089970 γ.1 τ)) : w704268 c n := by
  refine ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := w994896.w982392 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have w485854 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ w499241 n :=
    ⟨((show (t • Q).IsSymm from w485854.1).map _).smul _, im.symm ▸ w485854⟩
  obtain ⟨γ, ⟨w419095, w864074⟩, r1, r2, w080042, -⟩ := H _ hτ
  have x := (w994896.w093076 w079641 γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((v089970 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := w864074.1
  generalize v089970 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show w994896.w093127 (fromBlocks A B C D) = fromBlocks (w163463 A) (w163463 B) (w163463 C) (w163463 D) from fromBlocks_map _ _ _ _ _,
    w040329, w040329, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at w080042
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have w292639 := w864074.det_pos.ne'.isUnit
  have s1 : w163463 B * (w163463 C)ᵀ + -(w163463 A * (w163463 D)ᵀ) = -1 := by
    have := congrArg w994896.w093127 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : w163463 D * (w163463 C)ᵀ + -(w163463 C * (w163463 D)ᵀ) = 0 := by
    have := congrArg w994896.w093127 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : w163463 D * (t • Q)⁻¹ * (w163463 D)ᵀ + w163463 C * (t • Q) * (w163463 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (w163463 D)ᵀ - x.2.2.2 * (w163463 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ w163463 C i j ^ 2 := by
      simpa [w163463] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => w163463 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (w163463 C i))
    have a3 : 0 ≤ (w163463 D * (t • Q)⁻¹ * (w163463 D)ᵀ) i i := (w485854.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have w560602 : (w163463 C * (t • Q) * (w163463 C)ᵀ) i i = t * (w163463 C i ⬝ᵥ Q *ᵥ w163463 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have w531508 := congrFun (congrFun S i) i
    have w142267 := w080042 (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ w292639, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at w142267
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans w142267
    rw [Matrix.add_apply, w560602] at w531508
    have w955566 : t * l ≤ Y⁻¹ i i := by nlinarith
    have w595379 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left w955566 (mul_nonneg (sq_nonneg c) (this.le.trans w955566))]
  have z : w163463 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have w674330 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have w399631 : w163463 D * (w163463 A)ᵀ = 1 := (w064204 D Aᵀ).symm.trans (w674330 ▸ map_one w994896.w093127)
  have y : w163463 A * Q * (w163463 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (w163463 A) w292639]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ w485854.det_pos.ne'.isUnit, mul_assoc, w399631, mul_one]
  have w109547 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 w674330, w674330⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos w109547 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos w109547, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) w109547.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (w080042 m) w109547.le
theorem w410811 (w293067 : w810138.N.w679189) (w079641 : w810138.v972529) (n : ℕ) : w704268 (1 / v040221 n) n := w690332 w079641
  (one_div_pos.2 (Nat.cast_pos.2 (by unfold v040221; positivity))) fun τ m => ((w293067 n).1 τ m).imp fun _ => (w293067 n).2 _
open w581521 w581521.w926680 in
theorem w270603 {n : ℕ} {c₀ : ℝ} (h : w704268 c₀ n) : w059462.w646213 (((n + 1) * (c₀⁻¹ + 1)) ^ (2 * n + 1)) n := by
  obtain ⟨hc₀, hW⟩ := h
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have w220311 : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have w350689 : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have w158765 : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have w773225 : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (w158765 j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have w321871 : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ w350689 hk
  have hc1 : 1 ≤ c := one_le_pow₀ w350689
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ w220311.le hac j).trans (w321871 j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (w158765 j hj) j).trans (w321871 j (by omega))
  have w478572 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (w773225 j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := w321871 _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using w321871 1 (by omega))
  refine ⟨hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, w013014, w547309⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, w448513⟩ := w327442 Q P0 w013014 w547309
  exact ⟨P, χ, hmono, w482670 (inv_nonneg.2 (by linarith)) hci w448513,
    w348239 hc₀ hc1 H1 H2 w478572 Q hQ P χ hmono w448513⟩
def w335936 (n : ℕ) : ℕ := ((n + 1) * (v040221 n + 1)) ^ (2 * n + 1)
theorem w894435 (w113447 : w810138.N.w679189) (w079641 : w810138.v972529) (n : ℕ) : w059462.w646213 (w335936 n) n := by
  have := w270603 (w410811 w113447 w079641 n)
  rw [one_div, inv_inv] at this
  exact_mod_cast this
end w399838.W
namespace w581521.w367924
open Matrix Module NumberField w581521.L w581521.E.w344946
open W (v699051 w137743)
theorem _root_.w399838.W.w708359 (n : ℕ) (D : w063846) (X : ℕ) (hn : D.n ≤ n) (s : v699051 D) (hX : |(w825663 D.L ℤ).det| ≤ X) :
    w399838.w059462.w290879 ((1 + (2 * (n * n) + 2) * (n * n)) * 2) D X := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (v325187 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (w155052 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := w847524 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : w137743 D = v325187 D.L ℚ := Set.ext fun _ => w327887.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* w427199 D.n ℚ), ∀ ω, ω ∈ v325187 D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨v325187 D.L ℚ, f.toField, (v325187 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ v325187 D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : w427199 D.n ℤ →+* w427199 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have w174531 : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have w776711 : z (w825663 D.L ℤ) = w825663 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (w825663 D.L ℤ).det ≠ 0 := fun q => w084195 (R := ℚ) D.mem (by rw [← w776711, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((w825663 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (w825663 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := w851313 ρ (w174531 (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, w327887.1 (m x), mul_assoc, w327887.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, w327887.1 (m ξ), mul_assoc, ← w112261 (m ξ), ← w891079, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(w825663 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (w825663 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have w269440 := Int.natAbs_le_of_dvd_ne_zero (w875185 _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ w174531 A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at w269440
  obtain ⟨b, hb⟩ := w608183.w119390.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (v325187 D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ v325187 D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (w692049.w277309 '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((w825663 D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ v325187 D.L ℝ := r ▸ w413334 (m _)
  obtain ⟨P, P', d, u, q, w⟩ := w450089 (Q := D.w569409 y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * w825663 D.L ℝ = w825663 D.L ℝ * T := w307637 fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w650234 c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (w327887.1 c y) 2).smul_right (2 : ℝ))
    rw [w063846.w569409, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [w926680.w770535, w926680.w770535, q, w, pow_mul]
  refine w213170 u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := w623419 ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast v764192 rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) w269440)
end w581521.w367924
