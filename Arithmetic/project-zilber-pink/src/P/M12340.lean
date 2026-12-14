import P.M57706
import P.M84995
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w205746 (w236842 Ext)
open w228282.w556393 (w378386 w973183 w406599 w091031 v722287 w273579 w341306)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [CommRing R] (A B : v460876 g R) (M : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R)
theorem w759329 : w236842 (Fin r) (A * B) = w236842 (Fin r) A * w236842 (Fin r) B := blockDiagonal_mul (fun _ => A) fun _ => B
theorem w516601 : (w236842 (Fin r) A)ᵀ = w236842 (Fin r) Aᵀ := blockDiagonal_transpose _
theorem w159461 : w236842 (Fin r) (1 : v460876 g R) = 1 := blockDiagonal_one
theorem w057155 : w236842 (Fin r) (-A) = -w236842 (Fin r) A := blockDiagonal_neg fun _ => A
theorem w092143 {S : Type} [CommRing S] (φ : R →+* S) : (w236842 (Fin r) A).map φ = w236842 (Fin r) (A.map φ) :=
  blockDiagonal_map _ _ (map_zero φ)
theorem w514198 (w : w228282.w772616 g r R) : w236842 (Fin r) A *ᵥ w427383 w = w427383 (A * w) := by
  funext ⟨i, j⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, w236842, blockDiagonal_apply, w427383, Matrix.mul_apply]
theorem w407298 : w236842 (Fin r) A * M = M * w236842 (Fin r) A ↔ ∀ p : Fin r × Fin r,
    A * M.submatrix (·, p.1) (·, p.2) = M.submatrix (·, p.1) (·, p.2) * A := by
  have e1 : ∀ i j i' j', (w236842 (Fin r) A * M) (i, j) (i', j') = (A * M.submatrix (·, j) (·, j')) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, w236842, blockDiagonal_apply, Matrix.mul_apply]
  have e2 : ∀ i j i' j', (M * w236842 (Fin r) A) (i, j) (i', j') = (M.submatrix (·, j) (·, j') * A) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, w236842, blockDiagonal_apply, Matrix.mul_apply]
  exact ⟨fun h p => Matrix.ext fun i i' => by rw [← e1, h, e2], fun h => Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => by
    rw [e1, e2, h (j, j')]⟩
end
theorem w507060 {κ : Type} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ ℝ} (h : e * e = e) : e.trace ≤ Fintype.card κ := by
  have h1 : IsIdempotentElem (toLin' e) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h]
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact_mod_cast Submodule.finrank_le _

theorem w369479 (w079641 : v972529) {τ : w300491 g} (hτ : τ ∈ w499241 g) {D P} (h : v162158 (r := r) τ D P) (γ : w467740 g) :
    v162158 (v089970 γ.1 τ) D (w236842 (Fin r) γ.1 * P * w236842 (Fin r) γ⁻¹.1) := by
  have w674330 : ∀ γ : w467740 g, γ.1 * γ⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel γ)
  have w399631 : w236842 (Fin r) γ⁻¹.1 * w236842 (Fin r) γ.1 = 1 := by
    rw [← w759329, show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), w159461]
  have w514551 : ∀ γ : w467740 g, (w236842 (Fin r) γ.1)ᵀ * w236842 (Fin r) (J _ ℤ) = w236842 (Fin r) (J _ ℤ) * w236842 (Fin r) γ⁻¹.1 := fun γ => by
    rw [w516601, ← w759329, ← w759329, ← mul_one (_ * J _ ℤ), ← w674330 γ, ← mul_assoc, SymplecticGroup.mem_iff'.1 γ.2]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ (_ * P), ← mul_assoc _ _ P, w399631, one_mul, mul_assoc, ← mul_assoc P, h.2.1, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, w514551, ← mul_assoc Pᵀ, h.2.2.1, mul_assoc, ← mul_assoc, w514551, inv_inv]
    simp only [mul_assoc]
  · let φ := (Rat.castHom ℝ).comp (Int.castRingHom ℚ)
    have h4 : w236842 (Fin r) (w040329 τ) * P.map φ = P.map φ * w236842 (Fin r) (w040329 τ) := h.2.2.2
    have w532452 := congrArg (·.map φ) w399631
    simp only [Matrix.map_mul, w092143, Matrix.map_one _ (map_zero φ) (map_one φ)] at w532452
    show w236842 (Fin r) _ * (_ : Matrix _ _ ℤ).map φ = (_ : Matrix _ _ ℤ).map φ * w236842 (Fin r) _
    rw [(w079641 g).1, (((w079641 g).2.2.2 _ ((w079641 g).2.1 γ).1).2 τ hτ).2.1, show toR (v886128 γ.1) = γ.1.map φ from rfl,
      inv_eq_right_inv (B := γ⁻¹.1.map φ) (by rw [← Matrix.map_mul, w674330, Matrix.map_one _ (map_zero φ) (map_one φ)]),
      Matrix.map_mul, Matrix.map_mul, w092143, w092143, w759329, w759329]
    simp only [mul_assoc]
    rw [← mul_assoc (w236842 _ (γ⁻¹.1.map φ)), ← mul_assoc (w236842 _ (γ⁻¹.1.map φ)), w532452, one_mul, one_mul, ← mul_assoc (w236842 _ (w040329 τ)), h4,
      mul_assoc]

theorem w883361 (fr : w645496.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) : ∃ f, w556393.Poly f ∧ ∀ τ : w300491 g, v354052 c₀ τ →
    ∀ D P, v162158 (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', hc', w886459⟩ := fr.w224482 g c₀ c0
  have hc := lt_min hc' one_pos
  obtain ⟨C, w407511⟩ := fr.w383785 (w613553 g × Fin r) _ (pow_pos hc 2)
  refine ⟨_, (w556393.Poly.const ⌈C⌉₊).mul ((w556393.Poly.v011996.mul (w556393.Poly.v011996.mul (.const (Fintype.card (w613553 g × Fin r))))).add (.const 1)),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.w578794 _ (Fin r) _ _ _ hc ((fr.w578794 _ (Fin r) _ _ _ hc' (w886459 τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (w814766 τ) (1 : Matrix (Fin r) (Fin r) ℝ) = w236842 (Fin r) (w814766 τ) from kronecker_one _] at w
  have u : IsUnit (w236842 (Fin r) (w814766 τ)).det := isUnit_det_of_right_inverse (B := w236842 (Fin r) (w814766 τ)⁻¹) (by
    rw [← w759329, mul_nonsing_inv _ (by rw [((fr.w831488 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), w159461])
  have tm : ∀ A B : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ, w163463 (A * B) = w163463 A * w163463 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg w163463 h.2.1
  have h3 := congrArg w163463 h.2.2.1
  have h4 : w236842 (Fin r) (w040329 τ) * w230523.w343542 (w230523.w277309 P) = w230523.w343542 (w230523.w277309 P) * w236842 (Fin r) (w040329 τ) := h.2.2.2
  rw [show w230523.w343542 (w230523.w277309 P) = w163463 P by ext; simp [w230523.w343542, w230523.w277309, w163463]] at h4
  rw [tm, show w163463 ((D : ℤ) • P) = (D : ℝ) • w163463 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show w163463 (w236842 (Fin r) (J (Fin g) ℤ)) = w236842 (Fin r) (J (Fin g) ℝ) from (w092143 _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show w163463 Pᵀ = (w163463 P)ᵀ from rfl] at h3
  have h5 : (w163463 P)ᵀ * w236842 (Fin r) (w814766 τ) = w236842 (Fin r) (w814766 τ) * w163463 P := by
    rw [w814766, w057155, w759329, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have w109557 : (0 : ℝ) < D := by exact_mod_cast h.1
  have w911673 := w507060 (e := (D : ℝ)⁻¹ • w163463 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ w109557.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ w109557] at w911673
  have := w407511 _ _ (D * (D * Fintype.card (w613553 g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left w911673 w109557.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

theorem w537629 : w352068 := by
  rintro ⟨fr, -⟩ g r
  obtain ⟨c₀, c0, red⟩ := fr.w440415 g
  obtain ⟨f, hf, H⟩ := w883361 fr g r c0
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, w285968, -⟩ := fr.w229907 g
  obtain ⟨f', hf', H'⟩ := w556393.w469817 𝔰.toSubmodule
  have k := w556393.Poly.const (Fintype.card (w613553 g))
  obtain ⟨e, he⟩ := (hf'.comp ((k.mul ((w556393.Poly.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((w556393.w947696 (w613553 g × Fin r)).comp (hf.add (w556393.Poly.v011996.mul (.const 1))))
  refine ⟨e, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := w369479 fr.hL2 hτ h γ
  have w622489 : ∀ A B : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ, w230523.w277309 (A * B) = w230523.w277309 A * w230523.w277309 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have w965372 : ∀ A : v460876 g ℤ, w230523.w277309 (w236842 (Fin r) A) = w236842 (Fin r) (v886128 A) := fun A => w092143 A (Int.castRingHom ℚ)
  have w674330 : w236842 (Fin r) (v886128 γ⁻¹.1) * w236842 (Fin r) (v886128 γ.1) = 1 := by
    rw [← w759329, ← w556393.w973586, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), w159461]
  have w399631 : ∀ w, w409063 D (w236842 (Fin r) γ.1 * P * w236842 (Fin r) γ⁻¹.1) (v886128 γ.1 * w) ↔ w409063 D P w := fun w => by
    rw [w409063, w409063, ← w514198, mulVec_mulVec, w622489, w622489, w965372, w965372, mul_assoc, w674330, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (w236842 (Fin r) (v886128 γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (w236842 (Fin r) (v886128 γ⁻¹.1)), w674330, one_mulVec] using this
  generalize w236842 (Fin r) γ.1 * P * w236842 (Fin r) γ⁻¹.1 = P' at h' w399631
  have ib : w378386 (f D) (w230523.w277309 P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, w617143, w020316⟩ := w285968 (Set.range fun p : Fin r × Fin r => (w230523.w277309 P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at w617143 w020316
  let ψ : w228282.w772616 g r ℚ →ₗ[ℚ] (w613553 g × Fin r → ℚ) := toLin' (w230523.w277309 P' - (D : ℚ) • 1) ∘ₗ (w406599 ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ w409063 D P' w := fun w => by
    show (w230523.w277309 P' - (D : ℚ) • 1) *ᵥ w427383 w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, w409063]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    w556393.w799569 (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : w613553 g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((w230523.w277309 P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((w230523.w277309 P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (w617143 A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    w556393.w799569 (w556393.w191347 ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (w399631 w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(w020316 _).2 ((w407298 _ (w230523.w343542 (w230523.w277309 P'))).1 h'.2.2.2), (s2 _).2 ((fr.w831488 g).1 _ hγ.1).2.1⟩
  · rw [w409063, ← w514198, mulVec_mulVec, ← (w407298 _ _).2 ((w617143 a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact w556393.w534772.2 fun i j => w556393.w534772.1 (((w556393.w980423 i j).mul (ib.sub' (·, p.1) (·, p.2))).v121055
      ((ib.sub' (·, p.1) (·, p.2)).mul (w556393.w980423 i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine w556393.w534772.2 fun i j => (w556393.w534772.1 (ib.v121055 (w556393.w855779.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((w230523.w277309 P' - (D : ℚ) • 1) *ᵥ w427383 (single i j 1)) p
    rw [show w427383 (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [w427383, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff

end w228282.w580425
