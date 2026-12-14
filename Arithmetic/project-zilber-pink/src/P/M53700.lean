import P.M63097
import P.M73811

set_option autoImplicit false
noncomputable section
namespace w581521.w355979.C
open Matrix w581521.L w581521.R w581521.E.w590302
open w810138 (w163463 w654877)
open scoped Kronecker
variable {n : ℕ} {L L' : w148367 n}

section
variable {R : Type} [CommRing R] {g g' : w427199 n R}
variable (L L') in
def v342601 (g : w427199 n R) : Prop := ∀ x, g * ad L R x = ad L' R (g *ᵥ x) * g
theorem w760583 (g : w427199 n R) (i k j) : (ad L R (g *ᵥ Pi.single i 1) * g) k j = (w139207 L R * (g ⊗ₖ g)) k (i, j) := by
  simp [ad, w139207, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
theorem w146304 : v342601 L L' g ↔ g * w139207 L R = w139207 L' R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * w139207 L R) k (i, j) := fun i k j => by
    simp [ad, w139207, mul_apply, Pi.single_apply]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, w760583], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, w963047, w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, w760583])
theorem v342601.w819044 (h : v342601 L L' g) (e : g * g' = 1) (x : w295602 n R) : ad L' R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem v342601.w825663 (h : v342601 L L' g) (e : g * g' = 1) : gᵀ * w825663 L' R * g = w825663 L R := w307637 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, h.w819044 e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem w864726 {S : Subring R} (h : w231743 S g) : g.det ∈ S := by
  rw [det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)
end
theorem v342601.w715738 {g g' : w427199 n ℝ} (a : v342601 L L' g) (e : g * g' = 1) {y : w295602 n ℝ} (h : y ∈ w715738 L) : g *ᵥ y ∈ w715738 L' := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.w819044 e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(w581521.w825663 L ℝ * w178655 L y) * g').PosDef at this
    change (-(w581521.w825663 L' ℝ * w178655 L' (g *ᵥ y))).PosDef
    have t : w178655 L' (g *ᵥ y) = g * w178655 L y * g' := by
      simp only [w178655, a.w819044 e, two_smul]
      linear_combination (norm := noncomm_ring) 2 * (g * ad L ℝ y * e' * ad L ℝ y * g') - e
    convert this using 1
    rw [t, ← a.w825663 e]
    simp only [mul_neg, neg_mul, ← mul_assoc]
    rw [← transpose_mul, e, transpose_one, one_mul]
theorem v342601.v382633 {α α' : w427199 n ℚ} (a : v342601 L L' α) (e : α * α' = 1) : v342601 L L' (w343542 α) ∧ w343542 α * w343542 α' = 1 :=
  ⟨w146304.2 (by ext k p; simpa [mul_apply, w139207, w343542] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ (w146304.1 a) k p)),
    (map_mul (v083616 ℝ) α α').symm.trans (by rw [e, map_one])⟩
theorem v342601.v939934 {α α' : w427199 n ℚ} (a : v342601 L L' α) (e : α * α' = 1) {J J'} (h : J ∈ w581521.w715738 L) (h' : J' ∈ w581521.w715738 L') (p : w343542 α *ᵥ J ∈ v202846 L' J') :
    w063846.v463352 ⟨n, L, J, h⟩ ⟨n, L', J', h'⟩ α := by
  refine ⟨(rank_of_isUnit α (IsUnit.of_mul_eq_one _ e)).trans (Fintype.card_fin n), rfl, a, fun x hx => ?_⟩
  change w343542 α *ᵥ x ∈ v202846 L' J'
  rw [v202846, connectedComponentIn_eq p]
  have s : (w343542 α).mulVec '' w581521.w715738 L ⊆ w581521.w715738 L' := by rintro _ ⟨v, m, rfl⟩; exact (a.v382633 e).1.w715738 (a.v382633 e).2 m
  exact connectedComponentIn_mono _ s (ContinuousOn.image_connectedComponentIn_subset (f := (w343542 α).mulVec)
    (w343542 α).mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)

theorem w249103 {e e' : w427199 n ℚ} (i : e * e' = 1) {β : Matrix (Fin n) (Fin n × Fin n) ℤ}
    (h : ∀ k p, (β k p : ℚ) = (e' * w139207 L ℚ * (e ⊗ₖ e)) k p) : ∃ L', w139207 L' ℤ = β ∧ v342601 L L' e' := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → w427199 n ℤ, ∀ i k j, c i k j = β k (i, j) := ⟨fun i => of fun k j => β k (i, j), fun _ _ _ => rfl⟩
  have c2 : ∀ i, (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ Pi.single i 1) * e) := fun i => Matrix.ext fun k j => by
    rw [map_apply, hc, h, Matrix.mul_assoc, mul_apply, mul_apply]
    simp only [w760583]
  have w942729 : ∀ x : w295602 n ℚ, ∑ i, x i • (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ x) * e) := fun x => by
    rw [congrArg e.mulVec (pi_eq_sum_univ' x)]
    simp only [w945512, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, (fun a => (c i a j : ℚ)) = e' *ᵥ ad L ℚ (e *ᵥ Pi.single i 1) *ᵥ e *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← c2, mulVec_single_one]; rfl
  have k : ∀ X, e * (e' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩, Matrix.ext fun k p => hc _ _ _, fun x => ?_⟩
  · have := hw i j
    rw [w605519, mulVec_neg, ← hw] at this
    exact_mod_cast show (c i a j : ℚ) = -(c j a i : ℚ) from congrFun this a
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → ℚ) = ∑ a, (c i a j : ℚ) • (c a).map (Int.cast : ℤ → ℚ) :=
      Matrix.ext fun p q => by simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → ℚ) = (c i).map (Int.cast : ℤ → ℚ) * (c j).map (Int.cast : ℤ → ℚ) -
        (c j).map (Int.cast : ℤ → ℚ) * (c i).map (Int.cast : ℤ → ℚ) := Matrix.ext fun p q => by simp [mul_apply]
    refine t.trans (Eq.trans ?_ (s.trans (w942729 _)).symm)
    rw [hw, mulVec_mulVec _ e, ‹e * e' = 1›, one_mulVec, w343292, c2, c2]
    simp only [mul_sub, sub_mul, mul_assoc, k]
  · refine Eq.trans ?_ (congrArg (· * e') (w942729 _)).symm
    rw [mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, i, mul_one]

theorem w082266 (h : (w825663 L ℝ).det ≠ 0) {K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {d : ℝ} (hK : (w825663 L ℝ ⊗ₖ w825663 L ℝ) * K = d • 1) :
    (fromBlocks 0 (-(K * (w139207 L ℝ)ᵀ * w825663 L ℝ)) (d • w139207 L ℝ) 0 * fromBlocks 0 (-(K * (w139207 L ℝ)ᵀ * w825663 L ℝ)) (d • w139207 L ℝ) 0).trace =
      2 * d ^ 2 * n := by
  obtain ⟨M, m⟩ : ∃ M, M * w825663 L ℝ = 1 := ⟨_, nonsing_inv_mul _ h.isUnit⟩
  obtain rfl : K = d • (M ⊗ₖ M) := by
    rw [← Matrix.one_mul K, ← one_kronecker_one, ← m, mul_kronecker_mul, Matrix.mul_assoc, hK, Matrix.mul_smul, Matrix.mul_one]
  have g : ∀ i j i' j', ((w139207 L ℝ)ᵀ * w825663 L ℝ * w139207 L ℝ) (i, j) (i', j') =
      -(w825663 L ℝ * (ad L ℝ (Pi.single i 1) * ad L ℝ (Pi.single i' 1))) j j' := fun i j i' j' => by
    rw [← mul_assoc, ← Matrix.neg_apply, ← neg_mul, ← eq_neg_of_add_eq_zero_left (w650301 _)]
    simp [ad, w139207, mul_apply, Pi.single_apply]
  have g2 : ∀ i i', ∑ j', ∑ j, M j' j * ((w139207 L ℝ)ᵀ * w825663 L ℝ * w139207 L ℝ) (i, j) (i', j') = -w825663 L ℝ i i' := fun i i' => by
    have := w891079 (L := L) (R := ℝ) (Pi.single i 1) (Pi.single i' 1)
    rw [single_dotProduct, one_mul, mulVec_single_one, ← Matrix.one_mul (_ * _), ← m, Matrix.mul_assoc] at this
    simp only [g, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg this.symm
  have t : ((M ⊗ₖ M) * ((w139207 L ℝ)ᵀ * w825663 L ℝ * w139207 L ℝ)).trace = -n := by
    generalize (w139207 L ℝ)ᵀ * w825663 L ℝ * w139207 L ℝ = G at g2
    have := congrArg trace m
    rw [trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, mul_assoc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [← Finset.mul_sum, g2, mul_neg]
  have tb : ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (B : w427199 n ℝ), (fromBlocks A 0 0 B).trace = A.trace + B.trace := fun A B => by
    simp [trace]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, tb]
  rw [trace_mul_comm (d • w139207 L ℝ)]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, trace_neg, trace_smul, Matrix.mul_assoc, smul_eq_mul] at t ⊢
  rw [t]; ring

theorem w312051 (w624511 : w810138.w831177) (w407511 : w810138.w672972) (n : ℕ) (Δ : ℤ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ D : w063846, D.n = n → (w825663 D.L ℤ).det = Δ →
    ∀ P y, D.v035323 P c y → ∀ i j, |(P⁻¹.1 * w139207 D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := w537118 w407511 ((Fin n × Fin n) ⊕ Fin n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|2 * ((Δ ^ n * Δ ^ n : ℤ) : ℝ) ^ 2 * n| + 1))
  refine ⟨N, ?_⟩
  rintro D rfl rfl P y ⟨hy, χ, w⟩ i j
  have w595371 : w163463 (w825663 D.L ℤ) = w825663 D.L ℝ := by ext; simp [w163463, w825663]
  have w219224 : ∀ A : w427199 D.n ℤ, w163463 (A ⊗ₖ A) = w163463 A ⊗ₖ w163463 A := fun A => by ext; simp [w163463]
  obtain ⟨d, K', d1, d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d = (w825663 D.L ℤ).det ^ D.n * (w825663 D.L ℤ).det ^ D.n ∧ d ≠ 0 ∧
      (w825663 D.L ℝ ⊗ₖ w825663 D.L ℝ) * w163463 K' = (d : ℝ) • 1 :=
    ⟨(w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ).det, adjugate (w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ), by rw [det_kronecker, Fintype.card_fin], by
      have : (w825663 D.L ℤ).det ≠ 0 := fun e => w084195 (R := ℝ) D.mem (by rw [← w595371, w163463, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← w595371, ← w219224, ← w064204, mul_adjugate]
      generalize (w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ).det = e
      ext a b; simp only [w163463, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (w139207 D.L ℤ)ᵀ * w825663 D.L ℤ)) (d • w139207 D.L ℤ) 0 := ⟨_, rfl⟩
  have eA : w163463 A = fromBlocks 0 (-(w163463 K' * (w139207 D.L ℝ)ᵀ * w825663 D.L ℝ)) ((d : ℝ) • w139207 D.L ℝ) 0 := by
    rw [hA, ← w595371]; ext (a | a) (b | b) <;> simp [w163463, w139207, mul_apply, -zsmul_eq_mul]
  rw [← d1, ← w082266 (w084195 D.mem) hK, ← eA] at hN
  have p := v286093.w409743 hy
  have w187560 := ((w624511 _ _ c _ χ hc w).2 _ χ w).1
  have w850106 := ((w624511 _ _ _ _ _ m0 ((w624511 _ Unit _ _ _ (pow_pos hc 2) w187560).1 _ m0 (min_le_right _ _))).2 _ χ
    ((w624511 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.w569409 y = -((w178655 D.L y)ᵀ * w825663 D.L ℝ) := by rw [w420966 p]; rfl
  have w419095 : (D.w569409 y)ᵀ = D.w569409 y := (v286093.w716345 hy).1
  have a1 : ((d : ℝ) • w139207 D.L ℝ)ᵀ * D.w569409 y = (D.w569409 y ⊗ₖ D.w569409 y) * -(w163463 K' * (w139207 D.L ℝ)ᵀ * w825663 D.L ℝ) := by
    rw [q, show ∀ X : w427199 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (w163463 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (w139207 D.L ℝ), ← w174673.1 (w582246 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.w569409 y ⊗ₖ D.w569409 y) 0 0 (D.w569409 y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show w163463 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (w163463 P.1 ⊗ₖ w163463 P.1) 0 0 (w163463 P.1) by
        ext (a | a) (b | b) <;> simp [w163463]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, w163463] using w850106) (by
      have := (v286093.w716345 hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, w419095, transpose_transpose] at a2
      rw [eA]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this


theorem w149447 (w293067 : w810138.w883958) (w079641 : w810138.v972529) (w624511 : w810138.w831177) (w407511 : w810138.w672972) (n : ℕ) (Δ : ℤ) : ∃ 𝒟 : Set (w148367 n × w295602 n ℝ), 𝒟.Finite ∧
    ∀ (L : w148367 n) J (h : J ∈ w715738 L), (w825663 L ℤ).det = Δ →
      ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ w715738 p.1) (κ : w473129 n), w063846.v463352 ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (w430843 κ) := by
  obtain ⟨c, hc, H⟩ := w410811 w293067 w079641 n
  obtain ⟨N, hN⟩ := w312051 w624511 w407511 n Δ hc
  choose! y hy using fun (L : w148367 n) (h : (w715738 L).Nonempty) => h
  have f : {L : w148367 n | (w715738 L).Nonempty ∧ ∀ i j, |w139207 L ℤ i j| ≤ N}.Finite := Set.Finite.of_finite_image (f := fun L => w139207 L ℤ)
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset
      (Set.image_subset_iff.2 fun L u i j => abs_le.1 (u.2 i j))) (by
      rintro ⟨c, _, _⟩ - ⟨c', _, _⟩ - e
      obtain rfl : c = c' := funext fun i => Matrix.ext fun k j => congrFun₂ e k (i, j)
      rfl)
  refine ⟨_, f.biUnion fun L u => (w039743 (hy L u.1)).image (Prod.mk L), fun L J h d => ?_⟩
  have m : J ∈ w063846.X ⟨n, L, J, h⟩ := mem_connectedComponentIn h
  obtain ⟨P, χ, w⟩ := H _ (v286093.w716345 m)
  obtain ⟨L', e, a⟩ := w249103 (L := L) (w619373 (R := ℚ) P).1 (β := P⁻¹.1 * w139207 L ℤ * (P.1 ⊗ₖ P.1)) fun k p => by
    simp only [mul_apply, w139207, of_apply, map_apply, kroneckerMap_apply, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have i := (w619373 (R := ℚ) P).2
  have p := (a.v382633 i).1.w715738 (a.v382633 i).2 h
  obtain ⟨Y, -, z, w617143, w020316, w209388⟩ := w133764 (hy L' ⟨_, p⟩) p
  exact ⟨(L', z), Set.mem_biUnion (x := L') ⟨⟨_, p⟩, e ▸ hN ⟨n, L, J, h⟩ rfl d P J ⟨m, χ, w⟩⟩ ⟨z, ⟨w617143, w020316⟩, rfl⟩, w617143, P⁻¹,
    a.v939934 i h w617143 (w209388 ▸ w421469 Y (mem_connectedComponentIn w617143))⟩

theorem w680807 (ℓ : ℕ) [Fact ℓ.Prime] {J₀} (h₀ : J₀ ∈ w715738 L) (g : w427199 n ℚ_[ℓ]) (u : IsUnit g) (a : w954675 L g) : ∃ (L' : w148367 n) (J : w295602 n ℝ)
    (h : J ∈ w715738 L') (e : ℕ) (A A' : w427199 n ℤ) (α : w427199 n ℚ), w063846.v463352 ⟨n, L, J₀, h₀⟩ ⟨n, L', J, h⟩ α ∧ (w825663 L' ℤ).det = (w825663 L ℤ).det ∧
      A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
      (∀ i k, ‖(α.map Rat.cast * g⁻¹ : w427199 n ℚ_[ℓ]) i k‖ ≤ 1) ∧ ∀ i k, ‖(g * α⁻¹.map Rat.cast : w427199 n ℚ_[ℓ]) i k‖ ≤ 1 := by
  have i := mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u)
  obtain ⟨e, e', j, s, s', b, b'⟩ := w502884 i
  replace b := w777762.1 b
  replace b' := w777762.1 b'
  have j' := mul_eq_one_comm.1 j
  choose β hβ using fun k p => w573527 (w808579 (L := L) (T := 0) s s' (.inl (k, p))) (by
    have := w808579 (L := L) (T := 0) b b' (.inl (k, p))
    rwa [w498550 a (mul_eq_one_comm.1 i) (by ext; simp [mulVec, dotProduct]), ← w182145] at this)
  obtain ⟨L', -, a'⟩ := w249103 (L := L) j (β := of β) fun k p => (hβ k p).symm
  have p := (a'.v382633 j').1.w715738 (a'.v382633 j').2 h₀
  have dg : ‖g.det‖ = 1 := by
    have := congrArg det (a.w825663 i)
    rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (w084195 h₀)] at this
    rcases mul_self_eq_one_iff.1 this with v | v <;> simp [v]
  have dq : ∀ X : w427199 n ℚ, (v083616 ℚ_[ℓ] X).det = (X.det : ℚ) := fun X => ((Rat.castHom ℚ_[ℓ]).map_det X).symm
  obtain ⟨z, hz⟩ := w573527 (w864726 s) (by
    have : ‖_‖ ≤ 1 := w864726 b
    rwa [det_mul, norm_mul, dg, one_mul, dq] at this)
  obtain ⟨z', hz'⟩ := w573527 (w864726 s') (by
    have : ‖_‖ ≤ 1 := w864726 b'
    rwa [det_mul, norm_mul, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, dg, inv_one, mul_one, dq] at this)
  have ex : ∀ X : w427199 n ℚ, w231743 (w447730 ℓ) X → ∀ᶠ m : ℕ in Filter.atTop, ∃ A : w427199 n ℤ, A.map (Int.cast : ℤ → ℚ) = (ℓ ^ m : ℚ) • X := fun X h => by
    choose k w hw using h
    filter_upwards [Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => Filter.eventually_ge_atTop (k p q)] with m hm
    refine ⟨of fun p q => ℓ ^ (m - k p q) * w p q, Matrix.ext fun p q => ?_⟩
    rw [map_apply, of_apply, Int.cast_mul, ← hw, Int.cast_pow, Int.cast_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hm p q)]
    rfl
  obtain ⟨m, ⟨A, hA⟩, A', hA'⟩ := ((ex e' s').and (ex e s)).exists
  refine ⟨L', _, p, m, A, A', e', a'.v939934 j' h₀ p (mem_connectedComponentIn p), ?_, hA, ?_⟩
  · have k : ∀ L : w148367 n, (w825663 L ℚ).det = (w825663 L ℤ).det := fun L => by rw [Int.cast_det]; rfl
    have t := congrArg det (a'.w825663 j')
    have t' := congrArg det j
    rw [det_mul, hz, hz', det_one] at t'
    rw [det_mul, det_mul, det_transpose, hz', k, k] at t
    norm_cast at t t'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' t' with v | v <;> simpa [v.2]       using t
  · rw [inv_eq_left_inv j]
    exact ⟨hA', b', b⟩
end w581521.w355979.C
