import P.M92669
import P.M01846
import P.M35441

set_option autoImplicit false
noncomputable section
namespace w174642.U
open Matrix v805736 w174642.B
open w810138 (w300491 v460876 w467740 w613553 v089970 v232593 w499241 w040329 toR w238469 v804937 v972529 w129794 w883958 w005260 w672972 w163463)
open w581521 (w148367 ad w825663 w715738 w323984)
open v805736.w305071.N (w810407 w283547 w996366 v620455 w301467 w872350 w604895 w326600 w426042 w468761)
open v805736.w305071.N renaming ad → w391106
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

theorem den {κ : Type} [Fintype κ] (A : κ → v460876 g ℚ) :
    ∃ (D : ℤ) (C : κ → v460876 g ℤ), (D : ℝ) ≠ 0 ∧ ∀ k, w283547 (C k) = (D : ℝ) • toR (A k) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × w613553 g × w613553 g => A p.1 p.2.1 p.2.2
  choose c hc using h
  exact ⟨D, fun k => of fun i j => c (k, i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero D.2), fun k =>
    Matrix.ext fun i j => by simpa [w283547, toR] using congrArg (Rat.cast : ℚ → ℝ) (hc (k, i, j))⟩

theorem w283938 (δ ε : w467740 g) (Y) : w391106 (δ * ε) Y = w391106 δ (w391106 ε Y) := by
  rw [v620455, v620455, v620455]
  simp only [_root_.mul_inv_rev, Submonoid.coe_mul, map_mul, mul_assoc]

theorem w822997 (Y : v460876 g ℝ) : w391106 1 Y = Y := by
  rw [v620455, inv_one, Submonoid.coe_one, map_one, mul_one, one_mul]

open scoped MatrixOrder in
theorem w523857 {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosDef) :
    ∃ C : ℝ, ∀ X, (P * X).PosSemidef → ∀ i, (P * X) i i ≤ C * X.trace := by
  obtain ⟨c, c0, H⟩ := w810138.w994896.w982392 h.inv
  refine ⟨c⁻¹, fun X p i => (le_inv_mul_iff₀ c0).2 ?_⟩
  obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  conv_rhs => rw [← nonsing_inv_mul_cancel_left P X ((isUnit_iff_isUnit_det _).1 h.isUnit), e, ← mul_assoc,
    trace_mul_comm]
  rw [e, mul_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left ((sq (B k i)).ge.trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (B k j)) (Finset.mem_univ i))) c0.le).trans (H (B k))

theorem index {G A : Type} [Group G] (H : Subgroup G) (f : G → A) (h : (Set.range f).Finite)
    (k : ∀ a b, f a = f b → a * b⁻¹ ∈ H) : H.FiniteIndex := by
  have := h.to_subtype
  have := Finite.of_injective (fun q : G ⧸ H => (⟨f q.out⁻¹, _, rfl⟩ : Set.range f)) fun p q e => by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (inv_inv q.out ▸ k _ _ (Subtype.ext_iff.1 e))
  exact H.finiteIndex_of_finite_quotient

variable {c : v748001 L J₀ g m}

theorem w456816 (l1 : v804937) {τ x} (h : c.w878349 τ x) (u) :
    w040329 τ * w258383 ℝ c u * w040329 τ = -w258383 ℝ c ((1 + (2 : ℝ) • ad L ℝ x ^ 2) *ᵥ u) := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_add, map_smul, ← w573169,
    ← smul_right_inj (two_ne_zero' ℝ), smul_neg, smul_add, smul_sub, ← mul_smul_comm 2 _ (w258383 ℝ c _),
    ← smul_mul_assoc 2 (w258383 ℝ c _), ← w573169, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) a * w258383 ℝ c u + w258383 ℝ c u * a

theorem w317680 (l1 : v804937) {τ x} (h : c.w878349 τ x) (w) : w040329 τ * w982633 ℝ c w * w040329 τ = -w982633 ℝ c w := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [← show w982633 ℝ c w * c.v463679 x = c.v463679 x * _ from ((w384556 c w x).smul_right 2).add_right (w689435 c w _), mul_assoc, a,
    mul_neg_one]

theorem w836520 {γ} (h : w323984 L J₀ γ) (x) : (1 + (2 : ℝ) • ad L ℝ (w656176 ℝ γ *ᵥ x) ^ 2) * w656176 ℝ γ =
    w656176 ℝ γ * (1 + (2 : ℝ) • ad L ℝ x ^ 2) := by
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, ← w787498 h, ← mul_assoc,
    ← w787498 h, mul_assoc]

theorem v657442 (w285968 : w129794) (x w) : w238469 (w258383 ℝ c x + w982633 ℝ c w) := by
  obtain ⟨s, a, b⟩ := (w285968 g).2.1
  exact (b _).1 (Submodule.span_mono (Set.image_mono fun A h => (a A).2 (w771417 c w285968 A h)) ((w990276 c _).2 ⟨x, w, rfl⟩))

theorem norm (l1 : v804937) (w285968 : w129794) (p : J₀ ∈ w715738 L) : ∃ C : ℝ, ∀ γ, w323984 L J₀ γ → ∀ τ, c.w878349 τ (w656176 ℝ γ *ᵥ J₀) → ∀ i,
    w810407 (w040329 τ) (w258383 ℝ c (w656176 ℝ γ *ᵥ Pi.single i 1)) (w258383 ℝ c (w656176 ℝ γ *ᵥ Pi.single i 1)) ≤ C := by
  obtain ⟨C, H⟩ := w523857 p.2
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n) ℝ, ∀ u v, u ⬝ᵥ T *ᵥ v = (w258383 ℝ c u * w258383 ℝ c v).trace :=
    ⟨of fun i j => (toR (c.ρ i) * toR (c.ρ j)).trace, fun u v => by
      rw [w698773, w698773, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec,
        Finset.mul_sum, of_apply, smul_eq_mul, toR, mul_assoc, mul_comm (v _)]⟩
  have w419095 := (conjTranspose_eq_transpose_of_trivial _).symm.trans p.2.1
  refine ⟨C * ((w825663 L ℝ)⁻¹ * T).trace, fun γ a τ o i => ?_⟩
  have k : ∀ u v, u ⬝ᵥ (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) * (w656176 ℝ γ⁻¹ * ((w825663 L ℝ)⁻¹ * T * w656176 ℝ γ))) *ᵥ v =
      w810407 (w040329 τ) (w258383 ℝ c (w656176 ℝ γ *ᵥ u)) (w258383 ℝ c (w656176 ℝ γ *ᵥ v)) := fun u v => by
    rw [w810407, w456816 l1 o, neg_mul (w258383 ℝ c _), trace_neg, ← hT, mulVec_mulVec u, w836520 a, ← w419095,
      transpose_neg, transpose_mul, w804354, neg_mul, neg_mulVec, dotProduct_neg, mul_assoc, ← mul_assoc (w825663 L ℝ),
      show w825663 L ℝ * w656176 ℝ γ⁻¹ = (w656176 ℝ γ)ᵀ * w825663 L ℝ by
        conv_lhs => rw [← w924887 a, mul_assoc, (w619373 γ).1, mul_one], mul_assoc, mul_assoc _ T,
      mul_nonsing_inv_cancel_left _ _ (w084195 p).isUnit, ← mul_assoc, ← transpose_mul, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec v]
  have := H _ (.of_dotProduct_mulVec_nonneg (w307637 fun u v => by
    rw [conjTranspose_eq_transpose_of_trivial, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, k, k, w810407, w810407,
      mul_assoc, trace_mul_comm, ← mul_assoc]) fun u => (w468761 l1 o.1.1 (by simpa using v657442 (c := c) w285968 _ 0)).trans_eq
        (k u u).symm) i
  rw [trace_mul_comm, mul_assoc _ (w656176 ℝ γ), (w619373 γ).1, mul_one] at this
  rw [← k, mulVec_single_one, single_one_dotProduct]
  exact this

theorem w067916 (l1 : v804937) (w079641 : v972529) (w285968 : w129794) (red : w883958) (w886459 : w005260) (w407511 : w672972) (pt : w188430) : w148846 := by
  intro g n m L J₀ c p Γ a hΓ ha
  have o : ∀ γ : Γ, c.w878349 (a γ c.τ₀) (w656176 ℝ γ.1 *ᵥ J₀) := fun γ => ha γ _ _ (w481098 c l1)
  have sg : ∀ (δ : w467740 g), ∀ τ ∈ w499241 g, v089970 δ.1 τ ∈ w499241 g := fun δ τ s => by
    rw [(w079641 g).1]; exact (((w079641 g).2.2.2 _ ((w079641 g).2.1 _).1).2 _ s).1
  refine ⟨?_, ?_⟩
  · obtain ⟨r, w575353, red⟩ := red g
    obtain ⟨r', r1, w886459⟩ := w886459 g r w575353
    obtain ⟨B, w407511⟩ := w407511 (w613553 g) r' r1
    obtain ⟨D, C, w109557, hC⟩ := den (Sum.elim c.ρ c.z)
    obtain ⟨N, hN⟩ := norm (c := c) l1 w285968 p
    choose δ hδ using fun γ => red _ (o γ).1.1
    obtain ⟨F, f1, f2⟩ : ∃ F : Γ → Fin n ⊕ Fin m → v460876 g ℤ,
        (∀ γ i, w163463 (F γ (.inl i)) = (D : ℝ) • w391106 (δ γ) (w258383 ℝ c (w656176 ℝ γ.1 *ᵥ Pi.single i 1))) ∧
          ∀ γ k, w163463 (F γ (.inr k)) = (D : ℝ) • w391106 (δ γ) (w982633 ℝ c (Pi.single k 1)) :=
      ⟨fun γ k => (δ γ).1 * Sum.elim (fun i => ∑ j, γ.1.1 j i • C (.inl j)) (fun k => C (.inr k)) k * (δ γ)⁻¹.1,
        fun γ i => by
          rw [← map_smul, v620455, mulVec_single_one, w698773, Finset.smul_sum]
          refine (map_mul w283547 _ _).trans (congrArg (· * _) ((map_mul w283547 _ _).trans (congrArg _
            ((map_sum w283547 _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))))
          rw [map_zsmul, hC, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
          rfl, fun γ k => by
          rw [← map_smul, v620455, w982633, Fintype.linearCombination_apply_single, one_smul]
          exact (map_mul w283547 _ _).trans (congrArg (· * _) ((map_mul w283547 _ _).trans (congrArg _ (hC (.inr k)))))⟩
    have g1 : ∀ γ v, w391106 (δ γ) (w258383 ℝ c (w656176 ℝ γ.1 *ᵥ v)) = ∑ i, (v i / D) • w163463 (F γ (.inl i)) := fun γ v => by
      simp only [f1, smul_smul, div_mul_cancel₀ _ w109557, ← map_smul, ← mulVec_smul, ← map_sum, ← mulVec_sum,
        ← pi_eq_sum_univ']
    have g2 : ∀ γ w, w391106 (δ γ) (w982633 ℝ c w) = ∑ i, (w i / D) • w163463 (F γ (.inr i)) := fun γ v => by
      simp only [f2, smul_smul, div_mul_cancel₀ _ w109557, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
    have s1 : ∀ x, w238469 (w258383 ℝ c x) := fun x => by simpa using v657442 (c := c) w285968 x 0
    have s2 : ∀ w, w238469 (w982633 ℝ c w) := fun w => by simpa using v657442 (c := c) w285968 0 w
    obtain ⟨ν, hν⟩ := ((Set.finite_range fun k => (-w982633 ℝ c (Pi.single k 1) * w982633 ℝ c (Pi.single k 1)).trace).insert
      N).insert 1 |>.bddAbove
    have w236842 : ∀ γ k i j, |(F γ k i j : ℝ)| ≤ B * (D * (D * ν)) := fun γ k => by
      have s := (o γ).1.1
      have d := mul_self_pos.2 w109557
      refine w407511 _ _ _ (Set.range (F γ)) (w886459 _ (hδ γ)).1 (mul_assoc (D : ℝ) _ _ ▸ mul_pos d
        (one_pos.trans_le (hν (.inl rfl)))) ?_ _ ⟨k, rfl⟩ ?_
      · rintro _ ⟨j | j, rfl⟩ <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul,
          smul_eq_mul, ← mul_assoc (D : ℝ)] <;> refine mul_le_mul_of_nonneg_left ?_ d.le
        · rw [w426042 l1 (sg _ _ s) (w872350 _ (s1 _)), w604895 w079641 _ s, w301467]
          exact (hN _ (hΓ _ γ.2) _ (o γ) j).trans (hν (.inr (.inl rfl)))
        · rw [w426042 l1 (sg _ _ s) (w872350 _ (s2 _)), w604895 w079641 _ s, w301467, w810407, w317680 l1 (o γ)]
          exact hν (.inr (.inr ⟨j, rfl⟩))
      · obtain k | k := k <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm] <;>
          refine Submodule.smul_mem _ _ ?_
        · rw [w326600 l1 (sg _ _ s) (w872350 _ (s1 _)), w604895 w079641 _ s, ← map_mul, ← map_mul, w456816 l1 (o γ), map_neg,
            mulVec_mulVec, show _ * w656176 ℝ γ.1 = _ from w836520 (hΓ _ γ.2) J₀, ← mulVec_mulVec, g1]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
        · rw [w326600 l1 (sg _ _ s) (w872350 _ (s2 _)), w604895 w079641 _ s, ← map_mul, ← map_mul, w317680 l1 (o γ), map_neg, g2]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
    obtain ⟨b, hb⟩ := exists_nat_ge (B * (D * (D * ν)))
    have w136914 : ∀ (ε : w467740 g) Y, w391106 ε⁻¹ (w391106 ε Y) = Y := fun ε Y => by rw [← w283938, inv_mul_cancel, w822997]
    let H : Subgroup Γ :=
      { carrier := {γ | ∃ ε, (∀ v, w391106 ε (w258383 ℝ c v) = w258383 ℝ c (w656176 ℝ γ.1 *ᵥ v)) ∧ ∀ w, w391106 ε (w982633 ℝ c w) = w982633 ℝ c w}
        one_mem' := ⟨1, fun v => by rw [w822997, Subgroup.coe_one, w533388, one_mulVec], fun _ => w822997 _⟩
        mul_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨ε * ε', fun v => by
          rw [w283938, a', a, Subgroup.coe_mul, w283727, mulVec_mulVec], fun w => by rw [w283938, b', b]⟩
        inv_mem' := fun {γ} ⟨ε, a, b⟩ => ⟨ε⁻¹, fun v => by
          rw [← w136914 ε (w258383 ℝ c (_ *ᵥ _)), a, mulVec_mulVec, Subgroup.coe_inv, (w619373 γ.1).1, one_mulVec],
          fun w => (congrArg _ (b w).symm).trans (w136914 _ _)⟩ }
    refine ⟨H, index H F ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.finite_Icc (-b : ℤ) b).subset (by
        rintro _ ⟨γ, rfl⟩ k i j
        exact abs_le.1 (by exact_mod_cast (w236842 γ k i j).trans hb))) fun γ γ' e => ⟨(δ γ)⁻¹ * δ γ', fun v => ?_,
          fun w => by rw [w283938, g2, ← e, ← g2, w136914]⟩, fun γ ⟨ε, e1, e2⟩ => ⟨ε, Subgroup.subset_closure fun A h => ?_,
            fun τ h => ?_⟩⟩
    · rw [Subgroup.coe_mul, w283727, ← mulVec_mulVec, ← w136914 (δ γ) (w258383 ℝ c (_ *ᵥ _)), g1, e, ← g1, mulVec_mulVec,
        Subgroup.coe_inv, (w619373 γ'.1).1, one_mulVec, w283938]
    · obtain ⟨x, w, rfl⟩ := (w512826 c A).1 h
      refine ⟨_, (w512826 c _).2 ⟨w656176 ℚ γ.1 *ᵥ x, w, rfl⟩, ?_⟩
      change w283547 _ * toR _ = toR _ * w283547 _
      rw [w083930, w083930, w030402, w030402, w922917, show (fun i => ((w656176 ℚ γ.1 *ᵥ x) i : ℝ)) = w656176 ℝ γ.1 *ᵥ fun i => x i from
        funext fun i => by simp [mulVec, dotProduct], ← e1]
      conv_rhs => rw [← e2, ← map_add, v620455, mul_assoc, w996366, mul_one]
    · obtain ⟨x, -, q⟩ := pt g n m L J₀ c p τ h
      refine (l1 g).2.1 (ha γ _ _ q).1.1 (sg _ _ h.1) ?_
      rw [(ha γ _ _ q).2, w604895 w079641 _ h.1, q.2, w290572, w290572, map_add, map_smul, e1, e2]
      rfl
  · obtain ⟨r, w575353, H⟩ := w810138.w994896.w982392 p.2
    choose b hb using fun j => exists_nat_ge
      ((-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) : Matrix _ _ ℝ) j j / r)
    refine .of_finite_image (f := fun γ : Γ => γ.1.1) ((Set.Finite.pi' fun _ => Set.Finite.pi' fun j =>
      Set.finite_Icc (-b j : ℤ) (b j)).subset ?_) fun _ _ _ _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, h, rfl⟩ i j
    have e : w656176 ℝ γ.1 *ᵥ J₀ = J₀ := w785766 c ((o γ).2.symm.trans ((congrArg w040329 (h _ (w481098 c l1).1)).trans (w481098 c l1).2))
    have t := w836520 (hΓ _ γ.2) J₀
    have := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)) w575353.le).trans
      (H (w656176 ℝ γ.1 *ᵥ Pi.single j 1))
    rw [e] at t
    rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← mul_assoc, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, w924887 (hΓ _ γ.2), mulVec_single_one, mulVec_single_one,
      dotProduct_single_one, ← le_div_iff₀' w575353] at this
    have k : γ.1.1 i j ^ 2 ≤ b j := by exact_mod_cast show ((γ.1.1 i j : ℤ) : ℝ) ^ 2 ≤ b j from this.trans (hb j)
    exact abs_le.1 ((Int.le_self_sq _).trans ((sq_abs _).trans_le k))

end w174642.U
