import P.M15173
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w707307
open Matrix Complex Filter Topology w581521.L w172291 w524098
variable {D : w063846} {N M : ℕ} {u v : w427199 D.n ℤ} {γ β : w473129 D.n} {y : w295602 D.n ℝ}

theorem v456095 (c2 : F.w171972) (h : γ ∈ D.w499190 3) (hy : y ∈ D.X) (e : v089970 γ y = y) : γ = 1 := by
  have b : w398963 (⊥ : w508236 D.n) = ⊥ := le_bot_iff.1 (w934931.2 fun x a => by
    rw [show x = 0 from a]; exact funext fun _ => Rat.cast_zero)
  have w : D.v460018 ⊥ y = {y} := Set.ext fun x => ⟨fun a => sub_eq_zero.1 (b.le a.2), fun a => by
    rw [show x = y from a]; exact ⟨hy, by rw [sub_self]; exact zero_mem _⟩⟩
  have := (c2 D ⊥ y γ h ⟨⟨hy, fun x a z _ => by rw [show x = 0 from a, w611040, zero_mulVec]; rfl, fun x a => by
    rw [show w729349 x = 0 from b.le (w663332 a), mulVec_zero]; exact zero_mem _⟩, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((mulVec_injective (funext fun z => (this z (w860166.2 fun x a => by
    rw [show x = 0 from a, w611040, zero_mulVec])).trans (one_mulVec z).symm)).trans w533388.symm))
def w915899 (D : w063846) (a : w295602 D.n ℤ) : Prop := ∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0
def w850611 {R : Type} [CommRing R] (z : w427199 D.n R) : Prop := w581521.N.v298013 D z ∧ ∀ a, w915899 D a → z *ᵥ (Int.castRingHom R ∘ a) = Int.castRingHom R ∘ a
section
variable {R : Type} [CommRing R] {z z' : w427199 D.n R}
theorem w850611.mul (a : w850611 z) (b : w850611 z') : w850611 (z * z') := ⟨w487337 a.1 b.1, fun x h => by rw [← mulVec_mulVec, b.2 x h, a.2 x h]⟩
theorem w850611.v308409 (a : w850611 z) : w850611 z⁻¹ := ⟨w570534 a.1, fun x h => by
  conv_lhs => rw [← a.2 x h, mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
theorem w840399 (el : w159209) (h : γ ∈ D.w499190 3) : w850611 (w277309 R γ.1) :=
  ⟨w599469 _ ⟨(isUnit_iff_isUnit_det _).1 γ.isUnit, (((w229411 D 3).1 γ).1 h).1.1⟩, fun a k => by
    have := ((el D).2.2.1 γ h).2 (w684624 a) k
    rw [w101144, show γ.1 *ᵥ a = a from funext fun i => Int.cast_injective (α := ℚ)
      ((congrFun (w101144 (Int.castRingHom ℚ) γ.1 a) i).symm.trans (congrFun this i))]⟩
end
theorem w669610 : w850611 (w277309 (ZMod N) u) ↔ IsUnit (w277309 (ZMod N) u) ∧ ∀ a, w217210 N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧
    (w915899 D a → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i) := by
  have k : ∀ a, w277309 (ZMod N) u *ᵥ (Int.castRingHom _ ∘ a) = Int.castRingHom _ ∘ a ↔ ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i := fun a => by
    rw [w101144, funext_iff]
    exact forall_congr' fun i => eq_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) _ N)
  refine ⟨fun h => ⟨w412582 h.1, fun a => ⟨w545402.2 (by rw [map_mul, map_mul, w600122, w600122, ← w101144, h.1.2]), fun c => (k a).1 (h.2 a c)⟩⟩,
    fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 h.1, (w925456.w174673 _ u).2 fun j => w545402.1 (h.2 _).1⟩, fun a c => (k a).2 ((h.2 a).2 c)⟩⟩
theorem w728312 (h : γ ∈ D.w499190 3) (e : w277309 (ZMod N) γ.1 = 1) : γ ∈ D.w499190 N :=
  ((w229411 D N).1 γ).2 ⟨(((w229411 D 3).1 γ).1 h).1, w545402.2 (e.trans (map_one _).symm)⟩
theorem v105279 (h : M ∣ N) (e : w277309 (ZMod N) u = w277309 (ZMod N) v) : w277309 (ZMod M) u = w277309 (ZMod M) v :=
  w545402.1 fun i j => (Int.natCast_dvd_natCast.2 h).trans (w545402.2 e i j)

theorem w708359 (w924829 : F.w311857) (w236842 : w980100.w912355) (f670928 : w612598) (w720830 : w348088) (D : w063846) : ∃ (N₁ : ℕ) (ι : Type) (_ : Fintype ι) (γ : ι → w473129 D.n), 0 < N₁ ∧
    (∀ i, γ i ∈ D.w499190 3) ∧ ∀ M u v, w850611 (w277309 (ZMod (N₁ * M)) u) → w850611 (w277309 (ZMod (N₁ * M)) v) → (∀ i, ∃ b : w427199 D.n (ZMod (N₁ * M)),
      w277309 (ZMod (N₁ * M)) u * w277309 (ZMod (N₁ * M)) (γ i).1 = b * w277309 (ZMod (N₁ * M)) u ∧
        w277309 (ZMod (N₁ * M)) v * w277309 (ZMod (N₁ * M)) (γ i).1 = b * w277309 (ZMod (N₁ * M)) v) → w217210 M u v := by
  obtain ⟨e, he, -⟩ := f670928 D
  obtain ⟨V, t, s, sp⟩ := w236842 D 3 three_pos dvd_rfl
  obtain ⟨π, h, w510753⟩ := v424999 w924829 f670928 w720830 he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (w510753 (Pi.single i 1)))
  choose γ w674276 w780643 using fun i j => (g i j).2
  obtain ⟨⟨b, w277002⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim (fun p : Σ i, Fin (n i) => c p.1 p.2) fun p : Fin D.n × Fin D.n => π p.1 p.2)
  choose z hz using hb
  have w450000 : (w825663 D.L ℤ).det ≠ 0 := fun k => w084195 (R := ℚ) D.mem (by
    rw [show w825663 D.L ℚ = w277309 ℚ (w825663 D.L ℤ) from rfl, ← RingHom.map_det, k, map_zero])
  have w314287 := Int.natAbs_pos.2 (mul_ne_zero w450000 (nonZeroDivisors.ne_zero w277002))
  refine ⟨_, Σ i, Fin (n i), inferInstance, fun p => γ p.1 p.2, w314287, fun p => w674276 _ _, fun M u v hu w573381 H l i => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : w295602 D.n ℤ, Int.castRingHom ℚ ∘ a = b • π *ᵥ Pi.single i 1 :=
    ⟨fun k => z (.inr (k, i)), funext fun k => (hz _).trans (by simp)⟩
  have a1 : ad D.L ℤ a = ∑ j, z (.inl ⟨i, j⟩) • ((γ i j).1 - 1) := Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
    show w277309 ℚ _ = w277309 ℚ _
    rw [w600122, ha, w945512, map_zsmul, ← w945512, ← hg, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, ← w780643, ← smul_assoc, ← Int.cast_smul_eq_zsmul ℚ (z _)]
      exact congrArg (· • _) (hz (.inl ⟨i, j⟩)).symm)
  have a2 : w915899 D (b • Pi.single i 1 - a) := fun y hy => by
    have e0 : w684624 (b • Pi.single i 1 - a) = (1 - π) *ᵥ (b • Pi.single i 1) := by
      rw [sub_mulVec, one_mulVec, mulVec_smul, ← ha, ← w818388 (Int.castRingHom ℚ)]
      exact funext fun k => by simp [w684624]
    have := (he.2 (w729349 (w684624 (b • Pi.single i 1 - a)))).2 y hy
    rwa [show e *ᵥ _ = 0 by rw [e0, ← w506176, mulVec_mulVec, show w343542 (1 - π) = w343542 1 - w343542 π from map_sub (w246276 ℝ) _ _, w261683, mul_sub,
      mul_one, h.f670928, sub_self, zero_mulVec], sub_zero] at this
  refine Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 w314287.ne') ?_
  rw [← Nat.cast_mul, Int.natCast_natAbs, ← abs_dvd_abs, abs_mul, abs_abs, ← abs_mul, abs_dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize ((w825663 D.L ℤ).det * b).natAbs * M = N at *
  have w := w573381.v308409.mul hu
  have w579066 := mul_nonsing_inv_cancel_left _ (w277309 (ZMod N) u) w573381.1.1
  have w247127 : ∀ j, (w277309 (ZMod N) v)⁻¹ * w277309 (ZMod N) u * w277309 (ZMod N) (γ i j).1 = w277309 (ZMod N) (γ i j).1 * ((w277309 (ZMod N) v)⁻¹ * w277309 (ZMod N) u) := fun j =>
    (w412582 w573381.1).mul_left_cancel (by
      obtain ⟨c, c1, c2⟩ := H ⟨i, j⟩
      rw [← mul_assoc, w579066, ← mul_assoc, c1, c2, mul_assoc, w579066])
  generalize (w277309 (ZMod N) v)⁻¹ * w277309 (ZMod N) u = x at *
  have w187560 : ad D.L (ZMod N) ((x - 1) *ᵥ (Int.castRingHom _ ∘ a)) = 0 := by
    rw [sub_mulVec, one_mulVec, w550753, sub_eq_zero]
    refine (w412582 w.1).mul_right_cancel ?_
    rw [← w.1.2, ← w600122, a1, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, w247127, mul_one, one_mul]
  have w850106 : (x - 1) *ᵥ (Int.castRingHom _ ∘ a) = b • (x - 1) *ᵥ Pi.single i 1 := by
    have := w.2 _ a2
    rw [show Int.castRingHom (ZMod N) ∘ (b • Pi.single i 1 - a) = b • Pi.single i 1 - Int.castRingHom _ ∘ a from by
      rw [← w818388 (Int.castRingHom (ZMod N))]; exact funext fun k => by simp, mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
    rw [← mulVec_smul, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this]
  have w392929 := congrArg (fun t => (w277309 (ZMod N) v *ᵥ (w825663 D.L (ZMod N)).adjugate *ᵥ t) l)
    (show w825663 D.L (ZMod N) *ᵥ (b • (x - 1) *ᵥ Pi.single i 1) = 0 from funext fun k => by
      rw [← single_one_dotProduct k (_ *ᵥ _), w891079, ← w850106, w187560, mul_zero, trace_zero]; rfl)
  simp only [mulVec_zero] at w392929
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_sub, w579066,
    mul_one, ← map_sub, mulVec_single_one, show w825663 D.L (ZMod N) = w277309 (ZMod N) (w825663 D.L ℤ) from rfl, ← RingHom.map_det] at w392929
  simpa [mul_assoc] using w392929

theorem v418731 (T : Set ℂ) (f : T.Finite) (h : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ z ∈ T, σ z = z := by
  haveI := f.to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ z hz => ?_⟩
  have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
    have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact hτ
    | algebraMap q => simp
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
    | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
  exact f ⟨z, IntermediateField.subset_adjoin _ _ hz⟩

end w581521.w240050.w707307
