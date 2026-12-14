import P.M49966
import P.M34773
import P.M61722

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w125949
open Matrix w581521.L w581521.w063846 w581521.H w581521.w399875.Ab
open w581521.v286093 (w627527)
open w175273 (w345746)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n l : ℕ} {D : w063846} {G : Type} [Group G] {ρ : Bool → G →* D.w499190 3} {𝒯 : Set (Bool → w295602 D.n ℝ)} {Λ : Set (w427199 D.n ℤ)}
  {U V W : w508236 D.n} {x y : w295602 D.n ℝ} {v w : w427199 D.n ℤ}

theorem w747341 {E : Type} [AddCommGroup E] [Module ℚ E] (B : w295602 n ℚ →ₗ[ℚ] w295602 n ℚ →ₗ[ℚ] E) (a M : w427199 n ℚ) :
    ∑ i, ∑ j, (a * M * aᵀ) i j • B (Pi.single i 1) (Pi.single j 1) = ∑ k, ∑ l, M k l • B (a *ᵥ Pi.single k 1) (a *ᵥ Pi.single l 1) := by
  have e : ∀ k, a *ᵥ Pi.single k 1 = ∑ i, a i k • (Pi.single i 1 : w295602 n ℚ) := fun k => by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have s : ∀ f : Fin n → Fin n → Fin n → Fin n → E, ∑ i, ∑ j, ∑ l, ∑ k, f i j l k = ∑ k, ∑ l, ∑ j, ∑ i, f i j l k := fun f =>
    calc _ = ∑ p : (Fin n × Fin n) × Fin n × Fin n, f p.1.1 p.1.2 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by simp only [Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.sum_smul]
  rw [s]
  simp only [mul_comm, mul_left_comm]
theorem w105918 (α : D.w499190 3) (h : w345746 D y v w) : w345746 D (v089970 α.1 y) (α.1.1 * v * α.1⁻¹.1) (α.1.1 * w * α.1⁻¹.1) := by
  obtain ⟨V, N, p, q, t, pr, e⟩ := h
  have w109143 := w497977.v905798 α
  refine ⟨_, N, _, q, (w497977.w599009 α t.1).2.2 t, v345141 w109143 pr, ?_⟩
  have m : ∀ u : w427199 D.n ℤ, (α.1.1 * u * α.1⁻¹.1).map (Int.cast : ℤ → ℚ) = w656176 ℚ α.1 * u.map Int.cast * w656176 ℚ α.1⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℚ)))
  have i := (w619373 (R := ℚ) α.1).2
  have u := (w084195 (R := ℚ) D.mem).isUnit
  have k : w656176 ℚ α.1⁻¹ * (w825663 D.L ℚ)⁻¹ = (w825663 D.L ℚ)⁻¹ * (w656176 ℚ α.1)ᵀ := by
    linear_combination (norm := noncomm_ring) -(w825663 D.L ℚ)⁻¹ * w924887 (R := ℚ) w109143 * w656176 ℚ α.1⁻¹ * (w825663 D.L ℚ)⁻¹ -
      nonsing_inv_mul _ u * w656176 ℚ α.1⁻¹ * (w825663 D.L ℚ)⁻¹ + (w825663 D.L ℚ)⁻¹ * (w656176 ℚ α.1)ᵀ * w825663 D.L ℚ * (w619373 (R := ℚ) α.1).1 * (w825663 D.L ℚ)⁻¹ +
      (w825663 D.L ℚ)⁻¹ * (w656176 ℚ α.1)ᵀ * mul_nonsing_inv _ u
  rw [m, m, m, e, mul_assoc _ (w656176 ℚ α.1⁻¹), k, ← mul_assoc, mul_assoc _ (p.map _), mul_smul_comm, smul_mul_assoc]
  generalize v.map (Int.cast : ℤ → ℚ) = z
  refine congrArg _ (Eq.trans ?_ (w747341 (LinearMap.mk₂ ℚ (fun a b => ⁅w447472 D.L ℚ a, ⁅w447472 D.L ℚ b, w656176 ℚ α.1 * z * w656176 ℚ α.1⁻¹⁆⁆)
    (by simp) (by simp) (by simp) (by simp)) _ _).symm)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  change _ = ⁅ad D.L ℚ _, ⁅ad D.L ℚ _, _⁆⁆
  have j : ∀ A, w656176 ℚ α.1⁻¹ * (w656176 ℚ α.1 * A) = A := fun A => by rw [← mul_assoc, i, one_mul]
  simp only [w490301 w109143, Ring.lie_def, mul_sub, sub_mul, mul_assoc, j]

def w294945 (C : Set (w427199 n ℤ)) (l : ℕ) (P : w427199 n ℤ → Prop) : Prop :=
  (∀ w, P w) ∨ ∃ K : Submodule (ZMod l) (w427199 n (ZMod l)), (∃ w ∈ C, w293067 l w ∉ K) ∧ ∀ w, w293067 l w ∉ K → P w
theorem v207764 {ι : Type} [Fintype ι] {C : Set (w427199 n ℤ)} {P : ι → w427199 n ℤ → Prop} (hl : l.Prime) (c : Fintype.card ι < l)
    (h : ∀ i, w294945 C l (P i)) : ∃ w ∈ Submodule.span ℤ C, ∀ i, P i w := by
  classical
  have := Fact.mk hl
  choose K a b using fun i : {i // ¬ ∀ w, P i w} => (h i).resolve_left i.2
  obtain ⟨u, -, m⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ
    (fun i => (K i).comap (Submodule.span (ZMod l) (w293067 l '' C)).subtype) (fun i e => (a i).elim fun w k =>
      k.2 (Submodule.eq_top_iff'.1 e ⟨_, Submodule.subset_span ⟨w, k.1, rfl⟩⟩)) (by
        rw [ENat.card_eq_coe_fintype_card, ZMod.card]
        exact_mod_cast (Fintype.card_subtype_le _).trans_lt c))
  obtain ⟨w, k, e⟩ : ∃ w ∈ Submodule.span ℤ C, w293067 l w = u.1 := Submodule.span_induction
    (p := fun u _ => ∃ w ∈ Submodule.span ℤ C, w293067 l w = u) (by rintro _ ⟨w, k, e⟩; exact ⟨w, Submodule.subset_span k, e⟩)
    ⟨0, zero_mem _, by ext; simp⟩ (fun _ _ _ _ ⟨w, k, e⟩ ⟨w', k', e'⟩ => ⟨_, add_mem k k', by rw [← e, ← e']; ext; simp⟩)
    (fun s _ _ ⟨w, k, e⟩ => ⟨_, Submodule.smul_mem _ (s.cast : ℤ) k, by
      rw [← e]; ext; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ZMod.intCast_cast, ZMod.cast_id', id]⟩) u.2
  exact ⟨w, k, fun i => by_contra fun q => q (b ⟨i, fun z => q (z w)⟩ w fun z => m
    (Set.mem_biUnion (Finset.mem_univ (⟨i, fun z => q (z w)⟩ : {i // ¬ ∀ w, P i w})) (show u.1 ∈ _ from e ▸ z)))⟩
theorem w616158 {C : Set (w427199 n ℤ)} {P : w427199 n ℤ → Prop} {q : Prop} (h : q → w294945 C l P) : w294945 C l fun w => q → P w := by
  by_cases k : q
  exacts [Or.imp (fun a w _ => a w) (fun ⟨K, a, b⟩ => ⟨K, a, fun w m _ => b w m⟩) (h k), .inl fun _ a => absurd a k]
theorem w689606 (α : D.w499190 3) {P P' : w427199 D.n ℤ → Prop} (k : ∀ w, P (α.1.1 * w * α.1⁻¹.1) → P' w)
    (h : w294945 {w | w345746 D (v089970 α.1 y) (α.1.1 * v * α.1⁻¹.1) w} l P) : w294945 {w | w345746 D y v w} l P' := by
  refine h.imp (fun a w => k w (a _)) fun ⟨K, ⟨w, a, b⟩, c⟩ => ⟨K.comap (LinearMap.mulRight _ (w293067 l α.1⁻¹.1) ∘ₗ
    LinearMap.mulLeft _ (w293067 l α.1.1)), ⟨α.1⁻¹.1 * w * α.1.1, ?_, fun m => b ?_⟩, fun w m => k w (c _ (by rwa [w497977.w305434, w497977.w305434]))⟩
  · have := w105918 α⁻¹ a
    rw [Subgroup.coe_inv, w497977.w303234, inv_inv] at this
    simpa only [Set.mem_ofPred_eq, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using this
  · have : w293067 l α.1.1 * w293067 l (α.1⁻¹.1 * w * α.1.1) * w293067 l α.1⁻¹.1 ∈ K := m
    simpa only [← w497977.w305434, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using this

def w708367 (Λ : Set (w427199 D.n ℤ)) (a : w295602 D.n ℝ) : Prop := ∀ z : w427199 D.n ℝ, (∀ u ∈ w869456 Λ, Commute u z) → w387423 a a z = 0
theorem w337623 {z : w427199 D.n ℝ} (h : ∀ u ∈ Λ, Commute (w678029 u) z) : ∀ u ∈ w869456 Λ, Commute u z := fun u m =>
  sub_eq_zero.1 (w237358 (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (fun u k => sub_eq_zero.2 (h u k)) u m)
theorem w594955 (Λ : Set (w427199 D.n ℤ)) : ∃ W : w508236 D.n, ∀ a, a ∈ w398963 W ↔ w708367 Λ a := by
  have f : ∀ (φ : ℝ →ₗ[ℚ] ℚ) (A : w427199 D.n ℝ) (z : w427199 D.n ℚ), (A * w343542 z).map φ = A.map φ * z ∧ (w343542 z * A).map φ = z * A.map φ :=
    fun φ A z => by
      constructor <;> ext <;> simp only [w343542, mul_apply, map_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
      · rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
      · rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have t : ∀ u : w427199 D.n ℤ, w678029 u = w343542 (u.map Int.cast) := fun u => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨⨅ (z : w427199 D.n ℚ) (_ : ∀ u ∈ Λ, Commute (u.map Int.cast) z),
    LinearMap.eqLocus (LinearMap.mulRight ℚ z ∘ₗ w447472 D.L ℚ) (LinearMap.mulLeft ℚ z ∘ₗ w447472 D.L ℚ), fun a => ⟨fun m z c => ?_, fun h => ?_⟩⟩
  · refine sub_eq_zero.2 ((w934931 (W := LinearMap.eqLocus (LinearMap.mulRight ℝ z ∘ₗ w447472 D.L ℝ) (LinearMap.mulLeft ℝ z ∘ₗ w447472 D.L ℝ))).2
      (fun b k => ?_) m)
    change ad D.L ℝ _ * z = z * ad D.L ℝ _
    rw [w691207]
    refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 k (z.map φ)) fun u q =>
      (f φ z _).2.symm.trans ((congrArg (·.map φ) (t u ▸ (c _ (w696644 q)).eq)).trans (f φ z _).1)
    rw [map_sub, sub_eq_zero]
    exact congrFun₂ ((f φ z _).2.trans (Eq.trans this (f φ z _).1.symm)) i j
  · refine w990276.2 fun φ => (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun c => ?_
    have e : (ad D.L ℝ a).map φ = ad D.L ℚ (φ ∘ a) := by
      ext; simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h (w343542 z) (w337623 fun u q => by
      rw [t]; exact (w932100 _ _).symm.trans ((congrArg w343542 (c u q).eq).trans (w932100 _ _)))))
    exact show ad D.L ℚ (φ ∘ a) * z = z * ad D.L ℚ (φ ∘ a) from e ▸ (f φ _ z).1.symm.trans (Eq.trans this (f φ _ z).2)
theorem w708367.ad (st : Stab (w387423 y y) Λ) (h : w708367 Λ x) : w708367 Λ (ad D.L ℝ y *ᵥ x) := fun z c => by
  have a := h z c
  have b := h (w387423 y y z) fun u m => by
    have p := (c u m).eq
    have q := (c _ (st u m)).eq
    rw [w775884] at q ⊢
    change _ * _ = _ * _
    linear_combination (norm := noncomm_ring) w581521.ad D.L ℝ y * p - p * w581521.ad D.L ℝ y - q
  simp only [w775884, w343292] at a b ⊢
  linear_combination (norm := noncomm_ring) w581521.ad D.L ℝ y * a - a * w581521.ad D.L ℝ y - b
def w230289 (𝒯 : Set (Bool → w295602 D.n ℝ)) (v : w427199 D.n ℤ) (y : w295602 D.n ℝ) : Prop := ∃ V W, D.v970510 V y ∧ V ≠ ⊥ ∧ V ≤ W ∧ w398963 W ⊓ D.pp y ≤ w398963 V ∧
  (∀ t ∈ 𝒯, D.w496948 W (t false)) ∧ ∀ a ∈ w398963 V, w387423 a a (w678029 v) = 0
theorem v054026 (lv : F.w249175) (F : w889322 ρ 𝒯) {s} (hs : s ∈ 𝒯) (i : v601406 (ρ false) (ρ false) Λ) (st : Stab (w387423 (s false) (s false)) Λ)
    (t : D.v970510 V (s false)) (e : ∀ a ∈ D.pp (s false), a ∈ w398963 V ↔ w708367 Λ a) (b : w708367 Λ x) (ne : ad D.L ℝ (s false) *ᵥ x ≠ 0)
    (z : ∀ a ∈ w398963 V, w387423 a a (w678029 v) = 0) : w230289 𝒯 v (s false) := by
  obtain ⟨W, m⟩ := w594955 Λ
  have w582664 : D.Sub W := fun a p a' p' => w619814.1 ((m _).2 fun z c => by
    have u := (m _).1 (w663332 p) z c
    have u' := (m _).1 (w663332 p') z c
    rw [← w412362]
    simp only [w775884, w343292] at u u' ⊢
    linear_combination (norm := noncomm_ring) ad D.L ℝ (w729349 a) * u' + u * ad D.L ℝ (w729349 a') - ad D.L ℝ (w729349 a') * u - u' * ad D.L ℝ (w729349 a))
  have k := @w938308 _ _ _ _ _ lv F W fun γ a p => w619814.1 (by
    rw [v286093.w149188, v286093.w555126]
    refine (m _).2 fun z c => ?_
    have g := m768693 (ρ false γ)
    have g' := v825352 (ρ false γ)
    have := (m _).1 (w663332 p) (w678029 (ρ false γ)⁻¹.1.1 * z * w678029 (ρ false γ).1.1) fun u q => by
      have := (c _ (w869499 (i γ) u q)).eq
      change _ * _ = _ * _
      generalize w678029 (ρ false γ).1.1 = A, w678029 (ρ false γ)⁻¹.1.1 = B at *
      linear_combination (norm := noncomm_ring) B * this * A - g' * u * B * z * A + B * z * A * u * g'
    rw [w775884] at this ⊢
    rw [w104569 lv]
    generalize w678029 (ρ false γ).1.1 = A, w678029 (ρ false γ)⁻¹.1.1 = B, ad D.L ℝ (w729349 a) = X at *
    linear_combination (norm := noncomm_ring) A * this * B - A * X * B * z * g + g * z * A * X * B)
  refine ⟨V, W, t, fun h0 => ne ?_, t.2 W w582664 fun a p => (m a).2 ((e a p.2).1 p.1), fun a p => (e a p.2).2 ((m a).1 p.1),
    fun τ hτ => ⟨(F.mem τ hτ).1 _, w582664, fun a p => ?_⟩, z⟩
  · refine (w934931 (U := V) (W := ⊥)).2 (fun w k => ?_) ((e _ ⟨_, rfl⟩).2 (b.ad st))
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · rw [← sub_add_cancel (τ false) (s false), w512220, add_mulVec]
    exact add_mem (k hτ hs (w663332 p)) ((m _).2 (((m _).1 (w663332 p)).ad st))

end w581521.w399875.w125949
