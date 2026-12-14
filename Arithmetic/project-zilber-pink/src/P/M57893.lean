import P.M32929
import P.M58780
import P.M21339

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module
variable {n n' : ℕ} {U V : w508236 n} {y : w295602 n ℝ}

theorem w395428 {R : Type} [Field R] [CharZero R] {y : w295602 n R} :
    y ∈ Submodule.span R ((fun x i => (x i : R)) '' (U : Set (w295602 n ℚ))) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
theorem w990276 : y ∈ w398963 U ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := w395428
theorem w101330 {y : w295602 n ℂ} : y ∈ v015092 U ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := w395428
theorem w663332 {x : w295602 n ℚ} (h : x ∈ U) : w729349 x ∈ w398963 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem w619814 {x : w295602 n ℚ} : w729349 x ∈ w398963 U ↔ x ∈ U := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact ⟨fun h => (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e (x i))).mp (w990276.1 h φ), w663332⟩
theorem w934931 {W : Submodule ℝ (w295602 n ℝ)} : w398963 U ≤ W ↔ ∀ x ∈ U, w729349 x ∈ W := Submodule.span_le.trans Set.image_subset_iff
theorem w156905 : w398963 U ≤ w398963 V ↔ U ≤ V := w934931.trans (forall₂_congr fun _ _ => w619814)
theorem w889875 : y ∈ w398963 ⊤ := w990276.2 fun _ => trivial
theorem w442435 : w398963 (U ⊓ V) = w398963 U ⊓ w398963 V := Submodule.ext fun _ => by
  simp only [w990276, Submodule.mem_inf, forall_and]
theorem w227722 : v015092 (U ⊓ V) = v015092 U ⊓ v015092 V := Submodule.ext fun _ => by
  simp only [w101330, Submodule.mem_inf, forall_and]
theorem w791294 {S : Set (w508236 n)} : y ∈ w398963 (sInf S) ↔ ∀ U ∈ S, y ∈ w398963 U := by
  simp only [w990276, Submodule.mem_sInf]
  exact ⟨fun h U a φ => h φ U a, fun h φ U a => h U a φ⟩
theorem w969224 (x x' : w295602 n ℚ) : w729349 (x + x') = w729349 x + w729349 x' := funext fun _ => Rat.cast_add _ _
theorem w384980 : w398963 (U ⊔ V) = w398963 U ⊔ w398963 V := by
  refine le_antisymm (w934931.2 fun x h => ?_) (sup_le (w156905.2 le_sup_left) (w156905.2 le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact w969224 a b ▸ Submodule.add_mem_sup (w663332 ha) (w663332 hb)
theorem w506176 (α : Matrix (Fin n') (Fin n) ℚ) (x : w295602 n ℚ) : w343542 α *ᵥ w729349 x = w729349 (α *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm
theorem w932100 {m : ℕ} (α : Matrix (Fin m) (Fin n') ℚ) (β : Matrix (Fin n') (Fin n) ℚ) : w343542 (α * β) = w343542 α * w343542 β :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem w261683 : w343542 (1 : w427199 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w717446 (φ : ℝ →ₗ[ℚ] ℚ) (α : Matrix (Fin n') (Fin n) ℚ) (y : w295602 n ℝ) : φ ∘ (w343542 α *ᵥ y) = α *ᵥ (φ ∘ y) :=
  funext fun i => by simp [w343542, mulVec, dotProduct, ← Rat.smul_def]
theorem w034229 {α : Matrix (Fin n') (Fin n) ℚ} {U' : w508236 n'} : y ∈ w398963 (U'.comap α.mulVecLin) ↔ w343542 α *ᵥ y ∈ w398963 U' := by
  simp only [w990276, w717446, Submodule.mem_comap, mulVecLin_apply]
theorem w211200 (α : Matrix (Fin n') (Fin n) ℚ) : w398963 (U.map α.mulVecLin) = (w398963 U).map (w343542 α).mulVecLin := by
  simp only [w398963, Submodule.map_span, Submodule.map_coe, Set.image_image, mulVecLin_apply, w506176]
theorem w954655 : finrank ℝ (w398963 U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : w398963 U = Submodule.span ℝ (Set.range fun k => w729349 (b k)) := le_antisymm (w934931.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [w729349, -Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℝ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => w663332 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)

variable {L : w148367 n}
theorem w691207 (x : w295602 n ℚ) : ad L ℝ (w729349 x) = w343542 (ad L ℚ x) := Matrix.ext fun i j => by
  simp [ad, w343542, w729349, Matrix.sum_apply]
theorem w412362 (x x' : w295602 n ℚ) : ad L ℝ (w729349 x) *ᵥ w729349 x' = w729349 (ad L ℚ x *ᵥ x') := by
  rw [w691207, w506176]
theorem w194913 (φ : ℝ →ₗ[ℚ] ℚ) (y : w295602 n ℝ) (x : w295602 n ℚ) : φ ∘ (ad L ℝ y *ᵥ w729349 x) = ad L ℚ (φ ∘ y) *ᵥ x := by
  rw [w605519 (φ ∘ y), ← w717446, ← w691207, w605519 y]
  exact funext fun i => φ.map_neg _
theorem w922871 {W : Submodule ℝ (w295602 n ℝ)} (h : ∀ x ∈ U, ad L ℝ y *ᵥ w729349 x ∈ W) : ∀ x ∈ w398963 U, ad L ℝ y *ᵥ x ∈ W :=
  (w934931 (W := W.comap (ad L ℝ y).mulVecLin)).2 h
theorem w359305 {W : Submodule ℝ (w295602 n ℝ)} (h : ∀ x ∈ U, ∀ x' ∈ V, w729349 (ad L ℚ x *ᵥ x') ∈ W) :
    ∀ x ∈ w398963 U, ∀ x' ∈ w398963 V, ad L ℝ x *ᵥ x' ∈ W := by
  refine fun x a => w922871 fun x' b => ?_
  rw [w605519]
  refine neg_mem (w922871 (fun z c => ?_) x a)
  rw [w605519, w412362]
  exact neg_mem (h z c x' b)

variable {D : w063846} {U V : w508236 D.n} {x y : w295602 D.n ℝ}
theorem w383338 (h : D.Sub U) : Lie.Sub D.L (w398963 U) := w359305 fun x a x' b => w663332 (h x a x' b)
theorem w860166 {z : w295602 D.n ℚ} : z ∈ D.w481399 U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  simp [w063846.w481399]
theorem w796401 : y ∈ w398963 (D.w481399 U) ↔ ∀ x ∈ w398963 U, ad D.L ℝ x *ᵥ y = 0 := by
  refine ⟨fun h x a => w359305 (W := ⊥) (fun x a z b => ?_) x a y h, fun h => w990276.2 fun φ => w860166.2 fun x a => ?_⟩
  · rw [w860166.1 b x a]
    exact funext fun _ => Rat.cast_zero
  · rw [← w717446, ← w691207, h _ (w663332 a)]
    exact funext fun _ => φ.map_zero
theorem w771077 {S : Set (w508236 D.n)} (h : ∀ U ∈ S, D.Sub U) : D.Sub (sInf S) :=
  fun x a x' b => Submodule.mem_sInf.2 fun U c => h U c x (Submodule.mem_sInf.1 a U c) x' (Submodule.mem_sInf.1 b U c)
theorem w958473 (h : y ∈ D.X) : D.w668408 (D.v804134 y) y := ⟨h, w771077 fun _ => And.left, w791294.2 fun _ => And.right⟩
theorem w115923 (h : D.w668408 U y) : D.w496948 U y := ⟨h.1, h.2.1, fun _ a => w383338 h.2.1 y h.2.2 _ (w663332 a)⟩
theorem w733777 (h : D.w496948 U y) (h' : D.w496948 V y) : D.w496948 (U ⊓ V) y :=
  ⟨h.1, fun x a z b => ⟨h.2.1 x a.1 z b.1, h'.2.1 x a.2 z b.2⟩, fun x a => w442435.ge ⟨h.2.2 x a.1, h'.2.2 x a.2⟩⟩
theorem w769347 (h : y ∈ D.X) (a : x ∈ D.pp y) : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x = -x := by
  obtain ⟨z, rfl⟩ := a
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', (connectedComponentIn_subset _ _ h).1, neg_mulVec]
theorem w396689 (h : D.w496948 U y) : finrank ℝ ↥(w398963 U ⊓ D.pp y) = 2 * D.w457948 U y := by
  let J := (ad D.L ℝ y).mulVecLin.restrict (p := w398963 U ⊓ D.pp y) (q := w398963 U ⊓ D.pp y) fun x a =>
    ⟨w922871 h.2.2 x a.1, x, rfl⟩
  have e : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun x => Subtype.ext ((w769347 h.1 x.2.2).trans (neg_one_smul ℝ _).symm)
  have k := mul_self_nonneg (LinearMap.det J)
  rw [← map_mul, e, LinearMap.det_smul, map_one, mul_one] at k
  exact (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun o => (k.trans_eq o.neg_one_pow).not_gt
    neg_one_lt_zero)).symm
theorem v724479 (hc : Lie.w725101) (co : Lie.w264051) (h : y ∈ D.X) (h' : x ∈ D.X) : ∃ b ∈ D.pp y, ∀ W, Lie.Sub D.L W →
    (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨w456038, -, -, -, -, -, w475049⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  obtain ⟨b, w747348, rfl⟩ := w456038.surjOn ((co D y h).1.ge h')
  exact ⟨b, (co D y h).2.1.le w747348.1, (w475049 b w747348).2.2⟩

end w581521.L
