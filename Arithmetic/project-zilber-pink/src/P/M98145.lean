import Mathlib
import P.M54188

set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : ℕ} (L : w148367 n)

theorem w248140 (x : Fin n → ℂ) (a b : Fin n) : ad L ℂ x a b = ∑ i, x i * (L.c i a b : ℂ) := by
  simp [ad, Matrix.sum_apply]

theorem w616802 (x y : Fin n → ℂ) : ad L ℂ (x + y) = ad L ℂ x + ad L ℂ y := by
  ext a b
  simp only [w248140, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem w292722 (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  ext a b
  simp only [w248140, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem w754606 (x y : Fin n → ℂ) (a : Fin n) :
    (ad L ℂ x *ᵥ y) a = ∑ i, ∑ b, x i * y b * (L.c i a b : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, w248140, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem w570258 (x y : Fin n → ℂ) : ad L ℂ x *ᵥ y = -(ad L ℂ y *ᵥ x) := by
  funext a
  rw [Pi.neg_apply, w754606, w754606]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [L.alt b i a]
  push_cast
  ring

theorem w878700 (x y : Fin n → ℂ) :
    ad L ℂ (ad L ℂ x *ᵥ y) = ad L ℂ x * ad L ℂ y - ad L ℂ y * ad L ℂ x := by
  set C : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => (L.c i).map (Int.cast : ℤ → ℂ) with hC
  have w943495 : ∀ z : Fin n → ℂ, ad L ℂ z = ∑ i, z i • C i := fun z => rfl
  have w617427 : ∀ i j, C i * C j - C j * C i = ∑ k, (L.c i k j : ℂ) • C k := by
    intro i j
    ext a b
    have := congrFun (congrFun (L.jac i j) a) b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    simp only [C, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply]
    exact_mod_cast this
  have e1 : ad L ℂ (ad L ℂ x *ᵥ y) = ∑ i, ∑ j, (x i * y j) • (C i * C j - C j * C i) := by
    rw [w943495 (ad L ℂ x *ᵥ y)]
    simp only [w754606, w617427, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 : ad L ℂ x * ad L ℂ y = ∑ i, ∑ j, (x i * y j) • (C i * C j) := by
    rw [w943495 x, w943495 y, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have w694113 : ad L ℂ y * ad L ℂ x = ∑ i, ∑ j, (x i * y j) • (C j * C i) := by
    rw [w943495 x, w943495 y, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (y _)]
  rw [e1, e2, w694113, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub]

theorem w730500 (s x y : Fin n → ℂ) :
    ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = ad L ℂ (ad L ℂ s *ᵥ x) *ᵥ y + ad L ℂ x *ᵥ (ad L ℂ s *ᵥ y) := by
  rw [w878700, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

def w556480 (x : Fin n → ℂ) : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' (ad L ℂ x)

theorem w240942 (x v : Fin n → ℂ) : w556480 L x v = ad L ℂ x *ᵥ v := Matrix.toLinAlgEquiv'_apply _ _

theorem w459541 (x v : Fin n → ℂ) : ⁅w556480 L x, v⁆ = ad L ℂ x *ᵥ v := w240942 L x v

theorem w843291 (x y : Fin n → ℂ) : ⁅w556480 L x, w556480 L y⁆ = w556480 L (ad L ℂ x *ᵥ y) := by
  rw [Ring.lie_def, w556480, w556480, w556480, w878700, map_sub, map_mul, map_mul]

theorem w957635 (c : ℂ) (x : Fin n → ℂ) : w556480 L (c • x) = c • w556480 L x := by
  rw [w556480, w556480, w292722, map_smul]

end

theorem w797246 {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (w573381 : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (w527667 : ⁅h, v⁆ = (μ : ℂ) • v) :
    ⁅f, v⁆ ≠ 0 := by
  intro H
  have P : t.symm.HasPrimitiveVectorWith v (-(μ : ℂ)) := ⟨w573381, by rw [neg_lie, w527667, neg_smul], H⟩
  obtain ⟨k, hk⟩ := P.exists_nat
  have h1 : ((k + μ : ℕ) : ℂ) = 0 := by push_cast; linear_combination -hk
  have h2 : k + μ = 0 := by exact_mod_cast h1
  omega

theorem w895528 {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (w573381 : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (w527667 : ⁅h, v⁆ = (μ : ℂ) • v)
    (w217862 : ∀ r : ℕ, ((LieModule.toEnd ℂ G M f) ^ r) (((LieModule.toEnd ℂ G M e) ^ r) v) ∈ ℂ ∙ v) :
    ⁅e, ⁅f, v⁆⁆ ≠ 0 := by
  set E := LieModule.toEnd ℂ G M e with hE
  set F := LieModule.toEnd ℂ G M f with hF
  have hw : ∀ k : ℕ, ⁅h, (E ^ k) v⁆ = ((μ : ℂ) + 2 * k) • (E ^ k) v := t.lie_h_pow_toEnd_e w527667
  have hz : ∃ k, (E ^ k) v = 0 := by
    by_contra! contra
    let w625832 (k : ℕ) : ℂ := (μ : ℂ) + 2 * (k : ℂ)
    have h_inj : Function.Injective w625832 := fun a b hab => by
      simpa [w625832, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : Set.range w625832) :
        (LieModule.toEnd ℂ G M h).HasEigenvector ν ((E ^ ν.property.choose) v) := by
      set k := ν.property.choose
      refine ⟨?_, contra k⟩
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, ← ν.property.choose_spec]
      exact hw k
    have _i := ((LieModule.toEnd ℂ G M h).eigenvectors_linearIndependent (Set.range w625832) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨r, w079730, w078392⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (E ^ k) v = 0) (by simpa using w573381) hz
  have hex : ⁅e, (E ^ r) v⁆ = 0 := by
    rw [← LieModule.toEnd_apply_apply ℂ, ← hE, ← Module.End.mul_apply, ← pow_succ']
    exact w078392
  have P : t.HasPrimitiveVectorWith ((E ^ r) v) ((μ : ℂ) + 2 * r) := ⟨w079730, hw r, hex⟩
  obtain ⟨N, hN⟩ := P.exists_nat
  have w271105 : μ + 2 * r = N := by exact_mod_cast hN
  have hfr : (F ^ r) ((E ^ r) v) ≠ 0 := P.pow_toEnd_f_ne_zero_of_eq_nat hN (by omega)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (w217862 r)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hfr hc.symm
  have key := P.lie_e_pow_succ_toEnd_f r
  have hFs : (F ^ (r + 1)) ((E ^ r) v) = c • ⁅f, v⁆ := by
    rw [pow_succ', Module.End.mul_apply, ← hc, map_smul, hF, LieModule.toEnd_apply_apply]
  rw [hFs, lie_smul, ← hc, smul_smul] at key
  intro H
  rw [H, smul_zero] at key
  have hk : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) * c ≠ 0 := by
    have : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) = (((r + 1) * (μ + r) : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hc0
  exact hk (smul_eq_zero.mp key.symm |>.resolve_right w573381)

section
variable {n : ℕ} {L : w148367 n} {T : Submodule ℂ (w295602 n ℂ)} (R : w608183.w288919 L T)

theorem w602854 (i : Fin R.m) : ad L ℂ (R.z i) *ᵥ R.z (R.w571971 i) ∈ T := (R.co i).1
theorem w188263 (i j : Fin R.m) : R.α j (ad L ℂ (R.z i) *ᵥ R.z (R.w571971 i)) = (R.A i j : ℂ) := ((R.co i).2.2 j).1
theorem w526188 (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1
theorem w027231 (i : Fin R.m) : ∀ s ∈ T, ad L ℂ s *ᵥ R.z i = R.α i s • R.z i := fun s hs => ((R.w648953 s hs).2 i).1
theorem w711666 (i : Fin R.m) : ∀ s ∈ T, R.α (R.w571971 i) s = - R.α i s := fun s hs => ((R.w648953 s hs).2 i).2
theorem w251349 (i : Fin R.m) : R.w571971 (R.w571971 i) = i :=
  R.inj _ _ fun s hs => by rw [w711666 R _ s hs, w711666 R _ s hs, neg_neg]

theorem w314472 (l : w295602 n ℂ → ℂ) (y : w295602 n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = l s • y)
    (s₀ : w295602 n ℂ) (hs₀ : s₀ ∈ T) (hl : l s₀ ≠ 0) (hy0 : y ≠ 0) :
    ∃ k, (∀ s ∈ T, R.α k s = l s) ∧ y ∈ Submodule.span ℂ {R.z k} := by
  classical
  obtain ⟨ht, hπ⟩ := R.dec y
  choose c hc using fun i => Submodule.mem_span_singleton.mp (hπ i)
  set t := y - ∑ i, R.π i *ᵥ y with w709570
  have w754174 : y = t + ∑ i, c i • R.z i := by simp only [hc, w709570, sub_add_cancel]
  have w452183 : ∀ b i, R.π b *ᵥ R.z i = if i = b then R.z b else 0 := by
    intro b i
    split_ifs with h
    · subst h; exact (R.w314679 i).2.1
    · exact (R.w314679 i).2.2.1 b (Ne.symm h)
  have w085116 : ∀ b (t' : w295602 n ℂ) (d : Fin R.m → ℂ), t' ∈ T →
      R.π b *ᵥ (t' + ∑ i, d i • R.z i) = d b • R.z b := by
    intro b t' d ht'
    rw [Matrix.mulVec_add, (R.w314679 b).2.2.2 t' ht', zero_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, w452183, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have w695543 : ∀ s ∈ T, ad L ℂ s *ᵥ y = ∑ i, (c i * R.α i s) • R.z i := by
    intro s hs
    rw [w754174, Matrix.mulVec_add, (R.w648953 s hs).1 t ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, w027231 R i s hs, smul_smul]
  have hcb : ∀ b, c b ≠ 0 → ∀ s ∈ T, R.α b s = l s := by
    intro b hb s hs
    have h1 : R.π b *ᵥ (ad L ℂ s *ᵥ y) = R.π b *ᵥ (l s • y) := by rw [hy s hs]
    rw [w695543 s hs, ← zero_add (∑ i, (c i * R.α i s) • R.z i), w085116 b 0 _ T.zero_mem, w754174,
      Matrix.mulVec_smul, w085116 b t c ht, smul_smul] at h1
    have h2 : (c b * R.α b s - l s * c b) • R.z b = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have : c b * (R.α b s - l s) = 0 := by linear_combination h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    · exact absurd h3 (R.w314679 b).1
  have w846707 : t = 0 := by
    have h1 := hy s₀ hs₀
    rw [w695543 s₀ hs₀] at h1
    have h2 : ∑ i, (c i * R.α i s₀) • R.z i = l s₀ • ∑ i, c i • R.z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      by_cases hi : c i = 0
      · simp [hi]
      · rw [hcb i hi s₀ hs₀, mul_comm]
    have h4 : l s₀ • y = l s₀ • t + l s₀ • ∑ i, c i • R.z i := by rw [← smul_add, ← w754174]
    rw [h2, h4] at h1
    have h3 : l s₀ • t = 0 := add_eq_right.mp h1.symm
    exact (smul_eq_zero.mp h3).resolve_left hl
  have hy' : y = ∑ i, c i • R.z i := by rw [w754174, w846707, zero_add]
  have hex : ∃ k, c k ≠ 0 := by
    by_contra! h0
    exact hy0 (by rw [hy']; simp [h0])
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hcb k hk, ?_⟩
  have : y = c k • R.z k := by
    rw [hy', Finset.sum_eq_single k]
    · intro b _ w051119
      by_cases hb : c b = 0
      · simp [hb]
      · exact absurd (R.inj b k fun s hs => by rw [hcb b hb s hs, hcb k hk s hs]) w051119
    · simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem w731546 (i : Fin R.m) (y : w295602 n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = R.α i s • y) :
    y ∈ Submodule.span ℂ {R.z i} := by
  by_cases hy0 : y = 0
  · rw [hy0]; exact Submodule.zero_mem _
  have hl : R.α i (ad L ℂ (R.z i) *ᵥ R.z (R.w571971 i)) ≠ 0 := by
    rw [w188263, w526188]; norm_num
  obtain ⟨k, hk, hyk⟩ := w314472 R (R.α i) y hy _ (w602854 R i) hl hy0
  rwa [R.inj k i hk] at hyk

theorem w297235 (x y : w295602 n ℂ) (a b : w295602 n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = a s • x)
    (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = b s • y) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = (a s + b s) • (ad L ℂ x *ᵥ y) := by
  intro s hs
  rw [w730500, hx s hs, hy s hs, w292722, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

end

section
variable {n : ℕ} (L : w148367 n)

def w801323 (x y : w295602 n ℂ) : ℂ := Matrix.trace (ad L ℂ x * ad L ℂ y)

theorem w840265 (x y w : w295602 n ℂ) : w801323 L (ad L ℂ x *ᵥ y) w = w801323 L x (ad L ℂ y *ᵥ w) := by
  unfold w801323
  rw [w878700, w878700, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have : Matrix.trace (ad L ℂ y * ad L ℂ x * ad L ℂ w) = Matrix.trace (ad L ℂ x * (ad L ℂ w * ad L ℂ y)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this, Matrix.mul_assoc]

theorem w873970 (x y : w295602 n ℂ) : w801323 L x y = w801323 L y x := Matrix.trace_mul_comm _ _

theorem w697228 (x y : w295602 n ℂ) (c : ℂ) : w801323 L x (c • y) = c * w801323 L x y := by
  unfold w801323
  rw [w292722, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end

section
variable {n : ℕ} {L : w148367 n} {T : Submodule ℂ (w295602 n ℂ)} (R : w608183.w288919 L T)

theorem w333579 (j : Fin R.m) (s : w295602 n ℂ) (hs : s ∈ T) :
    w801323 L (ad L ℂ (R.z j) *ᵥ R.z (R.w571971 j)) s = R.α j s * w801323 L (R.z j) (R.z (R.w571971 j)) := by
  rw [w840265, w570258 L (R.z (R.w571971 j)) s, w027231 R _ s hs, w711666 R j s hs, neg_smul, neg_neg,
    w697228]

theorem w960978 (j : Fin R.m) :
    w801323 L (ad L ℂ (R.z j) *ᵥ R.z (R.w571971 j)) (ad L ℂ (R.z j) *ᵥ R.z (R.w571971 j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
  set h := ad L ℂ (R.z j) *ᵥ R.z (R.w571971 j) with hh
  have hT : h ∈ T := w602854 R j
  have w477261 : ∀ a (w : w295602 n ℂ), w ∈ Submodule.span ℂ {R.z a} → ad L ℂ h *ᵥ w = (R.A j a : ℂ) • w := by
    intro a w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Matrix.mulVec_smul, w027231 R a h hT, hh, w188263, smul_comm]
  have hH : ∀ y, ad L ℂ h *ᵥ y = ∑ a, (R.A j a : ℂ) • (R.π a *ᵥ y) := by
    intro y
    obtain ⟨ht, hπ⟩ := R.dec y
    have e : y = (y - ∑ a, R.π a *ᵥ y) + ∑ a, R.π a *ᵥ y := (sub_add_cancel _ _).symm
    conv_lhs => rw [e]
    rw [Matrix.mulVec_add, (R.w648953 h hT).1 _ ht, zero_add, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => w477261 a _ (hπ a)
  have w803135 : ad L ℂ h * ad L ℂ h = ∑ a, ((R.A j a : ℂ)) ^ 2 • R.π a := by
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec, hH y, Matrix.mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, w477261 a _ ((R.dec y).2 a), smul_smul, Matrix.smul_mulVec, sq]
  have w592256 : ∀ a, Matrix.trace (R.π a) = 1 := by
    intro a
    have hP : LinearMap.IsProj (Submodule.span ℂ {R.z a}) (Matrix.toLin' (R.π a)) :=
      ⟨fun y => by rw [Matrix.toLin'_apply]; exact (R.dec y).2 a, fun w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [Matrix.toLin'_apply, Matrix.mulVec_smul, (R.w314679 a).2.1]⟩
    have := hP.trace
    rw [finrank_span_singleton (R.w314679 a).1, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
    exact_mod_cast this
  unfold w801323
  rw [w803135, Matrix.trace_sum]
  simp only [Matrix.trace_smul, w592256, smul_eq_mul, mul_one]

theorem w229652 (j : Fin R.m) : 0 < ∑ a, (R.A j a) ^ 2 := by
  have h1 : (R.A j j) ^ 2 ≤ ∑ a, (R.A j a) ^ 2 :=
    Finset.single_le_sum (f := fun a => (R.A j a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ j)
  rw [w526188] at h1
  linarith

theorem w028261 (i j : Fin R.m) : R.A j i * ∑ a, (R.A i a) ^ 2 = R.A i j * ∑ a, (R.A j a) ^ 2 := by
  have w109547 : 2 * w801323 L (R.z i) (R.z (R.w571971 i)) = ∑ a, ((R.A i a : ℂ)) ^ 2 := by
    rw [← w960978 R i, w333579 R i _ (w602854 R i), w188263, w526188]; push_cast; ring
  have w210497 : 2 * w801323 L (R.z j) (R.z (R.w571971 j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
    rw [← w960978 R j, w333579 R j _ (w602854 R j), w188263, w526188]; push_cast; ring
  have w456038 := w333579 R i _ (w602854 R j)
  have w475049 := w333579 R j _ (w602854 R i)
  rw [w188263] at w456038 w475049
  have w076561 := w873970 L (ad L ℂ (R.z i) *ᵥ R.z (R.w571971 i)) (ad L ℂ (R.z j) *ᵥ R.z (R.w571971 j))
  rw [w456038, w475049] at w076561
  have : ((R.A j i * ∑ a, (R.A i a) ^ 2 : ℤ) : ℂ) = ((R.A i j * ∑ a, (R.A j a) ^ 2 : ℤ) : ℂ) := by
    push_cast
    rw [← w109547, ← w210497]
    linear_combination 2 * w076561
  exact_mod_cast this

theorem w759491 (i j : Fin R.m) (h : 0 < R.A i j) : 0 < R.A j i := by
  have e := w028261 R i j
  have s1 := w229652 R i
  have s2 := w229652 R j
  by_contra hc
  push Not at hc
  nlinarith

theorem w822400 (x v : w295602 n ℂ) (a b : w295602 n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = b s • x)
    (w573381 : ∀ s ∈ T, ad L ℂ s *ᵥ v = a s • v) (k : ℕ) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (w556480 L x)) ^ k) v)
      = (a s + k * b s) • (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (w556480 L x)) ^ k) v) := by
  induction k with
  | zero => intro s hs; simpa using w573381 s hs
  | succ k ih =>
    intro s hs
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply, w459541,
      w297235 x _ b (fun s => a s + k * b s) hx ih s hs]
    congr 1
    push_cast
    ring

end

section
variable {n : ℕ} {L : w148367 n} {T : Submodule ℂ (w295602 n ℂ)} (R : w608183.w288919 L T)

theorem w806170 (j : Fin R.m) :
    IsSl2Triple (w556480 L (ad L ℂ (R.z j) *ᵥ R.z (R.w571971 j))) (w556480 L (R.z j)) (w556480 L (R.z (R.w571971 j))) where
  h_ne_zero := by
    intro h0
    have := congrArg (fun φ : Module.End ℂ (Fin n → ℂ) => φ (R.z j)) h0
    simp only [w240942, LinearMap.zero_apply] at this
    rw [w027231 R j _ (w602854 R j), w188263, w526188] at this
    exact (R.w314679 j).1 ((smul_eq_zero.mp this).resolve_left (by norm_num))
  lie_e_f := w843291 L _ _
  lie_h_e_nsmul := by
    rw [w843291, w027231 R j _ (w602854 R j), w188263, w526188, w957635]
    push_cast
    rw [two_smul ℂ, two_nsmul]
  lie_h_f_nsmul := by
    rw [w843291, w027231 R (R.w571971 j) _ (w602854 R j), w711666 R j _ (w602854 R j), w188263, w526188, w957635]
    push_cast
    rw [neg_smul, two_smul ℂ, two_nsmul]

theorem w220022 (V : Submodule ℂ (w295602 n ℂ)) (hV : Lie.Sub L V) (i j : Fin R.m) (hij : i ≠ j)
    (hA : 0 < R.A j i) :
    ∃ k, (∀ s ∈ T, R.α k s = R.α i s - R.α j s) ∧ (R.z k ∈ V → R.z j ∈ V → R.z i ∈ V) := by
  have t := w806170 R j
  set μ := (R.A j i).toNat with hμ
  have w104093 : ((μ : ℂ)) = (R.A j i : ℂ) := by
    rw [hμ]; exact_mod_cast Int.toNat_of_nonneg hA.le
  have hμ0 : 0 < μ := by omega
  have w961853 : R.z i ≠ 0 := (R.w314679 i).1
  have w527667 : ⁅w556480 L (ad L ℂ (R.z j) *ᵥ R.z (R.w571971 j)), R.z i⁆ = (μ : ℂ) • R.z i := by
    rw [w459541, w027231 R i _ (w602854 R j), w188263, w104093]
  have hf := w797246 t w961853 μ hμ0 w527667
  rw [w459541] at hf
  have hwz : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z (R.w571971 j)) *ᵥ R.z i) =
      (R.α i s - R.α j s) • (ad L ℂ (R.z (R.w571971 j)) *ᵥ R.z i) := by
    intro s hs
    rw [w297235 (R.z (R.w571971 j)) (R.z i) (R.α (R.w571971 j)) (R.α i) (w027231 R _) (w027231 R _) s hs,
      w711666 R j s hs]
    congr 1
    ring
  have hs₀ : ∃ s ∈ T, R.α i s - R.α j s ≠ 0 := by
    by_contra! hc
    exact hij (R.inj i j fun s hs => sub_eq_zero.mp (hc s hs))
  obtain ⟨s₀, w150168, hs₀⟩ := hs₀
  obtain ⟨k, hk, hwk⟩ := w314472 R (fun s => R.α i s - R.α j s) _ hwz s₀ w150168 hs₀ hf
  refine ⟨k, hk, fun w431140 w772488 => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwk
  have w217862 : ∀ r : ℕ, ((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (w556480 L (R.z (R.w571971 j)))) ^ r)
      (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (w556480 L (R.z j))) ^ r) (R.z i)) ∈
        ℂ ∙ R.z i := by
    intro r
    apply w731546 R i
    intro s hs
    have h1 := w822400 (T := T) (R.z j) (R.z i) (R.α i) (R.α j) (w027231 R j) (w027231 R i) r
    have h2 := w822400 (T := T) (R.z (R.w571971 j)) _ (fun s => R.α i s + r * R.α j s) (R.α (R.w571971 j))
      (w027231 R _) h1 r s hs
    rw [h2, w711666 R j s hs]
    congr 1
    ring
  have hef := w895528 t w961853 μ hμ0 w527667 w217862
  rw [w459541, w459541] at hef
  have hu : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.w571971 j)) *ᵥ R.z i)) =
      R.α i s • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.w571971 j)) *ᵥ R.z i)) := by
    intro s hs
    rw [w297235 (R.z j) _ (R.α j) (fun s => R.α i s - R.α j s) (w027231 R j) hwz s hs]
    congr 1
    ring
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (w731546 R i _ hu)
  have w579870 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact hef hd.symm
  have huV : ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.w571971 j)) *ᵥ R.z i) ∈ V := by
    rw [← hc, Matrix.mulVec_smul]
    exact V.smul_mem c (hV _ w772488 _ w431140)
  have e : R.z i = d⁻¹ • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.w571971 j)) *ᵥ R.z i)) := by
    rw [← hd, smul_smul, inv_mul_cancel₀ w579870, one_smul]
  rw [e]
  exact V.smul_mem _ huV

end

theorem w956235 : ∀ n (L : w148367 n) T (R : w608183.w288919 L T) (V : Submodule ℂ (w295602 n ℂ)), (w715738 L).Nonempty →
    Lie.Sub L V → (∀ j, R.z j ∈ V → R.z (R.w571971 j) ∈ V) → ∀ i,
      (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V := by
  intro n L T R V _ hV hng i hi
  classical
  have w643168 : ∀ l j, R.A l (R.w571971 j) = - R.A l j := fun l j => by
    have := w711666 R j _ (w602854 R l)
    rw [w188263, w188263] at this
    exact_mod_cast this
  have key : ∀ N : ℕ, ∀ i (c : Fin R.m → ℤ), (∀ j, c j ≠ 0 → R.z j ∈ V) → (∑ j, (c j).natAbs) ≤ N →
      (fun k => R.A k i) = ∑ j, c j • (fun k => R.A k j) → R.z i ∈ V := by
    intro N
    induction N with
    | zero =>
      intro i c hc hN hu
      have h0 : ∀ j, c j = 0 := fun j => by
        have := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hN) j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp this
      have := congrFun hu i
      simp [h0, w526188] at this
    | succ N ih =>
      intro i c hc hN hu
      by_contra hzi
      have h2 : ∑ j, c j * R.A i j = 2 := by
        have := congrFun hu i
        rw [Finset.sum_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, w526188] at this
        exact this.symm
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ))
        (g := fun j => c j * R.A i j) (by simp [h2])
      have hcj : c j ≠ 0 := by
        rintro h
        simp [h] at hj
      have w772488 := hc j hcj
      have gen : ∀ (j' : Fin R.m) (ε : ℤ), R.z j' ∈ V → 0 < R.A j' i →
          (fun k => R.A k j') = ε • (fun k => R.A k j) → (ε = 1 ∧ 0 < c j ∨ ε = -1 ∧ c j < 0) → R.z i ∈ V := by
        intro j' ε w461736 hA hu' hε
        have hij : i ≠ j' := fun h => hzi (h ▸ w461736)
        obtain ⟨k, hk, himp⟩ := w220022 R V hV i j' hij hA
        have w483340 : (fun l => R.A l k) = (fun l => R.A l i) - (fun l => R.A l j') := funext fun l => by
          have := hk _ (w602854 R l)
          rw [w188263, w188263, w188263] at this
          simp only [Pi.sub_apply]
          exact_mod_cast this
        set c' : Fin R.m → ℤ := fun l => c l - if l = j then ε else 0 with hc'
        have hsum : ∑ l, c' l • (fun k => R.A k l) = ∑ l, c l • (fun k => R.A k l) - ε • (fun k => R.A k j) := by
          simp only [hc', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        have w786716 : ∀ l, c' l ≠ 0 → R.z l ∈ V := by
          intro l hl
          by_cases hlj : l = j
          · rw [hlj]; exact w772488
          · apply hc l
            simpa [hc', hlj] using hl
        have hlt : ∑ l, (c' l).natAbs < ∑ l, (c l).natAbs := by
          apply Finset.sum_lt_sum
          · intro l _
            by_cases hlj : l = j
            · subst hlj
              rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
              · simp only [hc', ite_true]; exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
              · simp only [hc', ite_true]
                rw [← Int.natAbs_neg, ← Int.natAbs_neg (c l)]
                exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
            · simp [hc', hlj]
          · refine ⟨j, Finset.mem_univ j, ?_⟩
            rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
            · simp only [hc', ite_true]; exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
            · simp only [hc', ite_true]
              rw [← Int.natAbs_neg, ← Int.natAbs_neg (c j)]
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
        have w431140 : R.z k ∈ V := ih k c' w786716 (by omega) (by rw [w483340, hsum, ← hu, hu'])
        exact himp w431140 w461736
      rcases lt_or_gt_of_ne hcj with hneg | hpos
      · have w971361 : R.A i j < 0 := by nlinarith
        have hA' : 0 < R.A i (R.w571971 j) := by rw [w643168]; omega
        refine hzi (gen (R.w571971 j) (-1) (hng j w772488) (w759491 R i _ hA') ?_ (Or.inr ⟨rfl, hneg⟩))
        funext l
        simp [w643168]
      · have w971361 : 0 < R.A i j := by nlinarith
        exact hzi (gen j 1 w772488 (w759491 R i j w971361) (by simp) (Or.inl ⟨rfl, hpos⟩))
  rw [Finsupp.mem_span_image_iff_linearCombination] at hi
  obtain ⟨l, hl, hli⟩ := hi
  refine key _ i (fun j => l j) (fun j hj => ?_) le_rfl ?_
  · have : j ∈ (l.support : Set (Fin R.m)) := Finsupp.mem_support_iff.mpr hj
    exact hl this
  · rw [← hli, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    intro j
    exact zero_smul _ _

theorem w976857 : w214240 := w956235

end w581521.w209888
