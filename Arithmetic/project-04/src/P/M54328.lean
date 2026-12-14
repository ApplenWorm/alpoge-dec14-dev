module
public import P.M30813

@[expose] public section

noncomputable section

namespace w439130.V.w564828.v131027.System
open Module

variable {K ι : Type} [Field K] [Fintype ι]

def w810461 (g : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := ∑ i, g i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

theorem w456106 [DecidableEq ι] (a : ι → K) (c : K) (j k : ι) :
    ∑ i, a i * (Pi.single j 1 - c • Pi.single k 1 : ι → K) i = a j - c * a k := by
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

theorem w769750 [DecidableEq ι] {φ : (ι → K) →ₗ[K] K} (i : ι) (hφ : φ (Pi.single i 1) ≠ 0) :
    finrank K (LinearMap.ker φ) < Fintype.card ι := by
  have h : LinearMap.ker φ ≠ ⊤ := fun h => hφ (LinearMap.mem_ker.1 (by rw [h]; exact Submodule.mem_top))
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt h

def v115335 {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    Submodule K M where
  carrier := {u | u ∈ H ∧ ∀ x ∈ H, B u x = 0}
  add_mem' {u v} hu w573381 := ⟨H.add_mem hu.1 w573381.1, fun x hx => by simp [hu.2 x hx, w573381.2 x hx]⟩
  zero_mem' := ⟨H.zero_mem, fun x _ => by simp⟩
  smul_mem' c u hu := ⟨H.smul_mem c hu.1, fun x hx => by simp [hu.2 x hx]⟩

theorem w301045 {M : Type} [AddCommGroup M] [Module K M] {H : Submodule K M} {B : M →ₗ[K] M →ₗ[K] K} {u : M} :
    u ∈ v115335 H B ↔ u ∈ H ∧ ∀ x ∈ H, B u x = 0 := Iff.rfl

theorem w094390 {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    v115335 H B ≤ H := fun _ hu => hu.1

theorem w386056 {M κ : Type} [AddCommGroup M] [Module K M] {P : Submodule K M} (b : Basis κ K P) :
    Submodule.span K (Set.range fun a => (b a : M)) = P := by
  rw [show (fun a => (b a : M)) = P.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

variable [CharZero K]

theorem w774600 (f g : K) (v h : Derivation ℚ K K) :
    g * (⁅v, h⁆ f / f) = v (g * (h f / f)) - h (g * (v f / f)) + (h g * (v f / f) - v g * (h f / f)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp only [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring

theorem w050061 (f g : ι → K) (v h : Derivation ℚ K K) :
    w563317 f g ⁅v, h⁆ = v (w563317 f g h) - h (w563317 f g v) + w893584 f g v h := by
  simp only [w563317, w893584]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => w774600 (f i) (g i) v h

def w848794 (f : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (f i) / f i
  map_add' v w := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]

def v905534 (g : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (g i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

def w037375 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K := w810461 g ∘ₗ w848794 f

theorem w468828 (f g : ι → K) (v : Derivation ℚ K K) : w037375 f g v = w563317 f g v := rfl

def w170090 (f g : ι → K) : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (w893584 f g)
    (fun v w h => by
      simp only [w893584, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [w893584, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h k => by
      simp only [w893584, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [w893584, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem w228931 (f g : ι → K) (v h : Derivation ℚ K K) :
    w170090 f g v h = w893584 f g v h := rfl

theorem w692015 (f g : ι → K) (v h : Derivation ℚ K K) : w170090 f g h v = -w170090 f g v h := by
  simp only [w228931, w893584, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def w231974 (W : Submodule K (Derivation ℚ K K)) (f g : ι → K) : Submodule K (Derivation ℚ K K) :=
  W ⊓ LinearMap.ker (w037375 f g)

section Kernel

variable {W : Submodule K (Derivation ℚ K K)} {f g : ι → K}

theorem w984695 {x : Derivation ℚ K K} : x ∈ w231974 W f g ↔ x ∈ W ∧ w563317 f g x = 0 := by
  simp [w231974, Submodule.mem_inf, LinearMap.mem_ker, w468828]

theorem w970454 (bracket : w476389) {x y : Derivation ℚ K K} (hx : x ∈ w231974 W f g)
    (hy : y ∈ w231974 W f g) : w563317 f g ⁅x, y⁆ = w170090 f g x y :=
  bracket K ι f g x y (w984695.1 hx).2 (w984695.1 hy).2

theorem w959676 (bracket : w476389) (hW : v116952 W) {x y : Derivation ℚ K K}
    (hx : x ∈ w231974 W f g) (hy : y ∈ w231974 W f g) (hxy : w170090 f g x y = 0) :
    ⁅x, y⁆ ∈ w231974 W f g :=
  w984695.2 ⟨hW x (w984695.1 hx).1 y (w984695.1 hy).1,
    by rw [w970454 bracket hx hy, hxy]⟩

theorem w975122 (bracket : w476389) (hW : v116952 W) :
    v116952 (v115335 (w231974 W f g) (w170090 f g)) := by
  intro u hu x hx
  rw [w301045] at hu hx ⊢
  have w960908 := w959676 bracket hW hu.1 hx.1 (hu.2 x hx.1)
  refine ⟨w960908, fun y hy => ?_⟩
  have hxy := w959676 bracket hW hx.1 hy (hx.2 y hy)
  have huy := w959676 bracket hW hu.1 hy (hu.2 y hy)
  rw [← w970454 bracket w960908 hy, lie_lie, ← w468828, map_sub, w468828,
    w468828, w970454 bracket hu.1 hxy, w970454 bracket hx.1 huy, hu.2 _ hxy,
    hx.2 _ huy, sub_zero]

theorem w440226 {i₀ : ι} (hi₀ : g i₀ = 1)
    (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) {u : Derivation ℚ K K}
    (hu : u ∈ v115335 (w231974 W f g) (w170090 f g)) (hdu : ∀ i, u (f i) / f i = 0) (j : ι) :
    u (g j) = 0 := by
  classical
  obtain ⟨v, w002246, w573381⟩ := hsurj (Pi.single j 1 - g j • Pi.single i₀ 1)
  have w013285 : v ∈ w231974 W f g := w984695.2 ⟨w002246, by
    simp only [w563317, w573381, w456106, hi₀, mul_one, sub_self]⟩
  have h := (w301045.1 hu).2 v w013285
  rw [w228931, w893584] at h
  simp only [hdu, w573381, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero, w456106, hi₀,
    Derivation.map_one_eq_zero, sub_zero] at h
  exact h

theorem w744044 {i₀ : ι} (hi₀ : g i₀ = 1) (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) :
    FiniteDimensional K (v115335 (w231974 W f g) (w170090 f g)) ∧
      finrank K (v115335 (w231974 W f g) (w170090 f g)) < Fintype.card ι := by
  classical
  let R := v115335 (w231974 W f g) (w170090 f g)
  let S := LinearMap.ker (w810461 g)
  let φ : R →ₗ[K] S := LinearMap.codRestrict S (w848794 f ∘ₗ R.subtype) fun x =>
    LinearMap.mem_ker.2 (w984695.1 (w301045.1 x.2).1).2
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : w848794 f x = 0 := by simpa [φ] using congrArg (fun p : S => (p : ι → K)) hx
    exact Subtype.ext (hinj x (w984695.1 (w301045.1 x.2).1).1 fun i =>
      ⟨congrFun h1 i, w440226 hi₀ hsurj x.2 (fun k => congrFun h1 k) i⟩)
  have := FiniteDimensional.of_injective φ hφ
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hφ).trans_lt
    (w769750 i₀ (by simp [w810461, Pi.single_apply, hi₀]))⟩

theorem w019805 {i₀ : ι} (hi₀ : g i₀ = 1)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) {P : Submodule K (Derivation ℚ K K)}
    (hP : P ≤ w231974 W f g) : FiniteDimensional K P ∧ finrank K P + 2 ≤ 2 * Fintype.card ι := by
  classical
  let S := LinearMap.ker (w810461 g)
  let T := LinearMap.ker (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)
  let φ : P →ₗ[K] S × T :=
    (LinearMap.codRestrict S (w848794 f ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (w984695.1 (hP x.2)).2).prod
    (LinearMap.codRestrict T (v905534 g ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (by simp [v905534, hi₀]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : w848794 f x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.1 : ι → K)) hx
    have h2 : v905534 g x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.2 : ι → K)) hx
    exact Subtype.ext (hinj x (w984695.1 (hP x.2)).1 fun i => ⟨congrFun h1 i, congrFun h2 i⟩)
  have := FiniteDimensional.of_injective φ hφ
  refine ⟨inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_prod] at h
  have hS : finrank K S < Fintype.card ι := w769750 (φ := w810461 g) i₀ (by simp [w810461, Pi.single_apply, hi₀])
  have hT : finrank K T < Fintype.card ι := w769750 (φ := (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)) i₀ (by simp)
  omega

theorem v121621 (bracket : w476389) {C : Submodule K (Derivation ℚ K K)} (hC : C ≤ w231974 W f g)
    (hdisj : Disjoint (v115335 (w231974 W f g) (w170090 f g)) C)
    (hsup : w231974 W f g ≤ v115335 (w231974 W f g) (w170090 f g) ⊔ C) {c : ℕ}
    {h : Fin c → Derivation ℚ K K} (hh : LinearIndependent K h) (w477261 : Submodule.span K (Set.range h) = C) :
    (Matrix.of fun a a' => w563317 f g ⁅h a, h a'⁆).det ≠ 0 := by
  have hmem : ∀ a, h a ∈ C := fun a => w477261 ▸ Submodule.subset_span (Set.mem_range_self a)
  intro w557112
  obtain ⟨z, hz, w926280⟩ := Matrix.exists_vecMul_eq_zero_iff.2 w557112
  have hxC : ∑ a, z a • h a ∈ C := C.sum_mem fun a _ => C.smul_mem _ (hmem a)
  have hxh : ∀ a', w170090 f g (∑ a, z a • h a) (h a') = 0 := by
    intro a'
    have hcol : ∑ a, z a * w563317 f g ⁅h a, h a'⁆ = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun w926280 a'
    calc w170090 f g (∑ a, z a • h a) (h a') = ∑ a, z a * w170090 f g (h a) (h a') := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ a, z a * w563317 f g ⁅h a, h a'⁆ := Finset.sum_congr rfl fun a _ => by
          rw [w970454 bracket (hC (hmem a)) (hC (hmem a'))]
      _ = 0 := hcol
  have w635042 : C ≤ LinearMap.ker (w170090 f g (∑ a, z a • h a)) :=
    w477261 ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hxh)
  have hxR : ∑ a, z a • h a ∈ v115335 (w231974 W f g) (w170090 f g) := by
    refine w301045.2 ⟨hC hxC, fun y hy => ?_⟩
    obtain ⟨r, hr, y', hy', rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    rw [map_add, w692015 f g r, (w301045.1 hr).2 _ (hC hxC), neg_zero, zero_add]
    exact LinearMap.mem_ker.1 (w635042 hy')
  exact hz (funext (Fintype.linearIndependent_iff.1 hh z (Submodule.disjoint_def.1 hdisj _ hxR hxC)))

end Kernel

end w439130.V.w564828.v131027.System

namespace w439130.V.w564828.v131027
open Module w439130.V.w564828.v131027.System

theorem w251063 : w476389 := by
  intro K ι _ _ _ f g v h w573381 hh
  rw [w050061, w573381, hh, map_zero, map_zero, sub_zero, zero_add]

theorem w428734 : w378104 := by
  intro bracket K ι _ _ _ W f g hW ⟨i₀, hi₀⟩ hsurj hinj
  classical
  obtain ⟨w371892, w758475⟩ := w744044 hi₀ hsurj hinj
  set H := w231974 W f g
  set R := v115335 H (w170090 f g)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (R.comap H.subtype)
  set C := q.map H.subtype
  have w618489 : C ≤ H := Submodule.map_subtype_le H q
  have w051453 : R ≤ H := w094390 H _
  have w520568 : H ≤ W := fun x hx => (w984695.1 hx).1
  have hdisj : Disjoint R C := by
    rw [Submodule.disjoint_def]
    rintro _ hxR ⟨y, w415551, rfl⟩
    have : y = 0 := Submodule.disjoint_def.1 hq.disjoint y hxR w415551
    simp [this]
  have hsup : H ≤ R ⊔ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : H) ∈ R.comap H.subtype ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    exact Submodule.mem_sup.2 ⟨a, ha, b, ⟨b, hb, rfl⟩, by rw [← Submodule.coe_add, hab]⟩
  obtain ⟨w867445, w046596⟩ := w019805 hi₀ hinj w618489
  obtain ⟨e, w706962, he⟩ := hsurj (Pi.single i₀ 1)
  have w860269 : w563317 f g e = 1 := by
    simp only [w563317, he]
    simp [Pi.single_apply, hi₀]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [w563317] at w860269
  let w595790 := Module.finBasis K R
  let w932599 := Module.finBasis K C
  let u : Fin (finrank K R) → Derivation ℚ K K := fun a => w595790 a
  let w : Fin (finrank K C) → Derivation ℚ K K := fun a => w932599 a
  have hu : Submodule.span K (Set.range u) = R := w386056 w595790
  have hw : Submodule.span K (Set.range w) = C := w386056 w932599
  have w142592 : ∀ a, u a ∈ R := fun a => (w595790 a).2
  have w402071 : ∀ a, w a ∈ C := fun a => (w932599 a).2
  have w615448 : ∀ x, Sum.elim u w x ∈ H := by
    rintro (a | a)
    exacts [w051453 (w142592 a), w618489 (w402071 a)]
  have w341707 : LinearIndependent K u := w595790.linearIndependent.map' R.subtype R.ker_subtype
  have w241652 : LinearIndependent K w := w932599.linearIndependent.map' C.subtype C.ker_subtype
  have w327877 : Submodule.span K (Set.range (Sum.elim u w)) = R ⊔ C := by
    rw [Set.Sum.elim_range, Submodule.span_union, hu, hw]
  have w984495 : Disjoint (R ⊔ C) (Submodule.span K {e}) := by
    rw [Submodule.disjoint_def]
    intro x hx hxe
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxe
    have h0 := (w984695.1 (sup_le w051453 w618489 hx)).2
    rw [← w468828, map_smul, w468828, w860269, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  refine ⟨finrank K R, finrank K C, Sum.elim (Sum.elim u w) fun _ => e, w758475, w046596, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (w341707.sum_type w241652 (by rw [hu, hw]; exact hdisj)).sum_type (linearIndependent_unique_iff.2 he0) ?_
    rw [w327877, Set.range_const]
    exact w984495
  · rw [Set.Sum.elim_range, Submodule.span_union, w327877, Set.range_const]
    refine le_antisymm (sup_le (sup_le (w051453.trans w520568) (w618489.trans w520568))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 w706962))) fun x hx => ?_
    have hxH : x - w563317 f g x • e ∈ H := w984695.2 ⟨W.sub_mem hx (W.smul_mem _ w706962), by
      rw [← w468828, map_sub, map_smul, w468828, w468828, w860269, smul_eq_mul, mul_one,
        sub_self]⟩
    have hsum := Submodule.add_mem_sup (hsup hxH)
      (Submodule.mem_span_singleton.2 ⟨w563317 f g x, rfl⟩ : w563317 f g x • e ∈ Submodule.span K {e})
    simpa using hsum
  · show v116952 (Submodule.span K (Set.range u))
    rw [hu]
    exact w975122 bracket hW
  · intro x
    exact (w984695.1 (w615448 x)).2
  · show w563317 f g e ≠ 0
    rw [w860269]
    exact one_ne_zero
  · intro a x
    exact (w970454 bracket (w051453 (w142592 a)) (w615448 x)).trans ((w301045.1 (w142592 a)).2 _ (w615448 x))
  · exact v121621 bracket w618489 hdisj hsup w241652 hw

end w439130.V.w564828.v131027
