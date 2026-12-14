import Mathlib
import P.M96860
import P.M46480
import P.M81385
import P.M84557
import P.M20525
import P.M69123

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial

section w329558
variable {n : ℕ}

theorem w035710 {M : w427199 n ℂ} {w : Fin n → ℂ} {μ : ℂ} (h : M *ᵥ w = μ • w) (P : ℂ[X]) :
    aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem w304772 (L : w148367 n) {z u v : Fin n → ℂ} {l m : ℂ} (hu : ad L ℂ z *ᵥ u = l • u)
    (w573381 : ad L ℂ z *ᵥ v = m • v) : ad L ℂ z *ᵥ (ad L ℂ u *ᵥ v) = (l + m) • (ad L ℂ u *ᵥ v) := by
  rw [w581521.L.v511422, hu, w573381, w581521.L.w758509, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

theorem w744856 (σ : ℂ ≃+* ℂ) (M : w427199 n ℚ) (z : Fin n → ℂ) :
    σ ∘ (M.map (algebraMap ℚ ℂ) *ᵥ z) = M.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ z) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem w764456 (M : w427199 n ℚ) {μ : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z) :
    μ ∈ w022064 M := by
  have m0 := minpoly.ne_zero (w516004 M)
  have e1 := w067412 h (minpoly ℚ M)
  rw [← w981291, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  exact mem_rootSet.2 ⟨m0, by by_contra w713276; exact hz ((smul_eq_zero.1 e1.symm).resolve_left w713276)⟩

theorem w788531 (M : w427199 n ℚ) {μ : ℂ} (hμ : μ ∈ w022064 M) : ∃ z : Fin n → ℂ, z ≠ 0 ∧ M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z := by
  have hb' := (mem_rootSet.1 hμ).2
  have hch : eval μ ((M.map (algebraMap ℚ ℂ)).charpoly) = 0 := by
    rw [Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly M
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  refine ⟨v, w961853, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at w573381
  rw [← w573381]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem w222046 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : w427199 n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {μ : ℂ} {z : Fin n → ℂ} (hz : M *ᵥ z = μ • z) :
    ∀ j, B.repr z j ≠ 0 → lam j = μ := by
  have h1 : M *ᵥ z = ∑ k, (B.repr z k * lam k) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hB, smul_smul]
  have h2 : μ • z = ∑ k, (B.repr z k * μ) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  have h3 : ∑ k, (B.repr z k * (lam k - μ)) • B k = 0 := by
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, hz, sub_self]
  intro j hj
  have := Fintype.linearIndependent_iff.1 B.linearIndependent _ h3 j
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hj)

theorem w559996 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : w427199 n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {j : I} (hj : ∀ k, lam k = lam j → k = j) {z : Fin n → ℂ}
    (hz : M *ᵥ z = lam j • z) : z = B.repr z j • B j := by
  have hc := w222046 B hB hz
  conv_lhs => rw [← B.sum_repr z]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    by_cases h : B.repr z k = 0
    · rw [h, zero_smul]
    · exact absurd (hj k (hc k h)) hk
  · simp

theorem w588914 {A : w427199 n ℚ} {P : ℚ[X]} (w190203 : aeval (0 : ℚ) P = 1) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : A.map (algebraMap ℚ R) *ᵥ w = 0) : (aeval A P).map (algebraMap ℚ R) *ᵥ w = w := by
  rw [w981291, w067412 (μ := (0 : R)) (by rw [hw, zero_smul]) P, ← map_zero (algebraMap ℚ R),
    aeval_algebraMap_apply, w190203, map_one, one_smul]

theorem w989156 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M N : w427199 n ℂ}
    (h : ∀ j, M *ᵥ B j = N *ᵥ B j) : M = N :=
  Matrix.toLin'.injective (B.ext fun j => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

end w329558

theorem w327531 : w973852 := by
  classical
  intro D 𝔱 x hmax
  obtain ⟨⟨hx, hsub, hxr⟩, w362383⟩ := hmax
  by_cases hn : D.n = 0
  · haveI : IsEmpty (Fin D.n) := by rw [hn]; exact Fin.isEmpty'
    have w743629 : ∀ (R : Type) (u v : Fin D.n → R), u = v := fun _ u v => funext fun i => isEmptyElim i
    have w942729 : ∀ (R : Type) (u v : w427199 D.n R), u = v := fun _ u v => Matrix.ext fun i => isEmptyElim i
    refine ⟨1, ⟨⟨⟨fun a => w942729 _ _ _, fun y hy => by rwa [w743629 ℝ (_ *ᵥ y) y]⟩, by simp, fun a _ => w743629 _ _ _⟩,
      fun a _ => by rw [w743629 ℚ a 0]; exact 𝔱.zero_mem, ?_, by omega⟩,
      fun δ _ => ⟨0, w942729 _ _ _⟩, ⟨0, w942729 _ _ _⟩⟩
    exact separable_one.of_dvd (minpoly.dvd ℚ _ (w942729 _ _ _))
  have hxp : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hx
  have hab : ∀ t ∈ 𝔱, ∀ u ∈ 𝔱, ad D.L ℚ t *ᵥ u = 0 := fun t ht u hu => (w362383 u).1 hu t ht
  have ty : ∀ t ∈ 𝔱, ad D.L ℝ (w729349 t) *ᵥ x = 0 := fun t u => w581521.L.w922871 (W := ⊥) (fun y v => by
    rw [w581521.L.w412362, hab t u y v]; exact funext fun _ => Rat.cast_zero) x hxr
  have sk := fun t u (z : w295602 D.n ℂ) (l : ℂ) =>
    w581521.LT.w313531 (x := z) (l := l) hxp ((w581521.L.w605519 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← w581521.LT.w962482] at sk
  set H₀ : Submodule ℂ (w295602 D.n ℂ) := Submodule.span ℂ (w581521.LT.w512442 D.n '' (𝔱 : Set (w295602 D.n ℚ))) with w004413
  have hc : ∀ z, z ∈ H₀ ↔ ∀ t ∈ 𝔱, ad D.L ℂ (w581521.LT.w512442 D.n t) *ᵥ z = 0 := fun z =>
    (w581521.L.w395428 (R := ℂ)).trans ⟨fun k t u => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1
      fun φ => congrFun ((w581521.LT.w953561 (L := D.L) t ▸ w581521.L.w881880 φ _ z :).trans ((w362383 _).1 (k φ) t u)) i,
      fun k φ => (w362383 _).2 fun t u => by
        rw [← w581521.L.w881880, ← w581521.LT.w953561, k t u]; exact funext fun _ => φ.map_zero⟩
  have w745081 : ∀ z, z ∈ H₀ → ∀ u ∈ H₀, ad D.L ℂ u *ᵥ z = 0 := by
    intro z hz u hu
    have k := (hc z).1 hz
    rw [w004413] at hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨t, ht, rfl⟩ := hu; exact k t ht
    | zero => rw [w581521.L.w611040, Matrix.zero_mulVec]
    | add u v _ _ hu w573381 => rw [w581521.L.w512220, Matrix.add_mulVec, hu, w573381, add_zero]
    | smul c u _ hu => rw [w581521.L.w758509, Matrix.smul_mulVec, hu, smul_zero]
  have w119787 : ∀ u ∈ H₀, ∀ v ∈ H₀, ad D.L ℂ u *ᵥ v = 0 := fun u hu v w573381 => w745081 v w573381 u hu
  have ha' : ∀ y, (∀ u ∈ H₀, ad D.L ℂ u *ᵥ (ad D.L ℂ u *ᵥ y) = 0) → y ∈ H₀ := fun y k =>
    (hc y).2 fun t u => (sk t u y 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩))
  have hxH : v337716 x ∈ H₀ := (hc _).2 fun t u => by
    rw [w581521.LT.w962482, w581521.L.w108612, ← w581521.L.w801708, ty t u]; exact funext fun _ => Complex.ofReal_zero
  have w866682 : ∀ v : w295602 D.n ℚ, w581521.LT.w512442 D.n v = 0 → v = 0 := fun v h => funext fun i => by
    have := congrFun h i; simpa [w581521.LT.w512442] using this
  have w699394 : ∀ δ : w427199 D.n ℚ, (∀ t ∈ 𝔱, δ *ᵥ t = t) → ∀ z ∈ H₀, δ.map (algebraMap ℚ ℂ) *ᵥ z = z := by
    intro δ hδ z hz
    rw [w004413] at hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, ht, rfl⟩ := hu
      calc _ = w581521.LT.w512442 D.n (δ *ᵥ t) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ t i).symm
        _ = _ := by rw [hδ t ht]
    | zero => rw [Matrix.mulVec_zero]
    | add u v _ _ hu w573381 => rw [Matrix.mulVec_add, hu, w573381]
    | smul c u _ hu => rw [Matrix.mulVec_smul, hu]
  letI := w581521.LT.w797567 D.L ℂ
  letI := w581521.LT.la D.L ℂ
  haveI : LieAlgebra.IsKilling ℂ (w295602 D.n ℂ) := w581521.LT.w881889 D.L ℂ hxp
  let H : LieSubalgebra ℂ (w295602 D.n ℂ) :=
    { toSubmodule := H₀
      lie_mem' := fun {u v} hu w573381 => by
        show ad D.L ℂ u *ᵥ v ∈ H₀
        rw [w119787 u hu v w573381]; exact H₀.zero_mem }
  haveI : IsLieAbelian H := ⟨fun u v => Subtype.ext (w119787 _ u.2 _ v.2)⟩
  haveI : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => ha' y fun u k =>
    w119787 u k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m u k)) H.le_normalizer⟩
  haveI : IsAddTorsionFree (w295602 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) :=
    ⟨_, inferInstance, (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, B, w, W⟩ := w581521.LT.w117333 b

  choose α hα using fun k => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp k)
  replace hα : ∀ k (h : H), b.baseSupp k h = α k h := fun k h => (LinearMap.congr_fun (hα k) h).symm
  set V : Finset (ι → ℤ) := ((Finset.univ ×ˢ Finset.univ).image (fun p : I × I => w p.1 - w p.2) ∪
    Finset.univ.image w).filter (· ≠ 0) with hV
  let f : (ι → ℤ) → (w295602 D.n ℂ →ₗ[ℂ] ℂ) := fun v => ∑ k, ((v k : ℤ) : ℂ) • α k
  let g : (ι → ℤ) → (𝔱 →ₗ[ℚ] ℂ) := fun v => ((f v).restrictScalars ℚ) ∘ₗ (w581521.LT.w512442 D.n) ∘ₗ 𝔱.subtype
  have hfv : ∀ v z, f v z = ∑ k, ((v k : ℤ) : ℂ) * α k z := fun v z => by
    simp [f, LinearMap.sum_apply]
  have hg : ∀ v ∈ V, LinearMap.ker (g v) ≠ ⊤ := by
    intro v w573381 htop
    have w961853 : v ≠ 0 := (Finset.mem_filter.1 w573381).2
    obtain ⟨h, hh⟩ := w581521.LT.w009577 b (fun k => ((v k : ℤ) : ℂ))
    have w307406 : ∀ z ∈ H₀, f v z = 0 := by
      intro z hz
      rw [w004413] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : (⟨t, ht⟩ : 𝔱) ∈ LinearMap.ker (g v))
      | zero => exact map_zero _
      | add u v' _ _ hu hv' => rw [map_add, hu, hv', add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have e1 := w307406 h.1 h.2
    rw [hfv] at e1
    have e2 : ((∑ k, v k * v k : ℤ) : ℂ) = 0 := by
      rw [← e1]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_; rw [← hα, hh]
    have w694113 : ∑ k, v k * v k = 0 := by exact_mod_cast e2
    apply w961853; funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).1 w694113 k (Finset.mem_univ _)
    simpa using this
  obtain ⟨a', -, ha'⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (K := ℚ) (M := 𝔱)
    (Finset.univ : Finset V) (fun v => LinearMap.ker (g v.1)) (fun v => hg v.1 v.2)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _))
  have w247319 : ∀ v ∈ V, f v (w581521.LT.w512442 D.n a'.1) ≠ 0 := fun v w573381 h0 =>
    ha' (Set.mem_iUnion₂.2 ⟨⟨v, w573381⟩, Finset.mem_univ _, (LinearMap.mem_ker.2 h0 : a' ∈ LinearMap.ker (g v))⟩)
  set a : w295602 D.n ℚ := a'.1 with w112074
  have ha : a ∈ 𝔱 := a'.2
  set hA : H := ⟨w581521.LT.w512442 D.n a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ with w147219
  set lam : I → ℂ := fun j => ∑ k, ((w j k : ℤ) : ℂ) * b.baseSupp k hA with w605702
  have w798104 : ∀ j, lam j = f (w j) (w581521.LT.w512442 D.n a) := fun j => by
    rw [hfv]; exact Finset.sum_congr rfl fun k _ => by rw [hα]
  have w974988 : ∀ j j', w j ≠ w j' → lam j ≠ lam j' := by
    intro j j' w713276 heq
    have w573381 : w j - w j' ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, j'), by simp, rfl⟩),
      sub_ne_zero.2 w713276⟩
    apply w247319 _ w573381
    have e : f (w j - w j') (w581521.LT.w512442 D.n a) = lam j - lam j' := by
      rw [w798104, w798104, hfv, hfv, hfv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
    rw [e, heq, sub_self]
  have hnz : ∀ j, w j ≠ 0 → lam j ≠ 0 := by
    intro j w713276 heq
    have w573381 : w j ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), w713276⟩
    exact w247319 _ w573381 (by rw [← w798104]; exact heq)
  have w159144 : ∀ j, ad D.L ℂ (w581521.LT.w512442 D.n a) *ᵥ B j = lam j • B j := fun j => W.w648953 hA j
  have w539986 : (ad D.L ℚ a).map (algebraMap ℚ ℂ) = ad D.L ℂ (w581521.LT.w512442 D.n a) := (w581521.LT.w953561 a).symm
  have w022294 : ∀ j, (ad D.L ℚ a).map (algebraMap ℚ ℂ) *ᵥ B j = lam j • B j := fun j => by rw [w539986]; exact w159144 j
  have hr : ∀ j, lam j ∈ w022064 (ad D.L ℚ a) := fun j => w764456 _ (B.ne_zero j) (w022294 j)

  set A := ad D.L ℚ a with w948971
  have w348710 := minpoly.ne_zero (w516004 A)
  obtain ⟨P, w027417, hP⟩ := w581521.w234091.w745346.w344779 (minpoly ℚ A) w348710
  set δ₀ := aeval A P with hδ₀
  have w943137 : δ₀.map (algebraMap ℚ ℂ) = aeval (A.map (algebraMap ℚ ℂ)) P := w981291 A P
  have w887109 : ∀ j, δ₀.map (algebraMap ℚ ℂ) *ᵥ B j = aeval (lam j) P • B j := fun j => by
    rw [w943137]; exact w067412 (w022294 j) P
  obtain ⟨t₀, ht₀, w381486⟩ : ∃ t ∈ 𝔱, t ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have i0 : Fin D.n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hm : (Pi.single i0 (1 : ℚ) : w295602 D.n ℚ) ∈ 𝔱 := (w362383 _).2 fun t ht => by
      rw [hcon t ht, w581521.L.w611040, Matrix.zero_mulVec]
    have := congrFun (hcon _ hm) i0
    simp at this
  have w594047 : (0 : ℂ) ∈ w022064 A := by
    refine w764456 A (z := w581521.LT.w512442 D.n t₀) (fun h => w381486 (w866682 _ h)) ?_
    rw [w539986, ← w581521.LT.w894268, hab a ha t₀ ht₀, map_zero, zero_smul]
  have hP0 : aeval (0 : ℂ) P = 1 := by
    have := (hP 0 w594047).2 0 w594047 (by rwa [add_zero])
    rw [add_zero] at this
    exact (mul_eq_left₀ (hP 0 w594047).1).1 this.symm
  have w190203 : aeval (0 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero, hP0, map_one]
  have w642880 : ∀ u, δ₀ * ad D.L ℚ u = ad D.L ℚ (δ₀ *ᵥ u) * δ₀ := by
    have hF : w603667 D.L (δ₀.map (algebraMap ℚ ℂ)) = 0 := by
      refine B.ext fun j => ?_
      rw [LinearMap.zero_apply]
      refine Matrix.toLin'.injective (B.ext fun j' => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, w354702, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, w887109, w887109, w581521.L.w758509, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, sub_eq_zero]
      by_cases h0 : ad D.L ℂ (B j) *ᵥ B j' = 0
      · rw [h0, Matrix.mulVec_zero, smul_zero]
      have hb := w304772 D.L (w159144 j) (w159144 j')
      rw [← w539986] at hb
      rw [w943137, w067412 hb, (hP _ (hr j)).2 _ (hr j') (w764456 A h0 hb)]
    intro u
    have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (u i))) hF
    simp only [w354702, LinearMap.zero_apply, sub_eq_zero] at e
    rw [← w146447,
      show (δ₀.map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (u i)) =
        fun i => algebraMap ℚ ℂ ((δ₀ *ᵥ u) i) from
        funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ u k).symm,
      ← w146447, ← Matrix.map_mul, ← Matrix.map_mul] at e
    exact Matrix.map_injective (algebraMap ℚ ℂ).injective e
  have w557112 : δ₀.det ≠ 0 := w956193 fun b hb => (hP b hb).1
  have hAx : A.map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
    rw [w146447]
    have : (fun i => algebraMap ℚ ℝ (a i)) = w729349 a := funext fun i => by simp [w729349]
    rw [this]; exact ty a ha
  have hfx : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by rw [w617217]; exact w588914 w190203 hAx
  have w624991 : ∀ t ∈ 𝔱, δ₀ *ᵥ t = t := fun t ht => by
    have := w588914 (R := ℚ) (w := t) w190203 (by simpa using hab a ha t ht)
    simpa using this
  have w794752 : w380013.w036862 D 𝔱 δ₀ := ⟨(w518984 D hx w642880 w557112 hfx).2.2, w557112, w624991⟩
  have w887564 : (minpoly ℚ δ₀).Separable := (w510490 D x hx δ₀ w642880 w557112 hfx).2.1
  have hwl : ∀ j j', lam j = lam j' → w j = w j' := fun j j' h => by
    by_contra w713276; exact w974988 j j' w713276 h
  have hPl : ∀ j j', aeval (lam j) P = aeval (lam j') P → w j = w j' := fun j j' h => hwl j j' (w027417 (hr j) (hr j') h)
  have w197401 : ∀ j, aeval (lam j) P ∈ w022064 δ₀ := fun j => w764456 δ₀ (B.ne_zero j) (w887109 j)
  have w602920 : ∀ v, δ₀ *ᵥ v = v → v ∈ 𝔱 := by
    intro v w573381
    have hvc : δ₀.map (algebraMap ℚ ℂ) *ᵥ w581521.LT.w512442 D.n v = (1 : ℂ) • w581521.LT.w512442 D.n v := by
      rw [one_smul]
      calc _ = w581521.LT.w512442 D.n (δ₀ *ᵥ v) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ v i).symm
        _ = _ := by rw [w573381]
    have w734129 := w222046 B w887109 hvc
    have hmem : w581521.LT.w512442 D.n v ∈ H₀ := by
      rw [← B.sum_repr (w581521.LT.w512442 D.n v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases h : B.repr (w581521.LT.w512442 D.n v) j = 0
      · rw [h, zero_smul]; exact H₀.zero_mem
      · have e1 : aeval (lam j) P = aeval (0 : ℂ) P := by rw [w734129 j h, hP0]
        have e2 : lam j = 0 := w027417 (hr j) w594047 e1
        have w694113 : w j = 0 := by by_contra hw; exact hnz j hw e2
        exact H₀.smul_mem _ (W.tor j w694113)
    refine (w362383 v).2 fun t ht => w866682 _ ?_
    rw [w581521.LT.w894268]; exact (hc _).1 hmem t ht
  have w725415 : D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 := by
    have hI : Fintype.card I = D.n := by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    have hz := W.card
    have hrk := w581521.LT.w906766 b
    have hle : Module.finrank ℂ H₀ ≤ Module.finrank ℚ 𝔱 := by
      set e := Module.finBasis ℚ 𝔱
      have w217862 : H₀ ≤ Submodule.span ℂ (Set.range fun i => w581521.LT.w512442 D.n (e i : w295602 D.n ℚ)) := by
        rw [w004413, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        have ht' : t = ∑ i, e.repr ⟨t, ht⟩ i • (e i : w295602 D.n ℚ) := by
          have := congrArg Subtype.val (e.sum_repr ⟨t, ht⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at this
          exact this.symm
        rw [ht', map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      calc Module.finrank ℂ H₀ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => w581521.LT.w512442 D.n (e i : w295602 D.n ℚ))) :=
            Submodule.finrank_mono w217862
        _ ≤ Fintype.card (Fin (Module.finrank ℚ 𝔱)) := finrank_range_le_card _
        _ = _ := Fintype.card_fin _
    have hH : Module.finrank ℂ H.toSubmodule = Module.finrank ℂ H₀ := rfl
    have w978780 : 0 < Fintype.card ι := by
      rw [← hrk, hH]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, Submodule.subset_span ⟨t₀, ht₀, rfl⟩⟩,
        fun h => w381486 (w866682 _ (congrArg Subtype.val h))⟩
    obtain ⟨j₀, w095346⟩ : ∃ j, w j = 0 := by
      by_contra hcon; push_neg at hcon
      have : (Finset.univ.filter fun j => w j = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hcon j
      omega
    set T := Finset.univ.filter fun j => w j ≠ 0 with hT
    have w236722 : T.card + Fintype.card ι = D.n := by
      rw [← hz, ← hI, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hinj : Set.InjOn (fun j => aeval (lam j) P) (insert j₀ T : Finset I) := by
      intro j hj j' hj' h
      have e := hPl j j' h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hT, Finset.mem_filter] at hj hj'
      by_cases hw : w j = 0
      · rcases hj with rfl | hj; rcases hj' with rfl | hj'
        · rfl
        · exact absurd (e.symm.trans hw) hj'.2
        · exact absurd hw hj.2
      · exact W.inj j j' e hw
    have hsub : (insert j₀ T).image (fun j => aeval (lam j) P) ⊆ ((minpoly ℚ δ₀).aroots ℂ).toFinset := by
      intro μ hμ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hμ
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (w516004 δ₀), (mem_rootSet.1 (w197401 j)).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp [hT, w095346])] at h1
    have h2 : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ (minpoly ℚ δ₀).natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))
    omega

  have w883040 : ∀ δ, w380013.w036862 D 𝔱 δ → ∃ Q : ℚ[X], δ = aeval δ₀ Q := by
    intro δ hδ
    obtain ⟨⟨w865852, -⟩, -, w523957⟩ := hδ
    have w672386 : δ * A = A * δ := by rw [w948971, w865852 a, w523957 a ha]
    have w367202 : ∀ z, ad D.L ℂ (w581521.LT.w512442 D.n a) *ᵥ (δ.map (algebraMap ℚ ℂ) *ᵥ z) =
        δ.map (algebraMap ℚ ℂ) *ᵥ (ad D.L ℂ (w581521.LT.w512442 D.n a) *ᵥ z) := fun z => by
      rw [← w539986, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, w672386]
    have hact : ∀ j, ∃ c : ℂ, δ.map (algebraMap ℚ ℂ) *ᵥ B j = c • B j ∧ (w j = 0 → c = 1) := by
      intro j
      by_cases hw : w j = 0
      · exact ⟨1, by rw [one_smul]; exact w699394 δ w523957 (B j) (W.tor j hw), fun _ => rfl⟩
      · refine ⟨_, w559996 B w159144 (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw)) ?_,
          fun h => absurd h hw⟩
        rw [w367202, w159144, Matrix.mulVec_smul]
    choose c w536415 hc1 using hact
    let F : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then c h.choose else 0
    have hFc : ∀ j, F (aeval (lam j) P) = c j := by
      intro j
      have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
      simp only [F, dif_pos h]
      have hw := hPl _ _ h.choose_spec
      by_cases h0 : w j = 0
      · rw [hc1 _ (hw.trans h0), hc1 _ h0]
      · rw [W.inj _ _ hw (by rwa [hw])]
    have hroots : ∀ μ ∈ w022064 δ₀, ∃ j, aeval (lam j) P = μ := by
      intro μ hμ
      obtain ⟨z, w333658, hz⟩ := w788531 δ₀ hμ
      obtain ⟨j, hj⟩ : ∃ j, B.repr z j ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply w333658
        rw [← B.sum_repr z]; simp [hcon]
      exact ⟨j, w222046 B w887109 hz j hj⟩
    have hequiv : ∀ σ : w509195, ∀ μ ∈ (minpoly ℚ δ₀).rootSet ℂ, σ (F μ) = F (σ μ) := by
      intro σ μ hμ
      obtain ⟨j, rfl⟩ := hroots μ hμ
      have w553526 : A.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (lam j) • (σ ∘ B j) := by
        rw [← w744856, w022294 j, w581521.LT.w988095]
      have w732630 : σ ∘ B j ≠ 0 := w581521.LT.w421590 σ (B.ne_zero j)
      obtain ⟨k, hk⟩ : ∃ k, B.repr (σ ∘ B j) k ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply w732630
        rw [← B.sum_repr (σ ∘ B j)]; simp [hcon]
      have hlk : lam k = σ (lam j) := w222046 B w022294 w553526 k hk
      rw [w468006, ← hlk, hFc, hFc]
      by_cases hwk : w k = 0
      · have w227408 : lam k = 0 := by simp [w605702, hwk]
        have hlj : lam j = 0 := by rw   [w227408] at hlk; exact (map_eq_zero σ).1 hlk.symm
        have w192477 : w j = 0 := by by_contra hw; exact hnz j hw hlj
        rw [hc1 j w192477, hc1 k hwk, map_one]
      · have w706694 := w559996 B w022294 (j := k)
          (fun k' hk' => W.inj k' k (hwl k' k hk') (by rw [hwl k' k hk']; exact hwk)) (z := σ ∘ B j) (by rw [hlk]; exact w553526)
        have e1 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (c j) • (σ ∘ B j) := by
          rw [← w744856, w536415, w581521.LT.w988095]
        have e2 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = c k • (σ ∘ B j) := by
          conv_lhs => rw [w706694]
          rw [Matrix.mulVec_smul, w536415, smul_smul, mul_comm, ← smul_smul, ← w706694]
        exact smul_left_injective ℂ w732630 (e1.symm.trans e2)
    obtain ⟨Q, hQ⟩ := w034678 (minpoly ℚ δ₀) F hequiv
    refine ⟨Q, Matrix.map_injective (algebraMap ℚ ℂ).injective (w989156 B fun j => ?_)⟩
    show δ.map (algebraMap ℚ ℂ) *ᵥ B j = (aeval δ₀ Q).map (algebraMap ℚ ℂ) *ᵥ B j
    rw [w536415, w981291, w067412 (w887109 j) Q, hQ _ (w197401 j), hFc]
  have w888246 : ∀ z, ad D.L ℂ (w581521.LT.w512442 D.n a) *ᵥ (ad D.L ℂ (v337716 x) *ᵥ z) =
      ad D.L ℂ (v337716 x) *ᵥ (ad D.L ℂ (w581521.LT.w512442 D.n a) *ᵥ z) := fun z => by
    rw [w581521.L.v511422, (hc _).1 hxH a ha, w581521.L.w611040, Matrix.zero_mulVec, zero_add]
  have w102966 : ∀ j, ∃ d : ℂ, ad D.L ℂ (v337716 x) *ᵥ B j = d • B j ∧ (w j = 0 → d = 0) := by
    intro j
    by_cases hw : w j = 0
    · exact ⟨0, by rw [zero_smul]; exact w119787 _ hxH _ (W.tor j hw), fun _ => rfl⟩
    · exact ⟨_, w559996 B w159144 (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw))
        (by rw [w888246, w159144, Matrix.mulVec_smul]), fun h => absurd h hw⟩
  choose d w600512 w579870 using w102966
  let G : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then d h.choose else 0
  have w779249 : ∀ j, G (aeval (lam j) P) = d j := by
    intro j
    have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
    simp only [G, dif_pos h]
    have hw := hPl _ _ h.choose_spec
    by_cases h0 : w j = 0
    · rw [w579870 _ (hw.trans h0), w579870 _ h0]
    · rw [W.inj _ _ hw (by rwa [hw])]
  set S : Finset ℂ := Finset.univ.image fun j => aeval (lam j) P
  refine ⟨δ₀, ⟨w794752, w602920, w887564, w725415⟩, w883040, Lagrange.interpolate S id G, ?_⟩
  have hqc : w933418.v083616 δ₀ = δ₀.map (algebraMap ℚ ℂ) := by
    ext i j; show (((δ₀ i j : ℚ) : ℝ) : ℂ) = algebraMap ℚ ℂ (δ₀ i j); simp
  rw [hqc]
  refine w989156 B fun j => ?_
  show ad D.L ℂ (v337716 x) *ᵥ B j = _
  have w925635 := Lagrange.eval_interpolate_at_node (s := S) (v := id) G (Set.injOn_id _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [id] at w925635
  rw [w600512, w035710 (w887109 j), Polynomial.coe_aeval_eq_eval, w925635, w779249]

end w581521.w851932
