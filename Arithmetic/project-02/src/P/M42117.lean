module
public import P.M93639
public import P.M05425
public import P.M24059
public import P.M44924
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace w387988.w430892.w142503
open MvPolynomial TensorProduct

variable (S : w192698) {m n : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
  {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
  {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

section Transfer

private theorem w465852 {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w672966 {q : MvPolynomial (Fin (S.r + 1)) S.E}
    (hq : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) :=
    Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : X o * q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    have w029413 : ∀ i, aeval y (σ i) = 0 := fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [map_mul, hq y hy0 w029413, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have w441061 : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap]
    exact hx i
  have h := w441061 hN
  rw [RingHom.mem_ker] at h
  erw [map_pow, map_mul, aeval_X] at h
  exact (mul_eq_zero.mp (pow_eq_zero_iff'.mp h).1).resolve_left ho

private theorem w226141 {A B : Type} [Fintype A] [Fintype B] {T : Type} [CommRing T] [Algebra S.E T]
    (F : MvPolynomial (A ⊕ B) S.E) (v : A → T) (w : B → T) :
    aeval (Sum.elim v w) F =
      ∑ γ ∈ F.support, (∏ a, v a ^ γ (Sum.inl a)) * (F.coeff γ • ∏ b, w b ^ γ (Sum.inr b)) := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Algebra.smul_def]
  ring

private theorem w206976 {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (hy0 : y ≠ 0)
    (hy : ∀ i, aeval y (σ i) = 0) :
    aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] y l) F = 0 := by
  classical
  let w258636 : F.support → L := fun γ => F.coeff γ.1 • ∏ b, y b ^ γ.1 (Sum.inr b)
  let W : Submodule S.E L := Submodule.span S.E (Set.range w258636)
  have w895458 : ∀ γ, w258636 γ ∈ W := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  have : Module.Finite S.E W := Module.Finite.span_of_finite S.E (Set.finite_range _)
  let w188202 := Module.finBasis S.E W
  let lam : F.support → Fin (Module.finrank S.E W) → S.E := fun γ u => w188202.repr ⟨w258636 γ, w895458 γ⟩ u
  have hrep : ∀ γ, w258636 γ = ∑ u, lam γ u • (w188202 u : L) := fun γ => by
    have := congrArg Subtype.val (w188202.sum_repr ⟨w258636 γ, w895458 γ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  let H : Fin (Module.finrank S.E W) → MvPolynomial (Fin (S.r + 1)) S.E := fun u =>
    ∑ γ : F.support, C (lam γ u) * ∏ a, X a ^ γ.1 (Sum.inl a)
  have hH : ∀ u, aeval x (H u) = 0 := by
    intro u
    refine w672966 S ?_ hx0 hx
    intro a ha0 ha
    have hFa : aeval (Sum.elim (fun l => algebraMap S.E L (a l)) y) F = 0 := by
      have hq : ∀ b : Fin (S.r + 1) → S.E, b ≠ 0 → (∀ i, aeval b (σ i) = 0) →
          aeval b (aeval (Sum.elim (fun l => C (a l)) X) F) = 0 := by
        intro b w055743 hb
        rw [← AlgHom.comp_apply, comp_aeval]
        have w990265 : (fun s => aeval b (Sum.elim (fun l => C (a l)) X s)) = Sum.elim a b := by
          funext s
          cases s <;> simp
        rw [w990265]
        exact hF a b ha0 w055743 ha hb
      have := w672966 S hq hy0 hy
      rw [← AlgHom.comp_apply, comp_aeval] at this
      have w990265 : (fun s => aeval y (Sum.elim (fun l => C (a l)) X s)) =
          Sum.elim (fun l => algebraMap S.E L (a l)) y := by
        funext s
        cases s <;> simp
      rw [w990265] at this
      exact this
    rw [w226141] at hFa
    have hsum : (∑ γ : F.support, (∏ l, a l ^ γ.1 (Sum.inl l)) • (⟨w258636 γ, w895458 γ⟩ : W)) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hFa, ← Finset.sum_coe_sort F.support]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Submodule.coe_smul, Algebra.smul_def, map_prod, map_pow, w258636]
    have := congrArg (fun w => w188202.repr w u) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, lam]
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [w226141, ← Finset.sum_coe_sort F.support]
  have w220495 : ∀ γ : F.support, (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) *
      (F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b)) =
      ∑ u, (lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (w188202 u : L) := by
    intro γ
    have h1 : (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) =
        (∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (1 : L) := by
      have := map_prod (Algebra.TensorProduct.includeLeft : L →ₐ[S.E] L ⊗[S.E] L)
        (fun a => x a ^ γ.1 (Sum.inl a)) Finset.univ
      simp only [Algebra.TensorProduct.includeLeft_apply, map_pow] at this
      exact this.symm
    have h2 : F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b) = (1 : L) ⊗ₜ[S.E] w258636 γ := by
      have := map_prod (Algebra.TensorProduct.includeRight : L →ₐ[S.E] L ⊗[S.E] L)
        (fun b => y b ^ γ.1 (Sum.inr b)) Finset.univ
      simp only [Algebra.TensorProduct.includeRight_apply, map_pow] at this
      rw [← this, ← tmul_smul]
    rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hrep, tmul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tmul_smul, smul_tmul']
  simp only [w220495]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← sum_tmul]
  have := hH u
  simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X] at this
  have h0 : ∑ γ : F.support, lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a) = 0 := by
    rw [← this]
    exact Finset.sum_congr rfl fun γ _ => by rw [Algebra.smul_def]
  rw [h0, zero_tmul]

private theorem w883961 {K2 : Type} [Field K2] [Algebra S.E K2] (i i' : L →ₐ[S.E] K2) {A B : Type}
    (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.productMap i i'
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim (fun l => i (v l)) fun l => i' (w l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.productMap i i'
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) =
      Sum.elim (fun l => i (v l)) fun l => i' (w l) := by
    funext s
    cases s <;> simp
  rw [h]

private theorem w296185 {A B : Type} (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.lmul' S.E
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim v w) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.lmul' S.E
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) = Sum.elim v w := by
    funext s
    cases s <;> simp
  rw [h]

theorem w438530 (hσ : v178736 σ) (w512847 : w222415 S σ) {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0)
    (hx : ∀ i, aeval x (σ i) = 0) (i : S.ι) : aeval x (S.ρ i) = 0 := by
  have := w672966 S (q := map (algebraMap S.k S.E) (S.ρ i)) (fun y hy0 hy => by
    obtain ⟨P, hP⟩ := w512847 y hy0 hy
    rw [aeval_map_algebraMap]
    exact w473788.v294081.v753664.v754373 S.homogeneous hP i) hx0 hx
  rwa [aeval_map_algebraMap] at this

end Transfer

section Laws

private theorem w149267 (D : Derivation S.E L L) :
    ∃ (K2 : Type) (_ : Field K2) (_ : Algebra S.k K2) (_ : Algebra S.E K2) (_ : IsScalarTower S.k S.E K2)
      (i i' : L →ₐ[S.E] K2) (D' : Derivation S.E K2 K2), Function.Injective (Algebra.TensorProduct.productMap i i') ∧
        (∀ a, D' (i a) = i (D a)) ∧ ∀ c, D' (i' c) = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K2, _, _, _, _, i, i', hi⟩ := w883088.w384627 S.k S.E L L
  obtain ⟨D', h1, h2⟩ := w578328.w783895 i i' hi D 0
  exact ⟨K2, inferInstance, inferInstance, inferInstance, inferInstance, i, i', D', hi, h1, fun c => by
    rw [h2, Derivation.zero_apply, map_zero]⟩

private def w887095 (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L) (D : L → L) :
    L :=
  ∑ m, aeval x (v930599 (pderiv (Sum.inl m) p)) * D (x m)

private theorem w883509 (lam : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (o i : Fin (S.r + 1)) (x : Fin (S.r + 1) → L) (D : L → L) :
    w112743 lam o i x D =
      aeval x (v930599 (lam o)) * w887095 S (lam i) x D - aeval x (v930599 (lam i)) * w887095 S (lam o) x D := by
  simp only [w112743, w279235, w887095, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem w950893 (p q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L)
    (D : L → L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) (map (algebraMap S.k S.E) p * map (algebraMap S.k S.E) q)) *
        D (x m) = aeval x (v930599 p) * w887095 S q x D + aeval x (v930599 q) * w887095 S p x D := by
  simp only [Derivation.leibniz, pderiv_map, smul_eq_mul, map_add, map_mul, aeval_map_algebraMap, w887095,
    ← w451843, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem w667076 (hσ : v178736 σ) (w512847 : w222415 S σ) (hL : w406794 S σ law)
    {e : Fin (S.r + 1) → S.E} {w737203 : Fin (S.r + 1)} (he : (0 : S.G.v294081 S.E).v753664 e) (he₀ : e w737203 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (j : Fin n) (l : Fin (S.r + 1)) :
    aeval x (v930599 (law j l)) = algebraMap S.E L (e l) * aeval x (v930599 (law j w737203)) := by
  have := w672966 S (q := map (algebraMap S.k S.E) (v930599 (law j l)) -
    C (e l) * map (algebraMap S.k S.E) (v930599 (law j w737203))) ?_ hx0 hx
  · rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at this
    exact this
  · intro y hy0 hy
    obtain ⟨P, hP⟩ := w512847 y hy0 hy
    have w365465 : P.w662836 σ := (w473788.v294081.v753664.w660725 hσ hP).2 hy
    obtain ⟨-, hs⟩ := hL P P y y w365465 w365465 hP hP
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, w451843, w451843,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hz : ∀ l', aeval (Sum.elim y y) (law j l') = 0
    · rw [hz l, hz w737203, mul_zero, sub_zero]
    · push Not at hz
      obtain ⟨l1, w239942⟩ := hz
      have h0 := hs j l1 w239942
      rw [sub_self] at h0
      obtain ⟨u, -, hu⟩ := w473788.v294081.v753664.w317189 he h0
      have h1 := congrFun hu l
      have h2 := congrFun hu w737203
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, he₀]
      ring

private theorem w775332 {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) F) * D (x m) = 0 := by
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, w750152⟩ := w149267 S D
  have hT := w206976 S hF hx0 hx hx0 hx
  have hK : aeval (Sum.elim (fun l => i (x l)) fun l => i' (x l)) F = 0 := by
    rw [← w883961 S i i', hT, map_zero]
  have w730030 := congrArg D' hK
  rw [w671996.v259204, map_zero, Fintype.sum_sum_type] at w730030
  simp only [Sum.elim_inl, Sum.elim_inr, hD1, w750152, smul_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero] at w730030
  let tt : L ⊗[S.E] L := ∑ m, aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
    (pderiv (Sum.inl m) F) * (D (x m) ⊗ₜ[S.E] (1 : L))
  have w654578 : Algebra.TensorProduct.productMap i i' tt = 0 := by
    simp only [tt, map_sum, map_mul, w883961, Algebra.TensorProduct.productMap_apply_tmul, map_one,
      mul_one]
    exact w730030
  have h0 : tt = 0 := hi (w654578.trans (map_zero _).symm)
  have := congrArg (Algebra.TensorProduct.lmul' S.E) h0
  simp only [tt, map_sum, map_mul, w296185, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at this
  exact this

end Laws

theorem w922179 (hΛ : ∀ b, S.ω.Λ b = ∅) (hσ : v178736 σ) (w512847 : w222415 S σ) (hL : w406794 S σ law)
    {e : Fin (S.r + 1) → S.E} {w737203 : Fin (S.r + 1)} (he : (0 : S.G.v294081 S.E).v753664 e) (he₀ : e w737203 = 1)
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (hxo : x o = 1) (hx : ∀ i, aeval x (σ i) = 0)
    (D : Derivation S.E L L) (j : Fin n) (a : Fin S.ω.g) :
    aeval x (v930599 (law j w737203)) ^ 2 * S.ω.v080867 a o x D =
      ∑ i, algebraMap S.E L (aeval e (S.ω.c a w737203 i)) * w112743 (law j) w737203 i x D := by
  classical
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
  set g := aeval x (v930599 (law j w737203)) with w697879
  have w605702 : ∀ l, aeval x (v930599 (law j l)) = algebraMap S.E L (e l) * g := fun l =>
    w667076 S hσ w512847 hL he he₀ hx0 hx j l
  have hqv : ∀ l, w112743 (law j) w737203 l x D =
      g * (w887095 S (law j l) x D - algebraMap S.E L (e l) * w887095 S (law j w737203) x D) := fun l => by
    rw [w883509, w605702 l, ← w697879]
    ring
  by_cases hg : g = 0
  · simp only [hqv, hg]
    simp
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, w750152⟩ := w149267 S D
  obtain ⟨Z, w634240⟩ : ∃ Z : Fin (S.r + 1) → L ⊗[S.E] L, Z = fun l =>
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (map (algebraMap S.k S.E) (law j l)) := ⟨_, rfl⟩
  obtain ⟨v, w895335⟩ : ∃ v : Fin (S.r + 1) → K2, v = fun l => i (x l) := ⟨_, rfl⟩
  obtain ⟨v', w809951⟩ : ∃ v' : Fin (S.r + 1) → K2, v' = fun l => i' (x l) := ⟨_, rfl⟩
  obtain ⟨z, w287964⟩ : ∃ z : Fin (S.r + 1) → K2, z = fun l => Algebra.TensorProduct.productMap i i' (Z l) :=
    ⟨_, rfl⟩
  have hz : ∀ l, z l = aeval (Sum.elim v v') (law j l) := fun l => by
    rw [w287964, w634240, w895335, w809951]
    show Algebra.TensorProduct.productMap i i' (aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L))
      fun l => (1 : L) ⊗ₜ[S.E] x l) (map (algebraMap S.k S.E) (law j l))) = _
    rw [w883961 S i i' x x, aeval_map_algebraMap]
  have w447984 : ∀ l, aeval v (S.ρ l) = 0 := fun l => by
    have := congrArg (i.restrictScalars S.k) (w438530 S hσ w512847 hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [w895335]
    exact this
  have w290908 : ∀ l, aeval v' (S.ρ l) = 0 := fun l => by
    have := congrArg (i'.restrictScalars S.k) (w438530 S hσ w512847 hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [w809951]
    exact this
  have hvo : v o = 1 := by simp [w895335, hxo]
  have w707526 : v' o = 1 := by simp [w809951, hxo]
  obtain ⟨w300491, w462405⟩ := w473788.v294081.w345183 S.homogeneous w447984 ⟨o, hΛ o, by rw [hvo]; exact one_ne_zero⟩
  obtain ⟨w297251, w717004⟩ := w473788.v294081.w345183 S.homogeneous w290908 ⟨o, hΛ o, by rw [w707526]; exact one_ne_zero⟩
  have w884877 : z w737203 ≠ 0 := by
    intro h0
    apply hg
    have h1 : Z w737203 = 0 := hi ((congrFun w287964 w737203).symm.trans h0 |>.trans (map_zero _).symm)
    have := congrArg (Algebra.TensorProduct.lmul' S.E) h1
    rw [w634240, map_zero] at this
    beta_reduce at this
    rw [w296185, aeval_map_algebraMap] at this
    rw [w697879, w451843]
    exact this
  obtain ⟨j', l', hjl⟩ := S.G.complete K2 w300491 w297251 v v' w462405 w717004
  let w : Fin (S.r + 1) → K2 := fun l => aeval (Sum.elim v v') (S.G.law j' l)
  have hw : ((S.G.group K2).sub w300491 w297251).v753664 w := S.G.sound K2 w300491 w297251 v v' w462405 w717004 j' l' hjl
  have w159613 : ∀ a b, z a * w b = z b * w a := by
    intro a b
    let N : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
      map (algebraMap S.k S.E) (law j a) * map (algebraMap S.k S.E) (S.G.law j' b) -
        map (algebraMap S.k S.E) (law j b) * map (algebraMap S.k S.E) (S.G.law j' a)
    have hN : ∀ a0 w277002 : Fin (S.r + 1) → S.E, a0 ≠ 0 → w277002 ≠ 0 → (∀ i, aeval a0 (σ i) = 0) →
        (∀ i, aeval w277002 (σ i) = 0) → aeval (Sum.elim a0 w277002) N = 0 := by
      intro a0 w277002 ha0 w055743 ha hb
      obtain ⟨P, hP⟩ := w512847 a0 ha0 ha
      obtain ⟨Q, hQ⟩ := w512847 w277002 w055743 hb
      obtain ⟨-, hs⟩ := hL P Q a0 w277002 ((w473788.v294081.v753664.w660725 hσ hP).2 ha)
        ((w473788.v294081.v753664.w660725 hσ hQ).2 hb) hP hQ
      simp only [N, map_sub, map_mul, aeval_map_algebraMap]
      by_cases w922698 : ∀ l, aeval (Sum.elim a0 w277002) (law j l) = 0
      · rw [w922698 a, w922698 b]
        ring
      by_cases hz2 : ∀ l, aeval (Sum.elim a0 w277002) (S.G.law j' l) = 0
      · rw [hz2 a, hz2 b]
        ring
      push Not at w922698 hz2
      obtain ⟨l1, w239942⟩ := w922698
      obtain ⟨w079641, w667311⟩ := hz2
      obtain ⟨u, -, hu⟩ := w473788.v294081.v753664.w317189 (hs j l1 w239942) (S.G.sound S.E P Q a0 w277002 hP hQ j' w079641 w667311)
      have h1 := congrFun hu a
      have h2 := congrFun hu b
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      ring
    have hT := w206976 S hN hx0 hx hx0 hx
    have hK := congrArg (Algebra.TensorProduct.productMap i i') hT
    rw [w883961, map_zero] at hK
    simp only [N, map_sub, map_mul, aeval_map_algebraMap] at hK
    rw [hz a, hz b]
    rw [← w895335, ← w809951] at hK
    exact sub_eq_zero.mp hK
  have hwo : w w737203 ≠ 0 := by
    intro h0
    apply hw.v915263
    funext b
    have := w159613 w737203 b
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left w884877
  let w210557 : Fin (S.r + 1) → K2 := fun l => z l / z w737203
  have w431655 : w210557 = (w w737203)⁻¹ • w := funext fun l => by
    simp only [w210557, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_iff w884877]
    have := w159613 w737203 l
    field_simp
    linear_combination -this
  have w355847 : ((S.G.group K2).sub w300491 w297251).v753664 w210557 := by
    rw [w431655]
    exact hw.smul (inv_ne_zero hwo)
  have w602136 : S.ω.w402805 w737203 w210557 := ⟨hΛ w737203, div_self w884877, w473788.v294081.v753664.v754373 S.homogeneous w355847⟩
  have w402475 : S.ω.w402805 o v := ⟨hΛ o, hvo, w447984⟩
  have w432021 : S.ω.w402805 o v' := ⟨hΛ o, w707526, w290908⟩
  let D2 : Derivation S.k K2 K2 := D'.restrictScalars S.k
  have w365541 := (w473788.w606158.v489398 S.G S.homogeneous a D2).map_sub w300491 w297251
  rw [w473788.w606158.w326862 S.G S.homogeneous a D2 w462405 w402475,
    w473788.w606158.w326862 S.G S.homogeneous a D2 w717004 w432021] at w365541
  erw [w473788.w606158.w326862 S.G S.homogeneous a D2 w355847 w602136] at w365541
  have w433241 : S.ω.v080867 a o v' D2 = 0 := by
    unfold w473788.v080867
    refine Finset.sum_eq_zero fun l _ => ?_
    show aeval v' (S.ω.c a o l) * D' (v' l) = 0
    simp only [w809951, w750152, mul_zero]
  have hcomm : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = i (aeval x q) := fun q => by
    have := (AlgHom.comp_apply (i.restrictScalars S.k) (aeval x) q).symm
    rw [comp_aeval] at this
    rw [w895335]
    exact this.symm
  have w813624 : S.ω.v080867 a o v D2 = i (S.ω.v080867 a o x D) := by
    unfold w473788.v080867
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show aeval v (S.ω.c a o l) * D' (v l) = _
    rw [hcomm, map_mul]
    congr 1
    simp only [w895335, hD1]
  rw [w433241, sub_zero, w813624] at w365541
  set ζ := z w737203 with hζ
  have w651831 : w210557 = ζ⁻¹ • z := funext fun l => by
    simp only [w210557, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hζ]
  have w238992 : ζ ^ (S.ω.M + 2) * i (S.ω.v080867 a o x D) =
      ∑ l, aeval z (S.ω.c a w737203 l) * (ζ * D' (z l) - z l * D' ζ) := by
    rw [← w365541]
    unfold w473788.v080867
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ζ ^ (S.ω.M + 2) * (aeval w210557 (S.ω.c a w737203 l) * D' (w210557 l)) = _
    have hA : aeval w210557 (S.ω.c a w737203 l) = (ζ⁻¹) ^ S.ω.M * aeval z (S.ω.c a w737203 l) := by
      rw [w651831, w465852 (S.ω.homogeneous a w737203 l)]
    have hC : w210557 l * ζ = z l := div_mul_cancel₀ (z l) w884877
    have hB : ζ * D' (w210557 l) = D' (z l) - w210557 l * D' ζ := by
      have h := D'.leibniz (w210557 l) ζ
      rw [hC, smul_eq_mul, smul_eq_mul] at h
      rw [h]
      ring
    have hP : ζ ^ (S.ω.M + 2) * (ζ⁻¹) ^ S.ω.M = ζ ^ 2 := by
      rw [pow_add, mul_comm (ζ ^ S.ω.M), mul_assoc, ← mul_pow, mul_inv_cancel₀ w884877, one_pow, mul_one]
    linear_combination (ζ ^ (S.ω.M + 2) * D' (w210557 l)) * hA + (aeval z (S.ω.c a w737203 l) * D' (w210557 l)) * hP +
      (aeval z (S.ω.c a w737203 l) * ζ) * hB - (aeval z (S.ω.c a w737203 l) * D' ζ) * hC
  rw [hζ] at w238992
  obtain ⟨w943318, w834944⟩ : ∃ w943318 : Fin (S.r + 1) → L ⊗[S.E] L, w943318 = fun l => ∑ m,
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (pderiv (Sum.inl m) (map (algebraMap S.k S.E) (law j l))) * (D (x m) ⊗ₜ[S.E] (1 : L)) := ⟨_, rfl⟩
  have w733793 : ∀ l, Algebra.TensorProduct.productMap i i' (w943318 l) = D' (z l) := fun l => by
    rw [hz l, (aeval_map_algebraMap S.E _ _).symm, w671996.v259204, Fintype.sum_sum_type, w834944]
    simp only [Sum.elim_inl, Sum.elim_inr, w895335, w809951, hD1, w750152, smul_zero, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, map_sum, map_mul, w883961,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  have w202654 : ∀ l, Algebra.TensorProduct.productMap i i' (Z l) = z l := fun l => by rw [w287964]
  have w144644 : ∀ l, Algebra.TensorProduct.productMap i i' (aeval Z (map (algebraMap S.k S.E) (S.ω.c a w737203 l))) =
      aeval z (S.ω.c a w737203 l) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap, w287964]
  have w107972 : Algebra.TensorProduct.productMap i i' (S.ω.v080867 a o x D ⊗ₜ[S.E] (1 : L)) =
      i (S.ω.v080867 a o x D) := by
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  obtain ⟨w687485, w421401⟩ : ∃ w687485 : L ⊗[S.E] L, w687485 = Z w737203 ^ (S.ω.M + 2) * (S.ω.v080867 a o x D ⊗ₜ[S.E] (1 : L)) -
      ∑ l, aeval Z (map (algebraMap S.k S.E) (S.ω.c a w737203 l)) * (Z w737203 * w943318 l - Z l * w943318 w737203) := ⟨_, rfl⟩
  have w404670 : w687485 = 0 := by
    apply hi
    rw [map_zero, w421401, map_sub, map_mul, map_pow, map_sum, w107972, w202654]
    simp only [map_mul, map_sub, w144644, w733793, w202654]
    linear_combination w238992
  have w931850 : ∀ l, Algebra.TensorProduct.lmul' S.E (Z l) = algebraMap S.E L (e l) * g := fun l => by
    rw [w634240]
    beta_reduce
    rw [w296185, aeval_map_algebraMap, ← w451843, w605702 l]
  have w336575 : ∀ l, Algebra.TensorProduct.lmul' S.E (w943318 l) = w887095 S (law j l) x D := fun l => by
    rw [w834944]
    beta_reduce
    rw [map_sum]
    unfold w887095
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, w296185, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, pderiv_map, aeval_map_algebraMap,
      w451843]
  have hcx : ∀ l, Algebra.TensorProduct.lmul' S.E (aeval Z (map (algebraMap S.k S.E) (S.ω.c a w737203 l))) =
      g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a w737203 l)) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap]
    simp only [w931850]
    rw [show (fun l => algebraMap S.E L (e l) * g) = g • (algebraMap S.E L ∘ e) from
      funext fun l => by simp [mul_comm], w465852 (S.ω.homogeneous a w737203 l),
      aeval_algebraMap_apply L e]
  have w831488 : Algebra.TensorProduct.lmul' S.E w687485 = g ^ (S.ω.M + 2) * S.ω.v080867 a o x D -
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a w737203 l))) *
        (g * w887095 S (law j l) x D - (algebraMap S.E L (e l) * g) * w887095 S (law j w737203) x D) := by
    rw [w421401, map_sub, map_mul, map_pow, map_sum, w931850, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, he₀,
      map_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hcx, map_sub, map_mul, map_mul, w931850, w931850, w336575, w336575, he₀, map_one, one_mul]
  have hfin := w831488.symm.trans ((congrArg (Algebra.TensorProduct.lmul' S.E) w404670).trans (map_zero _))
  simp only [hqv]
  apply mul_left_cancel₀ (pow_ne_zero S.ω.M hg)
  rw [Finset.mul_sum]
  have hsum : ∑ l, g ^ S.ω.M * (algebraMap S.E L (aeval e (S.ω.c a w737203 l)) *
      (g * (w887095 S (law j l) x D - algebraMap S.E L (e l) * w887095 S (law j w737203) x D))) =
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a w737203 l))) *
        (g * w887095 S (law j l) x D - (algebraMap S.E L (e l) * g) * w887095 S (law j w737203) x D) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  linear_combination hfin

theorem w155670 (hσ : v178736 σ) (w512847 : w222415 S σ) (hL : w406794 S σ law)
    {e : Fin (S.r + 1) → S.E} {w737203 : Fin (S.r + 1)} (he : (0 : S.G.v294081 S.E).v753664 e) (he₀ : e w737203 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) (j j' : Fin n)
    (i : Fin (S.r + 1)) :
    aeval x (v930599 (law j' w737203)) ^ 2 * w112743 (law j) w737203 i x D =
      aeval x (v930599 (law j w737203)) ^ 2 * w112743 (law j') w737203 i x D := by
  let M : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) (law j i) * map (algebraMap S.k S.E) (law j' w737203) -
      map (algebraMap S.k S.E) (law j' i) * map (algebraMap S.k S.E) (law j w737203)
  have hM : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) M = 0 := by
    intro a b ha0 w055743 ha hb
    obtain ⟨P, hP⟩ := w512847 a ha0 ha
    obtain ⟨Q, hQ⟩ := w512847 b w055743 hb
    obtain ⟨-, hs⟩ := hL P Q a b ((w473788.v294081.v753664.w660725 hσ hP).2 ha) ((w473788.v294081.v753664.w660725 hσ hQ).2 hb)
      hP hQ
    simp only [M, map_sub, map_mul, aeval_map_algebraMap]
    by_cases hz : ∀ l, aeval (Sum.elim a b) (law j l) = 0
    · rw [hz i, hz w737203]
      ring
    by_cases hz' : ∀ l, aeval (Sum.elim a b) (law j' l) = 0
    · rw [hz' i, hz' w737203]
      ring
    push Not at hz hz'
    obtain ⟨l1, w239942⟩ := hz
    obtain ⟨w079641, w667311⟩ := hz'
    obtain ⟨u, -, hu⟩ := w473788.v294081.v753664.w317189 (hs j l1 w239942) (hs j' w079641 w667311)
    have h1 := congrFun hu i
    have h2 := congrFun hu w737203
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    ring
  have hd := w775332 S hM hx0 hx D
  simp only [M, map_sub, Finset.sum_sub_distrib, sub_mul] at hd
  rw [w950893, w950893] at hd
  rw [w883509, w883509, w667076 S hσ w512847 hL he he₀ hx0 hx j i,
    w667076 S hσ w512847 hL he he₀ hx0 hx j' i]
  rw [w667076 S hσ w512847 hL he he₀ hx0 hx j i, w667076 S hσ w512847 hL he he₀ hx0 hx j' i] at hd
  linear_combination (aeval x (v930599 (law j w737203)) * aeval x (v930599 (law j' w737203))) * hd

end w387988.w430892.w142503
