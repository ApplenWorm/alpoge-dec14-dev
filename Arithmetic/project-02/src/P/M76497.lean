module
public import P.M53349
public import P.M04989
public import P.M80894
public import P.M56825
public import P.M01087
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace w387988.w430892.w056450
open NumberField Height Module MvPolynomial

def w982162 (r d : ℕ) : Type := {e : Fin (r + 1) → Fin (d + 1) // ∑ l, (e l : ℕ) = d}

instance (r d : ℕ) : Fintype (w982162 r d) := by unfold w982162; infer_instance

def w982162.v896921 {r d : ℕ} (e : w982162 r d) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (e.1 l : ℕ)

theorem w971461 (r d : ℕ) : Fintype.card (w982162 r d) ≤ (d + 1) ^ (r + 1) := by
  unfold w982162
  exact (Fintype.card_subtype_le _).trans (by simp)

def w377981 {F : Type} [Field F] {r d : ℕ} (w : w982162 r d → F) : MvPolynomial (Fin (r + 1)) F :=
  ∑ e, monomial e.v896921 (w e)

section w655914
variable {F : Type} [Field F] {r d : ℕ}

theorem w782574 {E : Type} [Field E] [Algebra F E] (w : w982162 r d → F) (x : Fin (r + 1) → E) :
    aeval x (w377981 w) = ∑ e, algebraMap F E (w e) * ∏ l, x l ^ (e.1 l : ℕ) := by
  simp only [w377981, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem w982162.w338247 (e : w982162 r d) : e.v896921.degree = d := by
  show ∑ i ∈ e.v896921.support, e.v896921 i = d
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  exact e.2

theorem w982162.v782885 : Function.Injective (w982162.v896921 (r := r) (d := d)) := by
  intro e e' h
  apply Subtype.ext
  funext l
  apply Fin.ext
  have := congrArg (fun f => f l) h
  simpa [w982162.v896921] using this

theorem w073466 (w : w982162 r d → F) : (w377981 w).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.w338247

theorem w950488 [NumberField F] (w : w982162 r d → F) :
    ∑ α ∈ (w377981 w).support, logHeight₁ ((w377981 w).coeff α) ≤ ∑ e, logHeight₁ (w e) := by
  classical
  have hnn : ∀ x : F, 0 ≤ logHeight₁ x := fun x => by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_nonneg _
  have hinj := w982162.v782885 (r := r) (d := d)
  have hcoeff : ∀ e, (w377981 w).coeff e.v896921 = w e := by
    intro e
    simp only [w377981, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e (fun e' _ w681963 => if_neg (fun h => w681963 (hinj h))) (by simp)]
    simp
  have hsupp : (w377981 w).support ⊆ Finset.univ.image (w982162.v896921 (r := r) (d := d)) := by
    intro α hα
    by_contra hn
    apply (mem_support_iff.1 hα)
    simp only [w377981, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun e _ => if_neg fun h => hn (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
  calc ∑ α ∈ (w377981 w).support, logHeight₁ ((w377981 w).coeff α)
      ≤ ∑ α ∈ Finset.univ.image (w982162.v896921 (r := r) (d := d)),
          logHeight₁ ((w377981 w).coeff α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => hnn _
    _ = ∑ e, logHeight₁ (w e) := by
        rw [Finset.sum_image fun e _ e' _ h => hinj h]
        simp_rw [hcoeff]

end w655914


theorem w567894 {K : Type} [Field K] {r : ℕ} (d : ℕ) (p : MvPolynomial (Fin (r + 1)) K) :
    homogeneousComponent d p = w377981 fun e : w982162 r d => p.coeff e.v896921 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  simp only [w377981, coeff_sum, coeff_monomial]
  split_ifs with hm
  · have hle : ∀ l, m l ≤ d := fun l => by
      rw [← hm]
      exact Finsupp.le_degree l m
    let e : w982162 r d := ⟨fun l => ⟨m l, Nat.lt_succ_of_le (hle l)⟩, by
      show ∑ l, m l = d
      rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
      exact hm⟩
    have he : e.v896921 = m := by
      ext l
      rfl
    rw [Finset.sum_eq_single e (fun e' _ w681963 => if_neg fun h =>
      w681963 (w982162.v782885 (h.trans he.symm))) (by simp), if_pos he, he]
  · refine (Finset.sum_eq_zero fun e _ => if_neg fun h => hm ?_).symm
    rw [← h]
    exact e.w338247

theorem w960433 {K E : Type} [Field K] [Field E] {r : ℕ} (f : K →+* E) (d : ℕ)
    (p : MvPolynomial (Fin (r + 1)) K) : homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem w699921 {K M N α γ : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (φ : M →ₗ[K] N) {u : γ → M} {v : α → M}
    (h : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    (∀ c, φ (u c) = 0) ↔ ∀ a, φ (v a) = 0 := by
  have key : ∀ {β : Type} (x : β → M),
      (∀ c, φ (x c) = 0) ↔ Submodule.span K (Set.range x) ≤ LinearMap.ker φ :=
    fun x => by
      rw [Submodule.span_le, Set.range_subset_iff]
      rfl
  rw [key, key, h]

def w380021 (K : Type) [Field K] (r d : ℕ) :
    (w982162 r d → K) →ₗ[K] MvPolynomial (Fin (r + 1)) K :=
  ∑ e, (monomial e.v896921).comp (LinearMap.proj e)

theorem w182620 {K : Type} [Field K] {r d : ℕ} (u : w982162 r d → K) :
    w380021 K r d u = w377981 u := by
  simp [w380021, w377981]

theorem w085509 {F F' K ι : Type} [Field F] [Field F'] [NumberField F'] [Field K] [NumberField K]
    [Algebra F F'] [Algebra F K] [Finite ι] (τ : F' →ₐ[F] K) (x : ι → F') :
    logHeight (fun i => τ (x i)) * finrank F F' = finrank F K * logHeight x := by
  letI : Algebra F' K := τ.toRingHom.toAlgebra
  haveI : IsScalarTower F F' K := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  have h1 : logHeight (fun i => algebraMap F' K (x i)) = finrank F' K * logHeight x := w469177 x
  have h2 := Module.finrank_mul_finrank F F' K
  change logHeight (fun i => algebraMap F' K (x i)) * _ = _
  rw [h1, ← h2]
  push_cast
  ring

variable {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {ι' : Type} [Fintype ι'] {n : ℕ}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}

theorem w078815 {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (w611074 : w439130.V.w618655.v992012 g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : ∀ i, v686540 g θ (σ i))
    (w451795 : ∀ j l, ∃ q, w439130.V.w618655.v992012 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l)
    (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
    [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
    (y : Fin (r + 1) → F') (b : Fin (r + 1)) (hb : y b = 1) (d : ℕ) :
    ∃ (s : ℕ) (w : Fin s → w982162 r d → F), s ≤ Fintype.card (w982162 r d) ∧
      (∀ x : Fin (r + 1) → E, (∀ i, ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) = 0) ↔
        ∀ (f : F' →ₐ[F] E) i j,
          aeval x (homogeneousComponent d (w767410 (σ i) (law j) fun l => f (y l))) = 0) ∧
      ∀ i e, logHeight₁ (w i e) ≤
        s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F := by
  classical
  letI : Algebra k F' := ((algebraMap F F').comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K : IntermediateField F E := IntermediateField.normalClosure F F' E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI : FiniteDimensional ℚ K := Module.Finite.trans F K
  haveI : NumberField K := ⟨⟩
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F E, IsScalarTower.algebraMap_apply k F K]
    rfl
  have hτ : ∀ f : F' →ₐ[F] E, ∃ τ : F' →ₐ[F] K, ∀ a, algebraMap K E (τ a) = f a := fun f =>
    ⟨f.codRestrict K.toSubalgebra (fun a => AlgHom.fieldRange_le_normalClosure f ⟨a, rfl⟩), fun a => rfl⟩
  let v : (F' →ₐ[F] K) × ι' × Fin n → w982162 r d → K :=
    fun a e => (w767410 (σ a.2.1) (law a.2.2) fun l => a.1 (y l)).coeff e.v896921
  have w573381 : ∀ (τ : F' →ₐ[F] K) i j e,
      v (τ, i, j) e = τ ((w767410 (σ i) (law j) y).coeff e.v896921) := by
    intro τ i j e
    have := congrArg (fun q => q.coeff e.v896921) (w296548 (τ.restrictScalars k) (σ i) (law j) y)
    rw [coeff_map] at this
    exact this.symm
  have w362117 : ∀ (s : K ≃ₐ[F] K) a, ∃ a', ∀ e, s (v a e) = v a' e := by
    rintro s ⟨τ, i, j⟩
    refine ⟨((s : K →ₐ[F] K).comp τ, i, j), fun e => ?_⟩
    rw [w573381, w573381]
    rfl
  set H' : ℝ := (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ F' with w837062
  have hD' : (0 : ℝ) < finrank F F' := by exact_mod_cast Module.finrank_pos
  have w730030 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hh : ∀ a, logHeight (v a) ≤ finrank F K * H' / finrank F F' := by
    rintro ⟨τ, i, j⟩
    have w908846 := w946067 hμ w611074 hθ (hσ i) (w451795 j) y b hb
      (fun e : w982162 r d => e.v896921)
    have heq := w085509 τ
      (fun e : w982162 r d => (w767410 (σ i) (law j) y).coeff e.v896921)
    have w990265 : v (τ, i, j) = fun e => τ ((w767410 (σ i) (law j) y).coeff e.v896921) := funext (w573381 τ i j)
    rw [w990265, le_div_iff₀ hD', heq]
    exact mul_le_mul_of_nonneg_left w908846 (Nat.cast_nonneg _)
  obtain ⟨s, w, hs, w477261, hw⟩ := w869896 (F := F) (L := K) v w362117 _ hh
  refine ⟨s, w, hs, fun x => ?_, fun i e => ?_⟩
  · let φ : (w982162 r d → K) →ₗ[K] E := (aeval x).toLinearMap.comp (w380021 K r d)
    have hφ : ∀ u, φ u = aeval x (w377981 u) := fun u => by
      simp [φ, w182620]
    have w107972 : ∀ (τ : F' →ₐ[F] K) i j, φ (v (τ, i, j)) =
        aeval x (homogeneousComponent d (w767410 (σ i) (law j) fun l => algebraMap K E (τ (y l)))) := by
      intro τ i j
      have hm := w296548 (IsScalarTower.toAlgHom k K E) (σ i) (law j) (fun l => τ (y l))
      simp only [IsScalarTower.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at hm
      rw [hφ, ← hm, w960433, aeval_map_algebraMap, w567894]
    have hleft : ∀ i, φ (fun e => algebraMap F K (w i e)) =
        ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) := fun i => by
      rw [hφ, w782574]
      simp only [← IsScalarTower.algebraMap_apply]
    simp_rw [← hleft]
    rw [w699921 φ w477261]
    constructor
    · intro h f i j
      obtain ⟨τ, w475834⟩ := hτ f
      have := h (τ, i, j)
      rw [w107972] at this
      simpa only [w475834] using this
    · rintro h ⟨τ, i, j⟩
      rw [w107972]
      exact h ((IsScalarTower.toAlgHom F K E).comp τ) i j
  · have w375737 : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
    have w257270 : (finrank ℚ F' : ℝ) = finrank ℚ F * finrank F F' := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F F').symm
    have e1 : (s : ℝ) * (finrank F K * H' / finrank F F') + (s : ℝ) ^ 2 * finrank ℚ K =
        finrank F K * (s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F) := by
      rw [w375737, w837062, w257270]
      field_simp
    exact le_of_mul_le_mul_left ((hw i e).trans_eq e1) w730030

end w387988.w430892.w056450
