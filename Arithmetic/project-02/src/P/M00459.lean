module
public import P.M37235

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734

open Matrix

private theorem w079188 {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem w228330 {E Ω N : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (w297300 : Fin m → N) (w654133 : ∀ t, e t ∈ V)
    (w477261 : ∀ v ∈ V, v = ∑ t, v (w297300 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (w011407 : ∀ t i, s (e t i) ∈ R)
    (w398641 : ∀ t i, φ ⟨s (e t i), w011407 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) :
    ∃ c : Fin m → E, (fun i => σ (φ ⟨e t i, heR t i⟩)) =
      A.map (algebraMap ℚ E) *ᵥ ∑ t', c t' • fun i => φ ⟨e t' i, heR t' i⟩ := by
  have w197592 : (A⁻¹).map (algebraMap ℚ Ω) * A.map (algebraMap ℚ Ω) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨u, huV, w905690⟩ := hV (e t) (w654133 t)
  have hu : u = (A⁻¹).map (algebraMap ℚ Ω) *ᵥ fun i => s (e t i) := by
    rw [w905690, Matrix.mulVec_mulVec, w197592, Matrix.one_mulVec]
  set w036286 : N → R := (A⁻¹).map (algebraMap ℚ R) *ᵥ fun q => ⟨s (e t q), w011407 t q⟩
  have w860678 : ∀ p, (w036286 p : Ω) = u p := by
    intro p
    rw [hu]
    exact congrFun (w079188 (R.val : R →+* Ω) A⁻¹ fun q => ⟨s (e t q), w011407 t q⟩) p
  set xR : N → R := ∑ t', w036286 (w297300 t') • fun i => (⟨e t' i, heR t' i⟩ : R) with w653132
  have hx : (fun p => (R.val : R →+* Ω) (xR p)) = u := by
    rw [w477261 u huV]
    funext p
    simp only [w653132, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [← w860678]; rfl
  have w278645 : ∀ i, (⟨s (e t i), w011407 t i⟩ : R) = (A.map (algebraMap ℚ R) *ᵥ xR) i := by
    intro i
    apply Subtype.ext
    have h := congrFun (w079188 (R.val : R →+* Ω) A xR) i
    rw [hx, ← w905690] at h
    exact h.symm
  refine ⟨fun t' => φ (w036286 (w297300 t')), ?_⟩
  funext i
  rw [← w398641, w278645 i]
  have h := congrFun (w079188 (φ : R →+* E) A xR) i
  refine h.trans (congrArg (fun w => (A.map (algebraMap ℚ E) *ᵥ w) i) ?_)
  funext p
  simp only [w653132, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  rfl

theorem w883700 {G : ℕ → ℕ} (w147258 : w180140 G) {E Ω N : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E) (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (σ ^ j) a = a)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (w297300 : Fin m → N) (w654133 : ∀ t, e t ∈ V)
    (w755944 : ∀ t t', e t (w297300 t') = if t = t' then 1 else 0) (w477261 : ∀ v ∈ V, v = ∑ t, v (w297300 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (w011407 : ∀ t i, s (e t i) ∈ R)
    (w398641 : ∀ t i, φ ⟨s (e t i), w011407 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) (i : N) :
    (σ ^ (G (Fintype.card N)).factorial) (φ ⟨e t i, heR t i⟩) = φ ⟨e t i, heR t i⟩ := by
  set f : Fin m → N → E := fun t i => φ ⟨e t i, heR t i⟩ with w059655
  choose c hc using w228330 σ s A hA V hV R φ e w297300 w654133 w477261 heR w011407 w398641
  have hT : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
      (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
    intro v w573381
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp w573381
    refine ⟨∑ k, σ (a k) • ∑ l, c k l • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
    rw [Matrix.mulVec_sum]
    funext p
    simp only [Matrix.mulVec_smul, ← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, w059655]
  have w513829 := w147258 E σ hσ N A hA _ hT (f t) (Submodule.subset_span (Set.mem_range_self t))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp w513829
  have w653209 : ∀ k l, f k (w297300 l) = if k = l then 1 else 0 := by
    intro k l
    have h : (⟨e k (w297300 l), heR k (w297300 l)⟩ : R) = if k = l then 1 else 0 := by
      apply Subtype.ext
      change e k (w297300 l) = _
      rw [w755944 k l]
      split_ifs <;> rfl
    simp only [w059655, h]
    split_ifs <;> simp
  have hdl : ∀ l, d l = if t = l then 1 else 0 := by
    intro l
    have h := congrFun hd (w297300 l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w653209, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    split_ifs <;> simp
  have h := congrFun hd i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdl, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h.symm

end w387988.w430892.w642734
