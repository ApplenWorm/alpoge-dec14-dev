module
public import P.M11172
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w515944.v249888
open NumberField Height Module MvPolynomial w439130.V w439130.V.w618655

private theorem w814784 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w560194 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem w900371 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← w560194 (support_sub σ P Q),
    ← w560194 (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← w560194 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem w370511 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem w094590 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (w900371 _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [w370511 (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem w353551 {σ : Type} (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private theorem w722959 {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : v992012 g P) : w854558 (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, w353551 P, w094590 hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) (a : τ) : w854558 1 y (y a) := by
  have w713276 : (X none - X (some a) : MvPolynomial (Option τ) ℤ) ≠ 0 := sub_ne_zero.mpr fun h => by
    have := X_injective (R := ℤ) h
    simp at this
  have hb : v992012 1 (X none - X (some a) : MvPolynomial (Option τ) ℤ) := by
    refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le), ?_⟩
    refine (w900371 _ _).trans ?_
    simp [support_X, coeff_X]
  refine ⟨_, w713276, hb, ?_⟩
  simp

private theorem w670129 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : v992012 g R) : w596923 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ σ g g 0 0
  exact h R hR

private theorem w760550 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem w847821 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem w597597 {ι K F : Type} [Field K] [Field F] (z : v294081 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, v294081.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [v294081.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [v294081.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

theorem w688194 {G : ℕ → ℕ} (hR : w805659.w210951 G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {v : τ → K} (w573381 : AlgebraicIndependent ℚ v) {m m' : ℕ} (hm : m + 1 ≤ m') {x : K}
    (hx : w854558 m v x) {F : Type} [Field F] [NumberField F] (z : v294081 K F) (hz : w451606 m' v z) :
    logHeight₁ (z.val x) ≤ G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by
  classical
  obtain ⟨H, w152520, w954584, w708344⟩ := hx
  have w057364 : ∀ a, v a ∈ z.A := fun a =>
    (hz (v a) (let ⟨P, hP0, hPb, w403388⟩ := w354289 v a; ⟨P, hP0, w814784 (by omega) hPb, w403388⟩)).1
  have hxA : x ∈ z.A := (hz x ⟨H, w152520, w814784 (by omega) w954584, w708344⟩).1
  have hRb : w596923 m (optionEquivLeft ℤ τ H) := w670129 w954584
  have w221876 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    w152520 ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  have hq : (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr w221876
  have hc : aeval v (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := w847821 w573381 hq
  have w970366 : w854558 m' v (aeval v (optionEquivLeft ℤ τ H).leadingCoeff) :=
    let ⟨P, hP0, hPb, w403388⟩ := w722959 v (hRb.2 (optionEquivLeft ℤ τ H).natDegree)
    ⟨P, hP0, w814784 hm hPb, w403388⟩
  have hcz := (hz _ w970366).2 hc
  rw [(w597597 z v w057364 _).2] at hcz
  have hw : ∀ o, (fun o : Option τ => o.elim x v) o ∈ z.A := fun o => by cases o <;> simp [hxA, w057364]
  have w878389 := (w597597 z _ hw H).2
  rw [w708344, v767216] at w878389
  have hcomp : (z.val ∘ fun o : Option τ => o.elim x v) = fun o => o.elim (z.val x) (z.val ∘ v) := by
    funext o
    cases o <;> rfl
  rw [hcomp, w760550] at w878389
  have key := hR m F τ (z.val ∘ v) (z.val x) _ hRb ⟨_, hcz⟩ w878389.symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have e : ∀ y : F, w351061.ht y = logHeight₁ y / finrank ℚ F := fun y => rfl
  simp only [e, Function.comp_apply, ← Finset.sum_div] at key
  rw [div_le_iff₀ hF] at key
  calc logHeight₁ (z.val x) ≤ G m * (1 + (∑ a, logHeight₁ (z.val (v a))) / finrank ℚ F) * finrank ℚ F := key
    _ = G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by field_simp

end w387988.w430892.w515944.v249888
