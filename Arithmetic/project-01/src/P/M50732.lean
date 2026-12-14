import Mathlib

namespace w595962

open MvPolynomial

section w286904

variable {σ R : Type} [CommRing R] [Algebra ℂ R]

private theorem w478020 {S : Type} [CommRing S] (s : Finset σ) (f : σ → Polynomial S) (n : σ → ℕ)
    (h : ∀ i, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add (h i) ih.1),
      by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (h i) ih.1, ih.2]⟩

private theorem w620856 (z : σ → ℂ) (m : σ →₀ ℕ) (c : ℂ) (n : ℕ) :
    eval z (homogeneousComponent n (monomial m c)) =
      if n = m.degree then c * ∏ i ∈ m.support, z i ^ m i else 0 := by
  rw [homogeneousComponent_of_mem (n := m.degree) (isHomogeneous_monomial c rfl)]
  split_ifs
  · rw [eval_monomial]; rfl
  · simp

private theorem w480768 (a : σ → R) (z : σ → ℂ) (P : MvPolynomial σ ℂ) {d : ℕ} (hd : P.totalDegree ≤ d) :
    (aeval (fun i => Polynomial.C (a i) + Polynomial.C (algebraMap ℂ R (z i)) * Polynomial.X) P).natDegree ≤ d ∧
      (aeval (fun i => Polynomial.C (a i) + Polynomial.C (algebraMap ℂ R (z i)) * Polynomial.X) P).coeff d =
        algebraMap ℂ R (eval z (homogeneousComponent d P)) := by
  set g : σ → Polynomial R :=
    fun i => Polynomial.C (a i) + Polynomial.C (algebraMap ℂ R (z i)) * Polynomial.X with hg
  have one : ∀ i, (g i).natDegree ≤ 1 := fun i =>
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  have top : ∀ i, (g i).coeff 1 = algebraMap ℂ R (z i) := fun i => by
    simp [hg, Polynomial.coeff_C]
  have mono : ∀ m ∈ P.support, (aeval g (monomial m (P.coeff m))).natDegree ≤ d ∧
      (aeval g (monomial m (P.coeff m))).coeff d =
        algebraMap ℂ R (eval z (homogeneousComponent d (monomial m (P.coeff m)))) := by
    intro m hm
    have le : m.degree ≤ d := (le_totalDegree hm).trans hd
    obtain ⟨h1, h2⟩ := w478020 m.support (fun i => g i ^ m i) (fun i => m i)
      fun i => by simpa using Polynomial.natDegree_pow_le_of_le (m i) (one i)
    have h3 : ∀ i, (g i ^ m i).coeff (m i) = algebraMap ℂ R (z i) ^ m i := fun i => by
      simpa [top] using Polynomial.coeff_pow_of_natDegree_le (m := m i) (one i)
    have deg : m.degree = ∑ i ∈ m.support, m i := rfl
    rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_apply, w620856,
      Polynomial.coeff_C_mul]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (h1.trans (deg ▸ le)), ?_⟩
    split_ifs with h
    · rw [h, deg, h2]
      simp [h3]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h1.trans_lt (deg ▸ lt_of_le_of_ne le (Ne.symm h)))]
      simp
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
  exact ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (mono m hm).1,
    Finset.sum_congr rfl fun m hm => (mono m hm).2⟩

private theorem w725050 (x : σ → R) (t : R) (z : σ → ℂ) {P : MvPolynomial σ ℂ} {d : ℕ}
    (hd : P.totalDegree ≤ d) (zero : aeval x P = 0) (ne : eval z (homogeneousComponent d P) ≠ 0) :
    IsIntegral (Algebra.adjoin ℂ (Set.range fun i => x i - z i • t)) t := by
  set S := Algebra.adjoin ℂ (Set.range fun i => x i - z i • t)
  let a : σ → S := fun i => ⟨x i - z i • t, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain ⟨h1, h2⟩ := w480768 a z P hd
  set F := aeval (fun i => Polynomial.C (a i) + Polynomial.C (algebraMap ℂ S (z i)) * Polynomial.X) P with hF
  have root : Polynomial.aeval t F = 0 := by
    rw [← zero, hF]
    refine AlgHom.congr_fun (φ₁ := ((Polynomial.aeval t).restrictScalars ℂ).comp (aeval _)) (φ₂ := aeval x) ?_ P
    ext i
    simp [a, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  refine ⟨Polynomial.C (algebraMap ℂ S (eval z (homogeneousComponent d P))⁻¹) * F,
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one d ((Polynomial.natDegree_C_mul_le _ _).trans h1) ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, h2, ← map_mul, inv_mul_cancel₀ ne, map_one]
  · rw [← Polynomial.aeval_def, map_mul, root, mul_zero]

private theorem w707222 {B : Type} [CommRing B] [Algebra ℂ B] [Algebra B R] [IsScalarTower ℂ B R]
    {s : Set R} (hs : ∀ x ∈ s, IsIntegral B x) {t : R} (ht : IsIntegral (Algebra.adjoin ℂ s) t) :
    IsIntegral B t := by
  have le : Algebra.adjoin ℂ s ≤ (integralClosure B R).restrictScalars ℂ := Algebra.adjoin_le hs
  refine isIntegral_trans (A := integralClosure B R) t ?_
  exact IsIntegral.map_of_comp_eq (T := integralClosure B R) (Subalgebra.inclusion le).toRingHom
    (RingHom.id R) rfl ht

private theorem w998907 {P : MvPolynomial σ ℂ} (h : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨m, hm, eq⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 h)
    fun m => m.sum fun _ e => e
  rw [← support_nonempty, support_homogeneousComponent]
  exact ⟨m, Finset.mem_filter.2 ⟨hm, eq.symm⟩⟩

private theorem w500480 (v : σ → ℂ) (Q : MvPolynomial σ ℂ) (n : ℕ) :
    (aeval (fun i => Polynomial.C (v i) * Polynomial.X) Q).coeff n = eval v (homogeneousComponent n Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    have deg : m.degree = ∑ i ∈ m.support, m i := rfl
    rw [w620856, aeval_monomial, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow, ← map_prod,
      Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, deg]
    split_ifs <;> simp
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]

private theorem w119673 (v : σ → ℂ) (Q : MvPolynomial σ ℂ) (c : ℂ) :
    (aeval (fun i => Polynomial.C (v i) * Polynomial.X) Q).eval c = eval (c • v) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, aeval_X, eval_X, Polynomial.eval_C, Polynomial.eval_X,
      Pi.smul_apply, smul_eq_mul, mul_comm c]

private theorem w424670 {v : σ → ℂ} {Q : MvPolynomial σ ℂ} {F : Polynomial ℂ}
    (h : ∀ c : ℂ, eval (c • v) Q = F.eval c) (n : ℕ) : eval v (homogeneousComponent n Q) = F.coeff n := by
  rw [← w500480, Polynomial.funext (q := F) fun c => (w119673 v Q c).trans (h c)]

private theorem w310208 {Q : MvPolynomial σ ℂ} {n : ℕ} (h : Q.IsHomogeneous n) (v : σ → ℂ) (c : ℂ) :
    eval (c • v) Q = c ^ n * eval v Q := by
  have : aeval (fun i => Polynomial.C (v i) * Polynomial.X) Q = Polynomial.monomial n (eval v Q) := by
    ext k
    rw [w500480, homogeneousComponent_of_mem (n := n) h, Polynomial.coeff_monomial]
    by_cases e : k = n
    · simp [e]
    · simp [e, Ne.symm e]
  rw [← w119673, this, Polynomial.eval_monomial, mul_comm]

private theorem w581460 [IsDomain R] {w : σ → R} (hw : AlgebraicIndependent ℂ w) {t : R}
    (ht : IsIntegral (Algebra.adjoin ℂ (Set.range w)) t) {Q : MvPolynomial (Option σ) ℂ} (ne : Q ≠ 0) {r : ℕ}
    (deg : Q.totalDegree ≤ r) (zero : aeval (fun o => o.elim t w) Q = 0) :
    ∃ G : Polynomial (MvPolynomial σ ℂ), G.Monic ∧ G.natDegree ≤ r ∧
      G.eval₂ (aeval w : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom t = 0 := by
  let : Algebra (MvPolynomial σ ℂ) R := (aeval w : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom.toAlgebra
  have eq : ∀ b, algebraMap (MvPolynomial σ ℂ) R b = aeval w b := fun _ => rfl
  have : IsScalarTower ℂ (MvPolynomial σ ℂ) R := IsScalarTower.of_algebraMap_eq fun c => by simp [eq]
  have : FaithfulSMul (MvPolynomial σ ℂ) R := (faithfulSMul_iff_algebraMap_injective _ _).2 hw
  have int : IsIntegral (MvPolynomial σ ℂ) t := by
    refine w707222 ?_ ht
    rintro _ ⟨j, rfl⟩
    have := isIntegral_algebraMap (R := MvPolynomial σ ℂ) (A := R) (x := X j)
    rwa [eq, aeval_X] at this
  have root : Polynomial.aeval t (optionEquivLeft ℂ σ Q) = 0 := by
    rw [← zero]
    refine AlgHom.congr_fun (φ₁ := ((Polynomial.aeval t).restrictScalars ℂ).comp (optionEquivLeft ℂ σ).toAlgHom)
      (φ₂ := aeval fun o => o.elim t w) ?_ Q
    ext o
    cases o <;> simp [eq]
  refine ⟨minpoly _ t, minpoly.monic int, ?_, minpoly.aeval _ t⟩
  refine (Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd int root) (by simpa using ne)).trans ?_
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree _ _).trans deg

private theorem w747149 [IsDomain R] [Fintype σ] {m : ℕ} {w : Fin m → R}
    (hw : ∀ x : R, IsIntegral (Algebra.adjoin ℂ (Set.range w)) x) {v : σ → R} (w573381 : AlgebraicIndependent ℂ v) :
    Fintype.card σ ≤ m := by
  have : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range w)) R := ⟨hw⟩
  have := w573381.cardinalMk_le_trdeg.trans
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w)).trans Cardinal.mk_range_le)
  simpa using this

private theorem w081945 {κ : Type} (l : κ → MvPolynomial σ ℂ)
    (h : ∀ k, (l k).IsHomogeneous 1) : ∃ L : (σ → ℂ) →ₗ[ℂ] (κ → ℂ), ∀ v k, L v k = eval v (l k) := by
  have one : ∀ k, ∃ f : (σ → ℂ) →ₗ[ℂ] ℂ, ∀ v, f v = eval v (l k) := by
    intro k
    have mem : l k ∈ Submodule.span ℂ (Set.range (X : σ → MvPolynomial σ ℂ)) :=
      homogeneousSubmodule_one_eq_span_X (σ := σ) (R := ℂ) ▸ h k
    generalize l k = x at mem
    induction mem using Submodule.span_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact ⟨LinearMap.proj i, fun v => by simp⟩
    | zero => exact ⟨0, fun v => by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨f, hf⟩ := hx
      obtain ⟨g, hg⟩ := hy
      exact ⟨f + g, fun v => by simp [hf, hg]⟩
    | smul c _ _ hx =>
      obtain ⟨f, hf⟩ := hx
      exact ⟨c • f, fun v => by simp [hf]⟩
  choose f hf using one
  exact ⟨LinearMap.pi f, fun v k => hf k v⟩

end w286904

variable {A ι τ : Type} [Fintype ι] [Fintype τ] {p : A → ι → ℂ} {r : ℕ}

theorem w401794 {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R] (n : ℕ) (u : Fin n → R) :
    ∃ (m : ℕ) (w : Fin m → R), (∀ j, w j ∈ Submodule.span ℂ (Set.range u)) ∧
      AlgebraicIndependent ℂ w ∧ ∀ i, IsIntegral (Algebra.adjoin ℂ (Set.range w)) (u i) := by
  induction n with
  | zero => exact ⟨0, u, fun j => j.elim0, algebraicIndependent_empty_type, fun i => i.elim0⟩
  | succ n ih =>
    by_cases h : AlgebraicIndependent ℂ u
    · exact ⟨n + 1, u, fun j => Submodule.subset_span ⟨j, rfl⟩, h, fun i =>
        isIntegral_algebraMap (x := (⟨u i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range u)))⟩
    rw [algebraicIndependent_iff] at h
    push Not at h
    obtain ⟨P, zero, ne⟩ := h
    obtain ⟨z, hz⟩ : ∃ z : Fin (n + 1) → ℂ, eval z (X 0 * homogeneousComponent P.totalDegree P) ≠ 0 := by
      by_contra all
      push Not at all
      exact mul_ne_zero (X_ne_zero 0) (w998907 ne)
        (MvPolynomial.funext fun z => by rw [all z, map_zero])
    rw [map_mul, eval_X, mul_ne_zero_iff] at hz
    set t := (z 0)⁻¹ • u 0 with ht
    obtain ⟨m, w, span, free, int⟩ := ih fun i => u i.succ - z i.succ • t
    have all : ∀ x ∈ Set.range fun i => u i - z i • t, IsIntegral (Algebra.adjoin ℂ (Set.range w)) x := by
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ int i
      simp only [ht, smul_smul, mul_inv_cancel₀ hz.1, one_smul, sub_self]
      exact isIntegral_zero
    have w128793 := w707222 all (w725050 u t z le_rfl zero hz.2)
    refine ⟨m, w, fun j => Submodule.span_le.2 ?_ (span j), free, fun i => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
    · have := (all _ ⟨i, rfl⟩).add (w128793.smul (algebraMap ℂ (Algebra.adjoin ℂ (Set.range w)) (z i)))
      simpa using this

theorem w810094 (a₀ : A)
    (prime : ∀ Q Q' : MvPolynomial ι ℂ, (∀ a (c : ℂ), eval (c • p a) (Q * Q') = 0) →
      (∀ a (c : ℂ), eval (c • p a) Q = 0) ∨ ∀ a (c : ℂ), eval (c • p a) Q' = 0)
    {e : τ → ι} (free : ∀ (Q : MvPolynomial τ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ e) Q = 0) → Q = 0)
    (dependent : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ Q : MvPolynomial (Option τ) ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧
      ∀ a, eval (L (p a)) Q = 0)
    {y : ι → ℂ} {P : MvPolynomial ι ℂ} {d : ℕ} (hP : P.IsHomogeneous d) (zero : ∀ a, eval (p a) P = 0)
    (ne : eval y P ≠ 0) : ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous r ∧ (∀ a, eval (p a) Q = 0) ∧ eval y Q ≠ 0 := by
  classical
  let I : Ideal (MvPolynomial ι ℂ) := ⨅ (a : A) (c : ℂ), RingHom.ker (eval (c • p a))
  have mem : ∀ Q, Q ∈ I ↔ ∀ a (c : ℂ), eval (c • p a) Q = 0 := fun Q => by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  have : I.IsPrime := ⟨fun h => one_ne_zero ((map_one _).symm.trans ((mem 1).1 (h ▸ Submodule.mem_top) a₀ 1)),
    fun h => by simpa only [mem] using prime _ _ ((mem _).1 h)⟩
  let π := Ideal.Quotient.mkₐ ℂ I
  have ker : ∀ Q, π Q = 0 ↔ ∀ a (c : ℂ), eval (c • p a) Q = 0 := fun Q =>
    Ideal.Quotient.eq_zero_iff_mem.trans (mem Q)
  have form : ∀ {Q n}, Q.IsHomogeneous n → (∀ a, eval (p a) Q = 0) → π Q = 0 := fun h h0 =>
    (ker _).2 fun a c => by rw [w310208 h, h0, mul_zero]
  have comp : ∀ {κ : Type} (l : κ → MvPolynomial ι ℂ) Q, aeval (fun k => π (l k)) Q = π (aeval l Q) :=
    fun l Q => (AlgHom.congr_fun (comp_aeval l π) Q).symm
  have value : ∀ {κ : Type} (l : κ → MvPolynomial ι ℂ) Q v,
      eval v (aeval l Q) = eval (fun k => eval v (l k)) Q :=
    fun l Q v => AlgHom.congr_fun (comp_aeval l (aeval v)) Q
  obtain ⟨i₀, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra all
    push Not at all
    have : y = (0 : ℂ) • p a₀ := funext fun i => by simp [all]
    rw [this, w310208 hP, zero, mul_zero] at ne
    exact ne rfl
  let T : MvPolynomial ι ℂ := (y i₀)⁻¹ • X i₀
  have hT : T.IsHomogeneous 1 := (homogeneousSubmodule ι ℂ 1).smul_mem _ (isHomogeneous_X ℂ i₀)
  have w915658 : eval y T = 1 := by simp [T, hi]
  have base : IsIntegral (Algebra.adjoin ℂ (Set.range fun i => π (X i) - y i • π T)) (π T) :=
    w725050 _ _ y hP.totalDegree_le (by rw [comp, aeval_X_left_apply]; exact form hP zero)
      (by rwa [homogeneousComponent_eq_self hP])
  obtain ⟨m, w, span, ind, int⟩ := w401794 (Fintype.card ι)
    fun k => π (X ((Fintype.equivFin ι).symm k)) - y ((Fintype.equivFin ι).symm k) • π T
  have w767493 : ∀ i, IsIntegral (Algebra.adjoin ℂ (Set.range w)) (π (X i) - y i • π T) := fun i => by
    simpa using int (Fintype.equivFin ι i)
  have w908524 : IsIntegral (Algebra.adjoin ℂ (Set.range w)) (π T) :=
    w707222 (by rintro _ ⟨i, rfl⟩; exact w767493 i) base
  have w279167 : ∀ x : MvPolynomial ι ℂ ⧸ I, IsIntegral (Algebra.adjoin ℂ (Set.range w)) x := by
    intro x
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
    induction Q using MvPolynomial.induction_on with
    | C c =>
      exact isIntegral_algebraMap (x := algebraMap ℂ (Algebra.adjoin ℂ (Set.range w)) c)
    | add Q Q' h h' => rw [map_add]; exact IsIntegral.add h h'
    | mul_X Q i h =>
      rw [map_mul]
      refine IsIntegral.mul h ?_
      have := (w767493 i).add (w908524.smul (algebraMap ℂ (Algebra.adjoin ℂ (Set.range w)) (y i)))
      rwa [algebraMap_smul, sub_add_cancel] at this
  have lift : ∀ j, ∃ W : MvPolynomial ι ℂ, W.IsHomogeneous 1 ∧ eval y W = 0 ∧ π W = w j := by
    intro j
    have hj := span j
    generalize w j = x at hj
    induction hj using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨X ((Fintype.equivFin ι).symm k) - y ((Fintype.equivFin ι).symm k) • T,
        (isHomogeneous_X ℂ _).sub ((homogeneousSubmodule ι ℂ 1).smul_mem _ hT),
        by rw [map_sub, smul_eval, w915658, eval_X, mul_one, sub_self], by rw [map_sub, map_smul]⟩
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, map_zero _, map_zero _⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨U, h1, h2, h3⟩ := hx
      obtain ⟨V, h4, h5, w911673⟩ := hy
      exact ⟨U + V, h1.add h4, by rw [map_add, h2, h5, add_zero], by rw [map_add, h3, w911673]⟩
    | smul c _ _ hx =>
      obtain ⟨U, h1, h2, h3⟩ := hx
      exact ⟨c • U, (homogeneousSubmodule ι ℂ 1).smul_mem _ h1, by rw [smul_eval, h2, mul_zero],
        by rw [map_smul, h3]⟩
  choose W hW w354098 w324435 using lift
  have rel : ∀ l : Option τ → MvPolynomial ι ℂ, (∀ o, (l o).IsHomogeneous 1) →
      ∃ Q : MvPolynomial (Option τ) ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧ aeval (fun o => π (l o)) Q = 0 := by
    intro l hl
    obtain ⟨L, hL⟩ := w081945 l hl
    obtain ⟨Q, h1, h2, h3⟩ := dependent L
    refine ⟨Q, h1, h2, (comp l Q).trans (form (h2.aeval l hl) fun a => ?_)⟩
    rw [value, ← h3 a]
    exact congrArg (fun v => eval v Q) (funext fun o => (hL _ o).symm)
  have le : m ≤ Fintype.card τ := by
    by_contra lt
    obtain ⟨f⟩ : Nonempty (Option τ ↪ Fin m) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨Q, h1, -, h3⟩ := rel (fun o => W (f o)) fun o => hW _
    simp only [w324435] at h3
    exact h1 (algebraicIndependent_iff.1 (ind.comp f f.injective) Q h3)
  have ge : Fintype.card τ ≤ m := by
    refine w747149 w279167 (v := fun k => π (X (e k))) (algebraicIndependent_iff.2 fun Q h => ?_)
    rw [comp, ker] at h
    rw [← sum_homogeneousComponent Q]
    refine Finset.sum_eq_zero fun n _ => free _ n (homogeneousComponent_isHomogeneous n Q) fun a => ?_
    refine w424670 (F := 0) (fun c => ?_) n
    have := h a c
    rw [value] at this
    simp only [eval_X] at this
    exact this.trans Polynomial.eval_zero.symm
  let g : τ ≃ Fin m := Fintype.equivFinOfCardEq (le_antisymm ge le)
  obtain ⟨Q, h1, h2, h3⟩ := rel (fun o => o.elim T fun k => W (g k)) fun o => by
    cases o
    exacts [hT, hW _]
  obtain ⟨G, monic, deg, root⟩ := w581460 (ind.comp g g.injective) (t := π T)
    (by rwa [g.surjective.range_comp]) h1 h2.totalDegree_le (by
      rw [← h3]
      congr 2
      funext o
      cases o
      exacts [rfl, (w324435 _).symm])
  let F : MvPolynomial ι ℂ :=
    G.eval₂ (aeval fun k => W (g k) : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial ι ℂ).toRingHom T
  have hF : π F = 0 := by
    rw [← root]
    refine (Polynomial.hom_eval₂ G _ π.toRingHom T).trans ?_
    congr 1
    exact RingHom.ext fun b => ((comp _ b).symm.trans (by simp only [w324435]; rfl))
  have w617739 : ∀ c : ℂ, eval (c • y) F = (G.map (eval 0)).eval c := by
    intro c
    rw [Polynomial.hom_eval₂, Polynomial.eval_map, w310208 hT, w915658, pow_one, mul_one]
    congr 1
    refine RingHom.ext fun b => (value _ b _).trans ?_
    simp only [w310208 (hW _), w354098, mul_zero]
    rfl
  refine ⟨homogeneousComponent G.natDegree F * X i₀ ^ (r - G.natDegree), ?_, fun a => ?_, ?_⟩
  · have := (homogeneousComponent_isHomogeneous G.natDegree F).mul (isHomogeneous_X_pow i₀ (r - G.natDegree))
    rwa [Nat.add_sub_cancel' deg] at this
  · rw [map_mul, w424670 (F := 0) fun c => ((ker F).1 hF a c).trans Polynomial.eval_zero.symm,
      Polynomial.coeff_zero, zero_mul]
  · rw [map_mul, w424670 w617739, Polynomial.coeff_map, monic.coeff_natDegree, map_one, one_mul,
      map_pow, eval_X]
    exact pow_ne_zero _ hi

end w595962
