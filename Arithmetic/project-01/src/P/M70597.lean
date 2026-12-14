import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M67866
import P.M72617

namespace w353565.H

open NumberField w217432 v790910 Matrix Complex
open w242173.K (V w529675 w421579 w385834 v159054 v749107 w502884 sym w443008 Cone v821038 ex w750543)
section
open MvPolynomial
variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  [Fintype κ] {U : Set E} {g : E → ι → ℂ} {F : E → ℂ}

theorem w832849 {C : ℕ} (h : Cone U g) (h' : Cone U (ext F g)) (f : w133511 U (ext F g) C) {u₀ : E} (hu : u₀ ∈ U) :
    ∃ δ ≤ (C * (Module.finrank ℂ E + 1)) ^ Module.finrank ℂ E, ∃ P : ℕ → MvPolynomial ι ℂ,
      (∀ j, (P j).IsHomogeneous (j + 1)) ∧ ∀ u ∈ U,
        F u ^ δ = ∑ j ∈ Finset.range δ, eval (g u) (P j) * F u ^ (δ - (j + 1)) := by
  obtain ⟨L, μ, m, o, d⟩ := w376525 h h' hu
  let y : Fin (Module.finrank ℂ E + 1) → MvPolynomial ι ℂ := fun i => ∑ l, .C (L i l) * X l
  have w445233 : ∀ z P, eval z (aeval y P) = eval (L.mulVec z) P := fun z P => by
    rw [w242173.K.w048603]
    simp [y]
    rfl
  refine ⟨μ.natDegree, w757068 f L o fun p a b => Polynomial.eq_zero_of_dvd_of_natDegree_lt ((d p).2 b) a,
    fun j => -aeval y (homogeneousComponent (j + 1) (μ.coeff (μ.natDegree - (j + 1)))), fun j => .neg ?_, fun u hu => ?_⟩
  · simpa using (homogeneousComponent_isHomogeneous (j + 1) (μ.coeff (μ.natDegree - (j + 1)))).aeval y (n := 1)
      fun i => .sum _ _ _ fun l _ => isHomogeneous_C_mul_X ..
  · have := w576647 μ (x := L.mulVec (g u)) (t := F u) (fun c => by
      rw [← mulVec_smul]
      exact (d μ).1 dvd_rfl u hu c) μ.natDegree
    rw [Finset.sum_range_succ, m.coeff_natDegree, Nat.sub_self, ← Finset.sum_range_reflect] at this
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib, w445233]
    refine eq_neg_of_add_eq_zero_right (.trans ?_ this)
    congr 1
    · refine Finset.sum_congr rfl fun j a => ?_
      have := Finset.mem_range.1 a
      rw [show μ.natDegree - 1 - j = μ.natDegree - (j + 1) by omega,
        show μ.natDegree - (μ.natDegree - (j + 1)) = j + 1 by omega]
    · simp

theorem w613952 {D : ℕ} (h : Cone U g) {p : κ → MvPolynomial ι ℂ} (a : ∀ k, (p k).IsHomogeneous D)
    (b : ∀ u ∈ U, ∃ q, eval (g u) q ≠ 0 ∧ ∀ i, ∃ k, p k = q * X i) : Cone U fun u k => eval (g u) (p k) := by
  have a0 := fun u hu i => analyticAt_pi_iff.1 (h.w464246 u hu) i
  have a1 : ∀ r : MvPolynomial ι ℂ, AnalyticOnNhd ℂ (fun u => eval (g u) r) U := fun r =>
    w242173.K.w213382 (RingHom.id ℂ) (g := fun i u => g u i) (fun i u hu => a0 u hu i) r
  refine ⟨h.isOpen, h.conn, fun u hu => analyticAt_pi_iff.2 fun k => a1 _ u hu, fun u hu e => ?_, ?_,
    fun u hu t c hc => ?_⟩
  · obtain ⟨q, q₀, q₁⟩ := b u hu
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne u hu)
    obtain ⟨k, hk⟩ := q₁ i
    have := congrFun e k
    rw [hk, map_mul, eval_X] at this
    exact mul_ne_zero q₀ hi this
  · obtain ⟨K, w456038, w475049, w303567⟩ := h.w115587
    refine ⟨K, w456038, w475049, fun u hu => ?_⟩
    obtain ⟨w, hw, c, hc⟩ := w303567 u hu
    exact ⟨w, hw, c ^ D, funext fun k => by rw [hc, w242173.K.w421579.v565175 (a k)]; rfl⟩
  · obtain ⟨q, q₀, q₁⟩ := b u hu
    refine h.w729444 u hu t (c - fderiv ℂ (fun u => eval (g u) q) u t / eval (g u) q) (funext fun i => ?_)
    obtain ⟨k, hk⟩ := q₁ i
    have h1 := congrFun hc k
    rw [fderiv_pi fun k => (a1 (p k) u hu).differentiableAt, ContinuousLinearMap.pi_apply] at h1
    simp only [hk, map_mul, eval_X, Pi.smul_apply] at h1
    rw [fderiv_fun_mul (a1 q u hu).differentiableAt (a0 u hu i).differentiableAt] at h1
    have h4 : fderiv ℂ g u t i = fderiv ℂ (fun u => g u i) u t :=
      congrFun (congrArg (fun L : E →L[ℂ] ι → ℂ => L t) (fderiv_pi fun i => (a0 u hu i).differentiableAt)) i
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Pi.smul_apply] at h1 ⊢
    rw [h4]
    field_simp
    linear_combination h1

omit [FiniteDimensional ℂ E] [Fintype ι] [Fintype κ] in
theorem w141117 {D C : ℕ} (f : w133511 U g C) {p : κ → MvPolynomial ι ℂ} (a : ∀ k, (p k).IsHomogeneous (D + 1)) :
    w133511 U (fun u k => eval (g u) (p k)) (C * (D + 1)) := fun k r P b c => by
  refine (f _ r (fun j => aeval p (P j)) (fun j => (b j).aeval p a) (by simpa only [w242173.K.w048603] using c)).trans
    (Nat.pow_le_pow_left ?_ _)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem w688720 (h : Cone U g) {W : Set (MvPolynomial ι ℂ)} (a : ∀ Q ∈ W, ∃ d, Q.IsHomogeneous d)
    (b : ∀ u ∈ U, ∃ Q ∈ W, eval (g u) Q ≠ 0) :
    ∃ T : Finset (MvPolynomial ι ℂ), ↑T ⊆ W ∧ ∀ u ∈ U, ∃ Q ∈ T, eval (g u) Q ≠ 0 := by
  classical
  obtain ⟨K, w456038, w475049, w303567⟩ := h.w115587
  choose! Q Q₁ Q₂ using b
  obtain ⟨t, t₁, t₂⟩ := w456038.elim_nhds_subcover (fun x => {u | eval (g u) (Q x) ≠ 0}) fun x m =>
    (w242173.K.w213382 (RingHom.id ℂ) (g := fun i u => g u i)
      (fun i u hu => analyticAt_pi_iff.1 (h.w464246 u hu) i) (Q x) x (w475049 m)).continuousAt.eventually_ne (Q₂ x (w475049 m))
  refine ⟨t.image Q, fun q m => ?_, fun u hu => ?_⟩
  · obtain ⟨x, m', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 m)
    exact Q₁ x (w475049 (t₁ x m'))
  · obtain ⟨w, hw, c, hc⟩ := w303567 u hu
    obtain ⟨x, m, e⟩ := Set.mem_iUnion₂.1 (t₂ hw)
    obtain ⟨d, hd⟩ := a _ (Q₁ x (w475049 (t₁ x m)))
    refine ⟨Q x, Finset.mem_image_of_mem _ m, ?_⟩
    rw [hc, w242173.K.w421579.v565175 hd]
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_smul (hc ▸ h.ne u hu))) e

omit [Fintype ι] [Fintype κ] in
theorem w572504 {I : Ideal (MvPolynomial ι ℂ)} {p : κ → MvPolynomial ι ℂ} (a : ∀ k, p k ∈ I) {P : MvPolynomial κ ℂ}
    {j : ℕ} (b : P.IsHomogeneous (j + 1)) : aeval p P ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← AlgHom.comp_apply, comp_aeval,
    show (fun k => Ideal.Quotient.mkₐ ℂ I (p k)) = 0 from funext fun k => Ideal.Quotient.eq_zero_iff_mem.2 (a k),
    aeval_zero, constantCoeff_eq, b.coeff_eq_zero (by simp), map_zero]

end

theorem v655071 : ∃ Φ, v692636 Φ ∧ ∀ (n : ℕ) (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] (U : Set E) (g : E → ι → ℂ) (F : E → ℂ),
    Module.finrank ℂ E ≤ n → Cone U g → Cone U (ext F g) → w133511 U (ext F g) n →
      ∃ P : Fin (Φ n) → MvPolynomial ι ℂ, (∀ j, (P j).IsHomogeneous (j + 1)) ∧ ∀ u ∈ U,
        F u ^ Φ n = ∑ j, MvPolynomial.eval (g u) (P j) * F u ^ (Φ n - (j + 1)) := by
  refine ⟨_, ((w772837.mul (w772837.add (w184465 1))).pow w772837).w156478, fun n E ι _ _ _ _ U g F s h h' f => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu⟩
  · exact ⟨0, fun _ => MvPolynomial.isHomogeneous_zero .., nofun⟩
  obtain ⟨δ, le, P, a, b⟩ := w832849 h h' f hu
  replace le : δ ≤ (n * (n + 1) + 1) ^ n + n + 1 := by
    have := le.trans ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left n (Nat.succ_le_succ s)).trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) s))
    exact this.trans ((Nat.le_add_right ..).trans (Nat.le_succ _))
  generalize (n * (n + 1) + 1) ^ n + n + 1 = N at le ⊢
  refine ⟨fun j => if j.1 < δ then P j else 0, fun j => ?_, fun u hu => ?_⟩
  · beta_reduce
    split_ifs
    exacts [a j, MvPolynomial.isHomogeneous_zero ..]
  · rw [Fin.sum_univ_eq_sum_range (fun j => MvPolynomial.eval (g u) (if j < δ then P j else 0) * F u ^ (N - (j + 1))),
      ← Finset.sum_subset (Finset.range_subset_range.2 le) fun j _ o => by
        rw [if_neg (by simpa using o), map_zero, zero_mul], ← Nat.add_sub_of_le le, pow_add, b u hu, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j o => ?_
    have := Finset.mem_range.1 o
    rw [if_pos this, mul_assoc, ← pow_add]
    congr 2
    omega

theorem v440608 : ∃ Φ, v692636 Φ ∧ ∀ (n : ℕ) (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] (U : Set E) (g : E → ι → ℂ)
    (W : Set (MvPolynomial ι ℂ)), Module.finrank ℂ E ≤ n → Cone U g → w133511 U g n →
    (∀ Q ∈ W, ∃ d ≤ n, Q.IsHomogeneous d) → (∀ u ∈ U, ∃ Q ∈ W, MvPolynomial.eval (g u) Q ≠ 0) →
      ∀ i, ∃ P ∈ Ideal.span W, P.IsHomogeneous (Φ n) ∧
        ∀ u ∈ U, g u i ^ Φ n = MvPolynomial.eval (g u) P := by
  obtain ⟨Φ, c, H⟩ := v655071
  refine ⟨fun n => (n + 1) * Φ (n * (n + 1)), ((w772837.add (w184465 1)).mul
    (c.at (w772837.mul (w772837.add (w184465 1))))).w246440 fun n => Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _
      ((Nat.zero_le _).trans_lt (c.2.2 _))), fun n E ι _ _ _ _ U g W s h f a b i => ?_⟩
  obtain ⟨T, T₁, T₂⟩ := w688720 h (fun Q m => (a Q m).imp fun _ => And.right) b
  choose! d d₁ d₂ using a
  let p (k : T × ι × ι) : MvPolynomial ι ℂ := k.1.1 * .X k.2.1 ^ (n - d k.1.1) * .X k.2.2
  have p₁ : ∀ k, (p k).IsHomogeneous (n + 1) := fun k => by
    convert ((d₂ _ (T₁ k.1.2)).mul (MvPolynomial.isHomogeneous_X_pow k.2.1 _)).mul (MvPolynomial.isHomogeneous_X ℂ k.2.2)
    exact (Nat.add_sub_of_le (d₁ _ (T₁ k.1.2))).symm
  have p₂ : ∀ u ∈ U, ∃ q, MvPolynomial.eval (g u) q ≠ 0 ∧ ∀ i, ∃ k, p k = q * .X i := fun u hu => by
    obtain ⟨Q, m, e⟩ := T₂ u hu
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne u hu)
    refine ⟨Q * .X j ^ (n - d Q), ?_, fun i => ⟨(⟨Q, m⟩, j, i), by simp only [p]⟩⟩
    rw [map_mul, map_pow, MvPolynomial.eval_X]
    exact mul_ne_zero e (pow_ne_zero _ hj)
  let p' (o : Option (T × ι × ι)) : MvPolynomial ι ℂ := o.elim (.X i ^ (n + 1)) p
  have p₃ : ∀ o, (p' o).IsHomogeneous (n + 1) := fun o => by
    cases o
    exacts [MvPolynomial.isHomogeneous_X_pow .., p₁ _]
  have e : (ext (fun u => g u i ^ (n + 1)) fun u k => MvPolynomial.eval (g u) (p k)) =
      fun u o => MvPolynomial.eval (g u) (p' o) := funext₂ fun u o => by cases o <;> simp [ext, p']
  have c₁ := w613952 h p₃ fun u hu => (p₂ u hu).imp fun q o => ⟨o.1, fun j => (o.2 j).elim fun k hk => ⟨some k, hk⟩⟩
  have c₂ := w141117 f p₃
  rw [← e] at c₁ c₂
  obtain ⟨P, P₁, P₂⟩ := H (n * (n + 1)) E _ U _ _ (s.trans (Nat.le_mul_of_pos_right _ n.succ_pos))
    (w613952 h p₁ p₂) c₁ c₂
  beta_reduce
  refine ⟨∑ j, MvPolynomial.aeval p (P j) * (.X i ^ (n + 1)) ^ (Φ (n * (n + 1)) - (j + 1)),
    sum_mem fun j _ => Ideal.mul_mem_right _ _ (w572504 (fun k => Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.subset_span (T₁ k.1.2)))) (P₁ j)), .sum _ _ _ fun j _ => ?_, fun u hu => ?_⟩
  · convert ((P₁ j).aeval p p₁).mul ((MvPolynomial.isHomogeneous_X_pow i (n + 1)).pow _)
    rw [← mul_add, Nat.add_sub_of_le j.2]
  · rw [pow_mul, P₂ u hu]
    simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_X, w242173.K.w048603]

end w353565.H
