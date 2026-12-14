import P.M75429
import P.M58304

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex Filter Topology
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g : ℕ}

theorem w131384 {ν : Type} [Fintype ν] {φ : ν → w541248 g → ℂ} {b b' : ℕ} {X : w541248 g → w541248 g} {f : w541248 g → ℂ} (op : IsOpen (w583508 g))
    (w464246 : ∀ a, AnalyticOnNhd ℂ (φ a) (w583508 g)) (hX : ∀ a, v921748 φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : v921748 φ b f) :
    AnalyticOnNhd ℂ f (w583508 g) ∧ v921748 φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ w583508 g, v541060 v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v w573381
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using v541060.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨w464246 a v w573381, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v w573381 => (k P v w573381).congr (h := f) (mem_of_superset (op.mem_nhds w573381) fun u hu => (h2 u hu).symm)
  refine ⟨fun v w573381 => (k' v w573381).1, (v921748.v078602 Finset.univ fun a => v921748.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v w573381 => (k' v w573381).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem w169131 : w163754 := by
  intro w664351 w410163 w107538 alg g M b w113447
  classical
  have hM : w435135 g M := ⟨w113447.low, dvd_trans ⟨16, rfl⟩ w113447.dvd⟩
  obtain ⟨e1, e2, w694113⟩ := w410163 g M hM
  obtain ⟨w464246, d⟩ := w107538 g M hM
  have op : IsOpen (w583508 g) := (w664351 g).2.2.2.2.1
  have w774495 := w113447.w641148
  have gb := w113447.w131021
  set N := Fintype.card (w612121 g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have w285842 : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ w731930 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (w249048 (show 2 ≤ 3 by norm_num) (g + 8)).trans (w113447.low.trans w113447.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have w462446 : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (w938564 w774495 (((Le.v570375 le_rfl).mul Le.v952775).v558824 h))
  have w277002 : 65536 ≤ b := w774495
  let φ : Option (w314287 g M) → w541248 g → ℂ := fun o => o.elim (fun v => (w532075 M v).det⁻¹) (w353116 M)
  have w057762 : ∀ {k f}, v921748 (w353116 M) k f → v921748 φ k f := fun h => h.rename some fun _ => rfl
  have pd : v921748 (w353116 M) (N * 200) fun v => (w532075 M v).det := v921748.det fun p k => (d p).2.1 k
  have w974855 : ∀ v ∈ w583508 g, (w532075 M v).det ≠ 0 := fun v w573381 => (w694113 v w573381).2.2.1
  have w584435 : ∀ k p, v921748 φ (1 + N * 200) fun v => (w532075 M v)⁻¹ k p := fun k p =>
    ((v921748.v910903 (φ := φ) none).mul (w057762 (v921748.det (A := fun v => (w532075 M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [v921748.const _, (d i).2.1 j]))).congr fun v _ => w386523 _ k p
  let δ : w612121 g → w541248 g → w541248 g := fun k v => ∑ p, (w532075 M v)⁻¹ k p • w689064 M p v
  have fd : ∀ (f : w541248 g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (w532075 M v)⁻¹ k p * fderiv ℂ f v (w689064 M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (w131384 (X := 0) (b' := 0) op w464246 (fun a => (v921748.const 0).congr fun _ _ => by simp) pd).1
  choose Ω w513823 w976298 using fun p => (d p).2.2
  refine ⟨Option (w314287 g M), inferInstance, φ, v034202 M, δ, w354531 M, fun v => (w744651 M v)⁻¹, ?_, ?_, e1, fun k v w573381 => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (w532075 M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v w573381 i j => ?_⟩, fun v w573381 => ?_,
    fun i j v w573381 => ?_, ?_, fun c => ⟨some (.inl c), fun v w573381 => ⟨inv_ne_zero (w273378 w410163 hM w573381 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact w113447.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (w938564 w774495 ?_)
    repeat' first | exact Le.v570375 hm | exact Le.v570375 gb | (apply Le.v458496; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v w573381 => (ad v w573381).fun_inv (w974855 v w573381), w464246 a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (w974855 v w573381).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, v921748 φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (w689064 M p v) := fun p => by
      rcases a with _ | a
      · refine (((w057762 (w131384 op w464246 (d p).1 pd).2).mul ((v921748.v910903 none).mul (v921748.v910903 none))).v480196).congr fun v w573381 => ?_
        exact (v541060.comp ⟨ad v w573381, rfl⟩ (analyticAt_inv (w974855 v w573381)) (hasDerivAt_inv (w974855 v w573381))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (w057762 ((d p).1 a)).mono (by omega)
    exact ((v921748.v078602 Finset.univ fun p => (w584435 k p).mul (this p)).mono (w462446 (by omega))).congr fun v _ => fd _ k v
  · exact ((v921748.v078602 Finset.univ fun p => (w584435 k p).mul (w057762 (w513823 p i j))).mono (w462446 (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [w976298 p v w573381, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have w523663 := (w694113 v w573381).2.1
    have h2 := mul_nonsing_inv _ w523663.isUnit
    have h3 : (w469781 M v)⁻¹ᵀ * (w469781 M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (v817012 M v)ᵀ = v817012 M v := by ext i j; simp [v817012, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, w625279]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [w354531, fromBlocks_multiply]
    · simpa [w354531, fromBlocks_multiply] using w523663
  · obtain ⟨w456038, w475049, w303567⟩ := e2 i j v w573381
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast w462446 (a := 4) (by omega)
    exact ⟨w456038, w475049.trans this, fun Δ => (w303567 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, w456038, w475049, w303567⟩ := alg g M b w113447 _ _ (v921748.const 1) (pd.mono w285842) w974855
      exact ⟨P, w456038, up w475049, fun v w573381 => by have := w303567 v w573381; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, w456038, w475049, w303567⟩ := alg g M b w113447 _ _ ((v921748.v910903 a).mono (by omega)) (v921748.const 1) fun _ _ => one_ne_zero
      exact ⟨P, w456038, up w475049, fun v w573381 => by have := w303567 v w573381; simp only [div_one] at this; exact this⟩
  · rw [← ((w664351 g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

end w299695.P
