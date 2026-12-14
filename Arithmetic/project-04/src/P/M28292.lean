import P.M87475

noncomputable section

namespace w439130.w494928

open MvPolynomial NumberField Module Height V V.w618655 v518328 w772194 w705092.Cone w705092.w374723

namespace w844399

def v596482 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w485677 {σ : Type} (p q : MvPolynomial σ ℤ) : v596482 (p + q) ≤ v596482 p + v596482 q := by
  classical
  unfold v596482
  calc ∑ d ∈ (p + q).support, ((p + q).coeff d).natAbs
      ≤ ∑ d ∈ p.support ∪ q.support, ((p + q).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ d ∈ p.support ∪ q.support, ((p.coeff d).natAbs + (q.coeff d).natAbs) := by
        gcongr with d; simpa using Int.natAbs_add_le (p.coeff d) (q.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm; refine Finset.sum_subset Finset.subset_union_left ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]
        · symm; refine Finset.sum_subset Finset.subset_union_right ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]

theorem w072255 {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : v596482 (monomial d a) ≤ a.natAbs := by
  classical
  unfold v596482
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem w058312 {σ α : Type} (s : Finset α) (f : α → σ →₀ ℕ) (a : α → ℤ) :
    v596482 (∑ x ∈ s, monomial (f x) (a x)) ≤ ∑ x ∈ s, (a x).natAbs := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [v596482]
  · intro x s hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (w485677 _ _).trans (Nat.add_le_add (w072255 _ _) ih)

theorem w355287 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : v596482 (rename f P) ≤ v596482 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [rename_monomial]
  exact w058312 _ _ _

def dim (M g : ℕ) : ℕ := (M + 1) * (g + 2) - 1

theorem w435991 (M g : ℕ) : dim M g + 1 = (M + 1) * (g + 2) := by
  unfold dim
  have : 0 < (M + 1) * (g + 2) := by positivity
  omega

def v498322 (M g : ℕ) (b : Fin (M + 1)) : Fin (M + 1) × Fin (g + 2) ≃ Fin (dim M g + 1) :=
  (Equiv.swap (b, 0) (0, 0)).trans (finProdFinEquiv.trans (finCongr (w435991 M g).symm))

theorem w071854 (M g : ℕ) (b : Fin (M + 1)) : v498322 M g b (b, 0) = 0 := by
  ext; simp [v498322]

def mono (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) : Fin (dim M g + 1) →₀ ℕ :=
  Finsupp.single (v498322 M g b (c, ⟨min (m none) (g + 1), by omega⟩)) 1 +
    ∑ i, Finsupp.single (v498322 M g b (i, 0)) (m (some i))

def v159054 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (dim M g + 1)) ℤ :=
  ∑ m ∈ P.support, monomial (mono M g b c m) (P.coeff m)

theorem w125849 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    v596482 (v159054 M g b c P) ≤ v596482 P :=
  w058312 _ _ _

theorem w561640 {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {m} (hm : m ∈ P.support) :
    m none + ∑ i, m (some i) ≤ P.totalDegree := by
  refine le_trans (le_of_eq ?_) (le_totalDegree hm)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Finsupp.some_apply]

theorem v110813 (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) :
    (mono M g b c m).degree = 1 + ∑ i, m (some i) := by
  simp [mono, map_sum]

theorem w884989 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    (v159054 M g b c P).totalDegree ≤ P.totalDegree + 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have h1 := w561640 P hm
  have h2 : ((mono M g b c m).sum fun _ => id) = (mono M g b c m).degree := rfl
  rw [h2, v110813]
  omega

theorem w678276 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) :
    (v159054 M g b c P).IsHomogeneous (e + 1) := by
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [v110813]
  have := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
  simp [Finsupp.some_apply] at this
  omega

theorem w303746 {R : Type} [CommRing R] (M g : ℕ) (b c : Fin (M + 1))
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (hP : P.totalDegree ≤ g + 1)
    (z : Fin (dim M g + 1) → R) (t : R) (w : Fin (M + 1) → R)
    (hz : ∀ i l, z (v498322 M g b (i, l)) = t ^ (l : ℕ) * w i) :
    aeval z (v159054 M g b c P) = w c * v080867 t w P := by
  classical
  rw [v159054, map_sum, v080867]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hl : m none ≤ g + 1 := by have := w561640 P hm; omega
  have hL : ((mono M g b c m).prod fun k n => z k ^ n) =
      t ^ m none * w c * ∏ i, w i ^ m (some i) := by
    rw [mono, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index, hz, min_eq_left hl]
    try ring
  have hR : (m.prod fun o n => (o.elim t w) ^ n) = t ^ m none * ∏ i, w i ^ m (some i) := by
    rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Finsupp.some_apply]
  rw [aeval_monomial, aeval_monomial, hL, hR]
  ring

theorem w145876 {σ : Type} (p q : MvPolynomial σ ℤ) : v596482 (p - q) ≤ v596482 p + v596482 q := by
  rw [sub_eq_add_neg]
  refine (w485677 _ _).trans (le_of_eq ?_)
  simp [v596482, support_neg]

theorem w272372 {σ : Type} (a c : σ) (k l : ℕ) :
    v596482 (X a ^ k * X c ^ l : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial]
  simpa using w072255 (Finsupp.single a k + Finsupp.single c l) (1 * 1)

def lift {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F) :
    Fin (dim M g + 1) → F :=
  fun k => θ ^ ((v498322 M g b).symm k).2.val * ((y b)⁻¹ • y) ((v498322 M g b).symm k).1

theorem w987200 {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F)
    (i l) :
    lift M g b θ y (v498322 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i := by
  simp [lift]

theorem w879398 {F : Type} [Field F] [NumberField F] (M g : ℕ) (b : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F) (hb : y b ≠ 0) : logHeight y ≤ logHeight (lift M g b θ y) := by
  have h1 : ((y b)⁻¹ • y) = lift M g b θ y ∘ fun i => v498322 M g b (i, 0) := by
    funext i; simp [w987200]
  calc logHeight y = logHeight ((y b)⁻¹ • y) :=
        (logHeight_smul_eq_logHeight _ (inv_ne_zero hb)).symm
    _ = logHeight (lift M g b θ y ∘ fun i => v498322 M g b (i, 0)) := by rw [h1]
    _ ≤ _ := logHeight_comp_le _ _

theorem w541129 {R : Type} [CommRing R] {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) (t c : R)
    (w : Fin (M + 1) → R) :
    v080867 t (c • w) P = c ^ e * v080867 t w P := by
  classical
  simp only [v080867]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  simp [Finsupp.some_apply] at hw
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.some_apply, ← hw]
  ring

def rel (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) : MvPolynomial (Fin (dim M g + 1)) ℤ :=
  X (v498322 M g b (i, l)) ^ 1 * X (v498322 M g b (b, 0)) ^ (l : ℕ) -
    X (v498322 M g b (b, 1)) ^ (l : ℕ) * X (v498322 M g b (i, 0)) ^ 1

theorem w906769 (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) :
    v992012 (g + 2) (rel M g b i l) := by
  have hl := l.isLt
  constructor
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine (totalDegree_mul _ _).trans ?_ <;> simp only [totalDegree_X_pow] <;> omega
  · refine (w145876 _ _).trans ?_
    have h1 := w272372 (v498322 M g b (i, l)) (v498322 M g b (b, 0)) 1 l
    have h2 := w272372 (v498322 M g b (b, 1)) (v498322 M g b (i, 0)) l 1
    have h3 : 2 ≤ 2 ^ (g + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by unfold v596482 at h1 h2 ⊢; omega) h3

theorem w014367 (G G' : ℕ → ℕ) (h : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G ((g + 2) ^ (g + 3) + d) ≤ G' (g + d) := by
  obtain ⟨⟨hmono, w926297⟩, w571671⟩ := h
  have w759487 : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (w926297 x)
  have h1 : (g + 2) ^ (g + 3) + d ≤ G (g + d) := by
    refine le_trans ?_ (w926297 (g + d))
    have e1 : (g + 2) ^ (g + 3) + d ^ (g + 3) ≤ (g + 2 + d) ^ (g + 3) :=
      pow_add_pow_le (by positivity) (by positivity) (by omega)
    have e2 : d ≤ d ^ (g + 3) := Nat.le_self_pow (by omega) d
    have w694113 : (g + 2 + d) ^ (g + 3) ≤ (g + d + 2) ^ (g + d + 2) := by
      rw [show g + 2 + d = g + d + 2 by omega]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have w295639 := hmono.monotone_iterate_of_le_map (w759487 (g + d))
  calc G ((g + 2) ^ (g + 3) + d) ≤ G (G (g + d)) := hmono h1
    _ = G^[2] (g + d) := rfl
    _ ≤ G^[99] (g + d) := w295639 (by norm_num)
    _ ≤ G' (g + d) := w571671 _

theorem w421225 {F : Type} [Field F] (M g : ℕ) (b c : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {e : ℕ} (hP : w232148 g e P) :
    aeval (lift M g b θ y) (v159054 M g b c P) = (y b)⁻¹ * y c * ((y b)⁻¹ ^ e * v080867 θ y P) := by
  rw [w303746 M g b c P (by have := hP.2.1; omega) _ θ ((y b)⁻¹ • y)
    (fun i l => w987200 M g b θ y i l), w541129 P hP.1]
  simp

theorem w299278 {α : Type} (P Q : α → Prop) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hQ : {a | Q a}.Finite) (h : ∀ a, P a → Q a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ᶠ (a) (_ : Q a), f a := by
  have hP : {a | P a}.Finite := hQ.subset (fun a ha => h a ha)
  have e1 := finsum_mem_eq_finite_toFinset_sum f hP
  have e2 := finsum_mem_eq_finite_toFinset_sum f hQ
  simp only [Set.mem_ofPred_eq] at e1 e2
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro a; simpa using h a) (fun a _ _ => hf a)

theorem v708517 {F : Type} [Field F] [NumberField F] {M r : ℕ} (g : ℕ) (θ : 𝓞 F)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hB : ∀ j, w232148 g (e j) (B j)) (y : Fin (M + 1) → F) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (hj : ∃ j, v080867 (θ : F) y (B j) ≠ 0) :
    v655071 (fun j : Fin (r * (M + 1)) =>
        v159054 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (lift M g b (θ : F) y) ≤
        v064836 (θ : F) B e y := by
  classical
  obtain ⟨w271445, hj0⟩ := hj
  unfold v655071 v064836
  refine w299278 _ _ _ (fun v => Real.log_natCast_nonneg _) ?_ ?_
  · refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F)
      (v080867 (θ : F) y (B w271445))⁻¹).union (Set.finite_iUnion fun b' =>
        IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F) (y b'))).subset ?_
    intro v w573381
    obtain ⟨b', hb'⟩ := w573381 w271445
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, IsDedekindDomain.HeightOneSpectrum.Support,
      Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hc
    have h1 : 1 ≤ v.valuation F (v080867 (θ : F) y (B w271445)) := by
      by_contra h; push Not at h
      have := ((v.valuation F).one_lt_val_iff (inv_ne_zero hj0)).mpr (by rwa [inv_inv])
      exact absurd hc.1 (not_le.mpr this)
    have h2 : v.valuation F (y b') ^ e w271445 ≤ 1 := pow_le_one' (hc.2 b') _
    exact absurd (lt_of_lt_of_le hb' h2) (not_lt.mpr h1)
  · intro v w573381 j
    set ν := v.valuation F with hν
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => ν (y c)) Finset.univ_nonempty
    obtain ⟨k, hk⟩ := w573381 (finProdFinEquiv (j, c))
    simp only [Equiv.symm_apply_apply] at hk
    rw [w421225 M g b c (θ : F) y (B j) (hB j)] at hk
    refine ⟨c, ?_⟩
    have w663229 : ν (θ : F) ≤ 1 := v.valuation_le_one θ
    have hyk : ν (lift M g b (θ : F) y k) ≤ ν ((y b)⁻¹ * y c) := by
      obtain ⟨⟨i, l⟩, rfl⟩ := (v498322 M g b).surjective k
      rw [w987200]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
      calc ν (θ : F) ^ (l : ℕ) * (ν (y b)⁻¹ * ν (y i)) ≤ 1 * (ν (y b)⁻¹ * ν (y c)) :=
            mul_le_mul' (pow_le_one' w663229 _) (mul_le_mul' le_rfl (hc i (Finset.mem_univ _)))
        _ = _ := one_mul _
    have hvb : ν (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    have h1 : ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ ^ e j * v080867 (θ : F) y (B j)) <
        ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ * y c) ^ e j := by
      rw [← map_mul, ← pow_succ']
      exact lt_of_lt_of_le hk (pow_le_pow_left' hyk _)
    have w512847 : ν ((y b)⁻¹ * y c) ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have h2 := (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr w512847)).mp h1
    have hV : ν (v080867 (θ : F) y (B j)) =
        ν (y b) ^ e j * ν ((y b)⁻¹ ^ e j * v080867 (θ : F) y (B j)) := by
      rw [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
    have hyc : ν (y c) = ν (y b) * ν ((y b)⁻¹ * y c) := by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [hV, hyc, mul_pow]
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero _ hvb))).mpr h2

def v602423 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) : v506607 (M + 1) →L[ℂ] v506607 (dim M g + 1) :=
  ContinuousLinearMap.pi fun k =>
    (t ^ ((v498322 M g b).symm k).2.val) • ContinuousLinearMap.proj ((v498322 M g b).symm k).1

theorem w015062 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : v506607 (M + 1)) (k) :
    v602423 M g b t w k = t ^ ((v498322 M g b).symm k).2.val * w ((v498322 M g b).symm k).1 := by
  simp [v602423]

def v236714 (g : ℕ) (t : ℂ) : ℝ := ∑ l : Fin (g + 2), (‖t‖ ^ (l : ℕ)) ^ 2

theorem w087335 (g : ℕ) (t : ℂ) : 0 < v236714 g t := by
  unfold v236714
  refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun l : Fin (g + 2) => (‖t‖ ^ (l : ℕ)) ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin (g + 2)))))
  simp

theorem w556275 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : v506607 (M + 1)) :
    w142498 (v602423 M g b t w) = v236714 g t * w142498 w := by
  unfold w142498 v236714
  rw [← (v498322 M g b).sum_comp, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [w015062, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, norm_pow, mul_pow]

theorem w832219 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : v506607 (M + 1)) :
    star (v602423 M g b t u) ⬝ᵥ v602423 M g b t V = (v236714 g t : ℂ) * (star u ⬝ᵥ V) := by
  unfold v236714 dotProduct
  rw [← (v498322 M g b).sum_comp, Complex.ofReal_sum, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [w015062, Equiv.symm_apply_apply, Fintype.sum_prod_type, Pi.star_apply, star_mul',
    star_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h : (star t) ^ (l : ℕ) * t ^ (l : ℕ) = ((‖t‖ ^ (l : ℕ)) ^ 2 : ℝ) := by
    rw [← mul_pow, Complex.star_def, Complex.conj_mul']; push_cast; ring
  calc (star t) ^ (l : ℕ) * star (u i) * (t ^ (l : ℕ) * V i)
      = ((star t) ^ (l : ℕ) * t ^ (l : ℕ)) * (star (u i) * V i) := by ring
    _ = _ := by rw [h]

theorem w031719 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : v506607 (M + 1)) :
    w189011 (v602423 M g b t u) (v602423 M g b t V) = w189011 u V := by
  unfold w189011
  rw [w556275, w556275, w832219, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (w087335 g t)]
  have h := (w087335 g t).ne'
  rw [show v236714 g t * w142498 u * (v236714 g t * w142498 V) - (v236714 g t * ‖star u ⬝ᵥ V‖) ^ 2 =
      v236714 g t ^ 2 * (w142498 u * w142498 V - ‖star u ⬝ᵥ V‖ ^ 2) by ring,
    show (v236714 g t * w142498 u) ^ 2 = v236714 g t ^ 2 * w142498 u ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 h)]

theorem w100239 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (f : ℂ → v506607 (dim M g + 1))
    (f₀ : ℂ → v506607 (M + 1)) (hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = v602423 M g b t (f₀ z)) :
    deriv f 0 = v602423 M g b t (deriv f₀ 0) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hd : HasDerivAt f₀ (deriv f₀ 0) 0 :=
    ((hf₀ 0 (Metric.mem_ball_self one_pos)).differentiableAt h0).hasDerivAt
  have h2 : HasDerivAt (fun z => v602423 M g b t (f₀ z)) (v602423 M g b t (deriv f₀ 0)) 0 :=
    (v602423 M g b t).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (h2.congr_of_eventuallyEq (Filter.eventually_of_mem h0 h)).deriv

theorem w192229 {K : Type} [Field K] [CharZero K] (t : K) (H : MvPolynomial (Fin 1) ℤ)
    (hH : H ≠ 0) (h : aeval (fun _ => t) H = 0) : IsIntegral ℚ t := by
  by_contra hni
  have w592256 : Transcendental ℤ t := fun halg =>
    hni (halg.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral
  have hind : AlgebraicIndependent ℤ (fun _ : Fin 1 => t) :=
    algebraicIndependent_unique_type_iff.mpr w592256
  exact hH (hind (by rw [map_zero]; exact h))

theorem w560007 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (t : K) (θ : F)
    (σ : F →+* ℂ) (hint : IsIntegral ℚ t)
    (h : ∀ P : Polynomial ℤ, Polynomial.aeval t P = 0 → Polynomial.aeval θ P = 0) :
    σ θ ∈ (minpoly ℚ t).aroots ℂ := by
  obtain ⟨c, hc, w428092⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ t)
  have h1 := h _ (IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ t) (minpoly.aeval ℚ t))
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h3 : Polynomial.aeval θ (minpoly ℚ t) = 0 := by
    have h2 : Polynomial.aeval θ (c • minpoly ℚ t) = 0 := by
      rw [← w428092, Polynomial.aeval_map_algebraMap]; exact h1
    rw [map_zsmul, zsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hc0)
  refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, ?_⟩
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom θ (minpoly ℚ t)
  rw [h3, map_zero] at this
  exact this

theorem w834677 {F : Type} [Field F] [NumberField F] {M r s : ℕ} (g g' : ℕ) (hg' : g + 2 ≤ g')
    (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hE : ∀ i, w232148 g (a i) (E i)) (hB : ∀ j, w232148 g (e j) (B j))
    (σ : F →+* ℂ) (θ : F) (hθ : w536890 g ![θ]) (w472424 : v665907 (v439092 (σ θ) E B) g)
    (y : Fin (M + 1) → F) (w716559 : ∀ i, v080867 θ y (E i) = 0) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (X : w379801 (dim M g)) (w217862 : w440010 X.x (lift M g b θ y))
    (hrel : ∀ ρ, v992012 g' ρ → aeval (lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    w333800 X (fun j : Fin (r * (M + 1)) => v159054 M g b (finProdFinEquiv.symm j).2
      (B (finProdFinEquiv.symm j).1)) g' := by
  classical
  have w700477 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (dim M g + 1)) ℤ}, h ≤ g' → v992012 h ρ →
      v992012 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, lift M g b θ y (v498322 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    w987200 M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (v498322 M g b (b, 1)) with ht'
  have hx0 : X.x (v498322 M g b (b, 0)) = 1 := by rw [w071854]; exact X.one
  have hx : ∀ i l, X.x (v498322 M g b (i, l)) = t' ^ (l : ℕ) * X.x (v498322 M g b (i, 0)) := by
    intro i l
    have h := hrel (rel M g b i l) (w700477 hg' (w906769 M g b i l)) (by
      simp only [rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, w152520, w954584, w247058⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => v498322 M g b (b, 1)) H)
      (w700477 (by omega) ⟨(totalDegree_rename_le _ _).trans w954584.1, (w355287 _ _).trans w954584.2⟩) (by
        have hc : (lift M g b θ y ∘ fun _ => v498322 M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact w247058)
    rw [aeval_rename] at h
    exact w192229 t' H w152520 h
  have w432456 : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine w560007 t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (v498322 M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (lift M g b θ y))
      (MvPolynomial.X (v498322 M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := w217862 _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, w432456⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  refine ⟨IntermediateField.adjoin ℚ {t'}, σ'.toRingHom,
    IntermediateField.isAlgebraic_adjoin_simple hint, ?_⟩
  intro f hf hS
  have hcomp :
      (σ'.toRingHom).comp (algebraMap ℤ (IntermediateField.adjoin ℚ {t'})) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  have w167635 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = v602423 M g b (σ θ) (fun i => f z (v498322 M g b (i, 0))) ∧
        (fun i => f z (v498322 M g b (i, 0))) ∈ v439092 (σ θ) E B := by
    intro z hz
    obtain ⟨w333658, w663722, ⟨j', hj'⟩⟩ := hS z hz
    have w721131 : ∀ i l, f z (v498322 M g b (i, l)) = (σ θ) ^ (l : ℕ) * f z (v498322 M g b (i, 0)) := by
      intro i l
      have h := w663722 (MvPolynomial.X (v498322 M g b (i, l)) -
          MvPolynomial.C (IntermediateField.AdjoinSimple.gen ℚ t' ^ (l : ℕ)) *
            MvPolynomial.X (v498322 M g b (i, 0))) 1
        ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) (by
          simp only [map_sub, map_mul, aeval_X, aeval_C, map_pow,
            IntermediateField.AdjoinSimple.algebraMap_gen]
          rw [hx i l, sub_self])
      simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, eval₂_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, hσ'] at h
      exact sub_eq_zero.mp h
    have w246726 : f z = v602423 M g b (σ θ) (fun i => f z (v498322 M g b (i, 0))) := by
      funext k
      obtain ⟨⟨i, l⟩, rfl⟩ := (v498322 M g b).surjective k
      rw [w015062, Equiv.symm_apply_apply, w721131]
    have w107972 : ∀ c (P : MvPolynomial (Option (Fin (M + 1))) ℤ), P.totalDegree ≤ g + 1 →
        aeval (f z) (v159054 M g b c P) =
          f z (v498322 M g b (c, 0)) * v080867 (σ θ) (fun i => f z (v498322 M g b (i, 0))) P :=
      fun c P hP => w303746 M g b c P hP (f z) (σ θ) _ w721131
    have w713276 : (fun i => f z (v498322 M g b (i, 0))) ≠ 0 := by
      intro h0; apply w333658; rw [w246726, h0, map_zero]
    refine ⟨w246726, w713276, ?_, ?_⟩
    · intro i
      have w795580 : (E i).totalDegree ≤ g + 1 := by have := (hE i).2.1; omega
      have hX : v080867 t' (fun i => X.x (v498322 M g b (i, 0))) (E i) = 0 := by
        have h := hrel (v159054 M g b b (E i))
          (w700477 (h := g + 1) (by omega)
            ⟨(w884989 M g b b (E i)).trans (by have := (hE i).2.1; omega),
              (w125849 M g b b (E i)).trans
                ((hE i).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩)
          (by rw [w421225 M g b b θ y (E i) (hE i), w716559 i]; simp)
        rw [w303746 M g b b (E i) w795580 X.x t' _ hx, hx0, one_mul] at h
        exact h
      obtain ⟨c, hc⟩ := Function.ne_iff.mp w713276
      have h := w663722 (MvPolynomial.map (algebraMap ℤ (IntermediateField.adjoin ℚ {t'}))
          (v159054 M g b c (E i))) (a i + 1) ((w678276 M g b c (E i) (hE i).1).map _) (by
        rw [aeval_map_algebraMap, w303746 M g b c (E i) w795580 X.x t' _ hx, hX, mul_zero])
      rw [eval₂_map, hcomp, ← aeval_def, w107972 c _ w795580] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    · refine ⟨(finProdFinEquiv.symm j').1, ?_⟩
      rw [w107972 _ _ (by have := (hB (finProdFinEquiv.symm j').1).2.1; omega)] at hj'
      exact right_ne_zero_of_mul hj'
  have h0 := w167635 0 (Metric.mem_ball_self one_pos)
  have w029106 : DifferentiableOn ℂ (fun z => fun i => f z (v498322 M g b (i, 0))) (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun i => differentiableOn_pi.mp hf _
  have w424020 := w472424 _ w029106 fun z hz => (w167635 z hz).2
  rw [w100239 M g b (σ θ) f _ w029106 fun z hz => (w167635 z hz).1, h0.1, w031719]
  exact w424020.trans (by exact_mod_cast (by omega : g ≤ g'))

theorem v022012 (g M r : ℕ) (h : M + r ≤ g) : dim M g + r * (M + 1) + 0 ≤ (g + 2) ^ (g + 3) := by
  have h1 : dim M g ≤ (M + 1) * (g + 2) := Nat.sub_le _ _
  have h2 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) * (g + 2) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul_right _ (by omega)
  have h4 : r * (M + 1) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : (g + 2) * (g + 2) + (g + 2) * (g + 2) ≤ (g + 2) ^ 3 := by
    have : 2 ≤ g + 2 := by omega
    calc (g + 2) * (g + 2) + (g + 2) * (g + 2) = 2 * ((g + 2) * (g + 2)) := by ring
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul_right _ this
      _ = (g + 2) ^ 3 := by ring
  calc dim M g + r * (M + 1) + 0 ≤ (g + 2) * (g + 2) + (g + 2) * (g + 2) := by
        rw [add_zero]; exact Nat.add_le_add (h1.trans h3) h4
    _ ≤ _ := h5.trans h2

end w844399
theorem w844399 : w661734 := by
  intro _ G G' w922230 w552858 g M r s E a B e hMr hE hB F _ _ σ θ hθ w472424 y hy
  obtain ⟨hy0, w716559, w310462⟩ := hy
  obtain ⟨b, w055743⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := w055743
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have w196031 : v999155 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => w844399.v159054 M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun j => e (finProdFinEquiv.symm j).1 + 1) ![] := by
    refine ⟨w844399.v022012 g M r hMr, fun j => ⟨w844399.w678276 _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (w844399.w884989 _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (w844399.w125849 _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have w782155 : w844399.lift M g b (θ : F) y 0 = 1 := by
    rw [← w844399.w071854 M g b, w844399.w987200]; simp [hb]
  have w124112 : ∃ j, aeval (w844399.lift M g b (θ : F) y)
      (w844399.v159054 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨w271445, hj0⟩ := w310462
    refine ⟨finProdFinEquiv (w271445, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [w844399.w421225 M g b b (θ : F) y (B w271445) (hB w271445)]
    simp [hb, hj0]
  have key := w552858 ((g + 2) ^ (g + 3)) (w844399.dim M g) (r * (M + 1)) _ _ w196031 F
    (w844399.lift M g b (θ : F) y) w782155 w124112 fun X _ w217862 hrel =>
      w844399.w834677 g _ hg2 E a B e hE hB σ (θ : F) hθ w472424 y w716559 b hb X w217862 hrel
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := w844399.w014367 G G' w922230 g (finrank ℚ F) hd
  have hc := w844399.v708517 g θ B e hB y b hb w310462
  have w136322 : 0 ≤ v655071 (fun j : Fin (r * (M + 1)) => w844399.v159054 M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (w844399.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (w844399.lift M g b (θ : F) y) :=
        w844399.w879398 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := mul_le_mul (by exact_mod_cast hG) (by linarith) (by linarith) (by positivity)

end w439130.w494928
