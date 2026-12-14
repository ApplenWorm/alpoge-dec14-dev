module
public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Module

private def w547046 (g M : ℕ) :
    MvPolynomial (w935068 g M) ℂ →ₗ[ℂ]
      ({τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} → ℂ) where
  toFun P τ := eval (w667951 M τ.1) P
  map_add' P Q := by ext τ; simp
  map_smul' c P := by ext τ; simp [smul_eval]

private lemma w310208 {σ : Type*} {H : MvPolynomial σ ℂ} {j : ℕ}
    (hH : H.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) : eval (s • x) H = s ^ j * eval x H := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hH.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private lemma w180167 {σ : Type*} (P : MvPolynomial σ ℂ) (s : ℂ) (x : σ → ℂ) :
    eval (s • x) P = ∑ j ∈ Finset.range (P.totalDegree + 1),
      s ^ j * eval x (homogeneousComponent j P) := by
  have h := congrArg (eval (s • x)) (sum_homogeneousComponent P)
  rw [← h, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    w310208 (homogeneousComponent_isHomogeneous j P) s x

private lemma w020215 {g M : ℕ} {K : ℝ}
    (hK : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (w935068 g M) ℂ),
      (∀ G ∈ s, G.IsHomogeneous k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} =>
        eval (w667951 M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] MvPolynomial (w935068 g M) ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (finrank ℂ (LinearMap.range (w547046 g M ∘ₗ homogeneousComponent k ∘ₗ f)) : ℝ) ≤
      K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  set W := LinearMap.range (w547046 g M ∘ₗ homogeneousComponent k ∘ₗ f)
  let b := Module.finBasis ℂ W
  have hb : ∀ i, ∃ v : V, (w547046 g M ∘ₗ homogeneousComponent k ∘ₗ f) v = b i :=
    fun i => LinearMap.mem_range.mp (b i).2
  choose v w573381 using hb
  let G : Fin (finrank ℂ W) → MvPolynomial (w935068 g M) ℂ :=
    fun i => homogeneousComponent k (f (v i))
  have hli : LinearIndependent ℂ (fun i => w547046 g M (G i)) := by
    have h := b.linearIndependent.map' W.subtype W.ker_subtype
    convert h using 1
    funext i
    exact w573381 i
  have hinj : Function.Injective G := fun i j h => hli.injective (by simp only [h])
  let s := Finset.univ.image G
  let e : Fin (finrank ℂ W) ≃ s := Equiv.ofBijective
    (fun i => ⟨G i, Finset.mem_image_of_mem G (Finset.mem_univ i)⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, rfl⟩⟩
  have hcard : s.card = finrank ℂ W := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hs := hK k hk s (fun P hP => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
      exact homogeneousComponent_isHomogeneous k _)
    ((linearIndependent_equiv e).mp hli)
  rwa [hcard] at hs

private lemma w072997 {g M : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] MvPolynomial (w935068 g M) ℂ) :
    finrank ℂ (LinearMap.range (w547046 g M ∘ₗ homogeneousComponent 0 ∘ₗ f)) ≤ 1 := by
  have hle : LinearMap.range (w547046 g M ∘ₗ homogeneousComponent 0 ∘ₗ f) ≤
      Submodule.span ℂ {fun _ => (1 : ℂ)} := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(f v).coeff 0, ?_⟩
    ext τ
    simp [w547046, homogeneousComponent_zero]
  refine (Submodule.finrank_mono hle).trans ?_
  refine (finrank_span_le_card _).trans ?_
  simp

theorem w117304 : w027968 := by
  intro hN g M q
  obtain ⟨K, hK⟩ := hN g M
  have hK0 : 0 ≤ K := by
    have h := hK 1 le_rfl ∅ (by simp) linearIndependent_empty_type
    simpa using h
  generalize hn : g * (g + 1) / 2 = n at hK q ⊢
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (q i).totalDegree ≤ d :=
    ⟨Finset.univ.sup fun i => (q i).totalDegree, fun i =>
      Finset.le_sup (f := fun i => (q i).totalDegree) (Finset.mem_univ i)⟩
  obtain ⟨D, hCD, hD1⟩ : ∃ D : ℕ,
      (((n + 2) * d : ℕ) + 1 : ℝ) * (1 + K * (((n + 2) * d : ℕ) : ℝ) ^ n) < D ∧ 1 ≤ D :=
    ⟨⌈(((n + 2) * d : ℕ) + 1 : ℝ) * (1 + K * (((n + 2) * d : ℕ) : ℝ) ^ n)⌉₊ + 1, by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((((n + 2) * d : ℕ) + 1 : ℝ) *
        (1 + K * (((n + 2) * d : ℕ) : ℝ) ^ n))], by omega⟩
  generalize hA : (n + 2) * d = A at hCD
  obtain ⟨B, hB⟩ : ∃ B, B = A * D := ⟨_, rfl⟩
  let e : (Fin (n + 2) → Fin D) → (Fin (n + 2) →₀ ℕ) :=
    fun m => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)
  have he : Function.Injective e := by
    intro m m' h
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  let P : (Fin (n + 2) → Fin D) → MvPolynomial (w935068 g M) ℂ :=
    fun m => ∏ i, q i ^ (m i : ℕ)
  let Φ := Fintype.linearCombination ℂ P
  let T : ((Fin (n + 2) → Fin D) → ℂ) →ₗ[ℂ] ((j : Fin (B + 1)) →
      LinearMap.range (w547046 g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) :=
    LinearMap.pi fun j => (w547046 g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ).rangeRestrict
  have w441061 : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at h1
    have h2 : finrank ℂ (LinearMap.range T) ≤ ∑ j : Fin (B + 1),
        finrank ℂ (LinearMap.range (w547046 g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_pi_fintype ℂ)
    have h3 : ∀ j : Fin (B + 1), (finrank ℂ (LinearMap.range
        (w547046 g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) : ℝ) ≤
          1 + K * (B : ℝ) ^ n := by
      intro j
      have w733795 : 0 ≤ K * (B : ℝ) ^ n := by positivity
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
      · have h := w072997 (g := g) (M := M) Φ
        rw [← hj] at h
        have h' : (finrank ℂ (LinearMap.range
            (w547046 g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) : ℝ) ≤ 1 := by
          exact_mod_cast h
        linarith
      · have h := w020215 (hn ▸ hK) Φ hj
        rw [hn] at h
        have w496850 : ((j : ℕ) : ℝ) ^ n ≤ (B : ℝ) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) n
        nlinarith
    have h4 : ((D ^ (n + 2) : ℕ) : ℝ) ≤ (B + 1 : ℝ) * (1 + K * (B : ℝ) ^ n) := by
      rw [← h1]
      calc ((finrank ℂ (LinearMap.range T) : ℕ) : ℝ)
          ≤ ((∑ j : Fin (B + 1), finrank ℂ (LinearMap.range
              (w547046 g M ∘ₗ homogeneousComponent (j : ℕ) ∘ₗ Φ)) : ℕ) : ℝ) := by
            exact_mod_cast h2
        _ ≤ ∑ _j : Fin (B + 1), (1 + K * (B : ℝ) ^ n) := by
            push_cast
            exact Finset.sum_le_sum fun j _ => h3 j
        _ = (B + 1 : ℝ) * (1 + K * (B : ℝ) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have w316677 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    have w547519 : (1 : ℝ) ≤ (D : ℝ) ^ n := one_le_pow₀ w316677
    have w816854 : (B : ℝ) = A * D := by rw [hB]; push_cast; ring
    have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hKA : 0 ≤ K * (A : ℝ) ^ n := by positivity
    have s1 : (B + 1 : ℝ) ≤ (A + 1) * D := by rw [w816854]; nlinarith
    have s2 : 1 + K * (B : ℝ) ^ n ≤ (1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ n := by
      have : K * ((A : ℝ) * D) ^ n = K * (A : ℝ) ^ n * (D : ℝ) ^ n := by ring
      rw [w816854, this]
      nlinarith
    have w624511 : (B + 1 : ℝ) * (1 + K * (B : ℝ) ^ n) ≤
        ((A + 1) * D) * ((1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ n) :=
      mul_le_mul s1 s2 (by positivity) (by positivity)
    have w886459 : ((A : ℝ) + 1) * (1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ (n + 1) <
        (D : ℝ) * (D : ℝ) ^ (n + 1) :=
      mul_lt_mul_of_pos_right hCD (by positivity)
    have w407511 : ((D ^ (n + 2) : ℕ) : ℝ) = (D : ℝ) * (D : ℝ) ^ (n + 1) := by push_cast; ring
    have w215507 : ((A + 1) * D) * ((1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ n) =
        ((A : ℝ) + 1) * (1 + K * (A : ℝ) ^ n) * (D : ℝ) ^ (n + 1) := by ring
    linarith
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w441061
  refine ⟨∑ m, c m • monomial (e m) (1 : ℂ), ?_, ?_⟩
  · obtain ⟨m0, hm0⟩ : ∃ m, c m ≠ 0 := by
      by_contra h
      push Not at h
      exact hc0 (funext h)
    intro h0
    have hcoeff : (∑ m, c m • monomial (e m) (1 : ℂ)).coeff (e m0) = c m0 := by
      rw [coeff_sum, Finset.sum_eq_single m0]
      · simp
      · intro m _ hm
        simp [coeff_monomial, he.ne hm]
      · simp
    rw [h0] at hcoeff
    exact hm0 (by simpa using hcoeff.symm)
  · have hP : aeval q (∑ m, c m • monomial (e m) (1 : ℂ)) = Φ c := by
      simp only [Φ, Fintype.linearCombination_apply, map_sum, map_smul, aeval_monomial, map_one,
        one_mul, P]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp [e]
    have w795580 : (Φ c).totalDegree ≤ B := by
      simp only [Φ, Fintype.linearCombination_apply]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
      refine (totalDegree_smul_le _ _).trans ?_
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i, (q i ^ (m i : ℕ)).totalDegree ≤ ∑ _i : Fin (n + 2), D * d :=
            Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
              (Nat.mul_le_mul (m i).isLt.le (hd i))
        _ = B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hB, ← hA]
            ring
    rw [hP]
    show Φ c ∈ vanishingIdeal ℂ (w479845 g M)
    rw [mem_vanishingIdeal_iff]
    rintro x ⟨τ, hτ, s, rfl⟩
    rw [aeval_eq_eval, w180167]
    refine Finset.sum_eq_zero fun j hj => ?_
    have w496850 : j < B + 1 := by
      rw [Finset.mem_range] at hj
      omega
    have w236722 := congrFun (LinearMap.mem_ker.mp hc) ⟨j, w496850⟩
    have w573381 := congrFun (congrArg Subtype.val w236722) ⟨τ, hτ⟩
    have hz : eval (w453003 M τ) (homogeneousComponent j (Φ c)) = 0 := w573381
    rw [hz, mul_zero]

end w439130.w611278
