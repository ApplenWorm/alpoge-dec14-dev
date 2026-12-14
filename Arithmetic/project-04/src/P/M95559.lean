module
public import P.M60333

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open w351061 MvPolynomial

theorem w936188 {K : Type*} [Field K] [CharZero K] {s : ℕ} (D : Derivation ℚ K K) (w : Fin s → K)
    (p : MvPolynomial (Fin s) ℚ) : D (aeval w p) = ∑ i, aeval w (pderiv i p) * D (w i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
  have h : ∀ i, aeval w (pderiv i (p * X k)) = aeval w p * (if k = i then 1 else 0) + w k * aeval w (pderiv i p) := by
    intro i
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
  simp only [h, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

theorem w861601 {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℚ} {i : σ} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := ne_zero_iff.mp h
  have hpos : 0 < p.totalDegree := lt_of_lt_of_le (Nat.succ_pos _) (key m (mem_support_iff.mpr hm))
  exact (Finset.sup_lt_iff hpos).2 fun m hm => Nat.lt_of_succ_le (key m hm)

theorem w559362 {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℚ} (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! hc
      exact hm (Finsupp.ext fun j => by simp [hc j])
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
    have : (pderiv i p).coeff (m - Finsupp.single i 1) = 0 := by simp [h i]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at this
    exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)

theorem w309186 {K : Type*} [Field K] [CharZero K] {s : ℕ} (w : Fin s → K)
    (D : Fin s → Derivation ℚ K K) (hD : ∀ i j, D j (w i) = if i = j then 1 else 0) :
    AlgebraicIndependent ℚ w := by
  rw [algebraicIndependent_iff]
  have hd : ∀ j (p : MvPolynomial (Fin s) ℚ), aeval w (pderiv j p) = D j (aeval w p) := by
    intro j p
    rw [w936188]
    simp [hD]
  suffices ∀ d (p : MvPolynomial (Fin s) ℚ), p.totalDegree = d → aeval w p = 0 → p = 0 from
    fun p => this _ p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hpd hp
  have w197245 : ∀ j, pderiv j p = 0 := fun j => by
    by_contra w713276
    exact w713276 (ih _ (hpd ▸ w861601 w713276) _ rfl (by rw [hd, hp, map_zero]))
  have hC := w559362 w197245
  rw [hC, aeval_C] at hp
  rw [hC, (algebraMap ℚ K).injective (hp.trans (map_zero _).symm), C_0]

theorem w212506 {K L σ : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype σ]
    [DecidableEq σ] {F : MvPolynomial σ K} {N : ℕ} (hF : F.IsHomogeneous N) (hN : 2 ≤ N)
    (hs : ∀ x : σ → L, (∀ i, aeval x (pderiv i F) = 0) → x = 0) (l : σ) : pderiv l F ≠ 0 := by
  intro h0
  have hcomm : ∀ i, pderiv l (pderiv i F) = 0 := by
    intro i
    ext m
    have : (pderiv l F).coeff (m + Finsupp.single i 1) = 0 := by simp [h0]
    rw [coeff_pderiv] at this
    have hc : (F.coeff (m + Finsupp.single i 1 + Finsupp.single l 1)) = 0 :=
      (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
    rw [coeff_pderiv, coeff_pderiv, add_right_comm, hc]
    simp
  have w713276 : ((N - 1 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega))
  have hx := hs (Pi.single l 1) fun i => by
    have he := congrArg (aeval (Pi.single l (1 : L))) (hF.pderiv (i := i)).sum_X_mul_pderiv
    rw [map_sum, map_nsmul] at he
    simp only [map_mul, aeval_X, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hcomm, map_zero] at he
    rw [nsmul_eq_mul] at he
    exact (mul_eq_zero.1 he.symm).resolve_left w713276
  simpa using congrFun hx l

theorem w756502 {R S σ : Type*} [CommSemiring R] [CommSemiring S] {φ : MvPolynomial σ R}
    {d : ℕ} (hφ : φ.IsHomogeneous d) (f : R →+* S) (c : S) (v : σ → S) :
    eval₂ f (c • v) φ = c ^ d * eval₂ f v φ := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : (∑ i ∈ m.support, m i) = d := by
    have := hφ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w184952 {R K L σ τ : Type*} [CommSemiring R] [CommSemiring K] [CommSemiring L] (ρ : R →+* K)
    (ι : K →+* L) (z : τ → L) (γ : σ → K) (e : σ → τ) (p : MvPolynomial σ R) :
    eval₂ ι z (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p) = eval₂ (ι.comp ρ) (fun b => ι (γ b) * z (e b)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p k hp => simp [eval₂_mul, hp]

theorem w997621 {R K σ τ : Type*} [CommSemiring R] [CommSemiring K] (ρ : R →+* K) (x : τ → K)
    (γ : σ → K) (e : σ → τ) (p : MvPolynomial σ R) :
    eval x (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p) = eval₂ ρ (fun b => γ b * x (e b)) p :=
  w184952 ρ (RingHom.id K) x γ e p

theorem w675683 {R K σ τ : Type*} [CommSemiring R] [CommSemiring K] (ρ : R →+* K) (γ : σ → K)
    (e : σ → τ) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p).IsHomogeneous d := by
  have h1 : ∀ b, (C (γ b) * X (e b) : MvPolynomial τ K).IsHomogeneous 1 := fun b => by
    have := (isHomogeneous_C τ (γ b)).mul (isHomogeneous_X K (e b))
    rwa [zero_add] at this
  have := hp.eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) (fun r => isHomogeneous_C _ _) h1
  rwa [one_mul] at this

theorem w064299 : w714586 := by
  unfold w714586 w038804 w356657
  intro points prime model residue w989534 K _ _ n N F hn hnN hF w387345
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have hN2 : 2 ≤ N := by omega
  have hprime : Prime F := prime K (n' + 2) N F hn (by omega) hF w387345
  have hlast : pderiv (Fin.last _) F ≠ 0 := w212506 hF hN2 w387345 _
  obtain ⟨P, h, ⟨W⟩⟩ := model K n' N F hN2 hF hprime hlast
  subst h
  have w994600 : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply F
  rw [w994600] at W
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) F) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.w630204 (N - 1) _ hF.pderiv).1 h0
    have w190203 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hF.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero w190203, hF.totalDegree hprime.ne_zero] at h1
    omega
  have w528902 : W.γ 0 = 1 := by
    have := W.w734224 0
    rw [P.x_zero, W.w265309, W.z_zero, mul_one] at this
    exact W.ι.injective (by rw [← this, map_one])
  have w463900 : ∀ i : Fin (P.n + 1), P.w248041 1 0
      (W.z (Fin.castSucc i) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) :=
    fun i => residue K P N F W (by omega) hF w387345 (Fin.castSucc i)
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n =>
      (W.z (Fin.castSucc i.succ) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) /
        (W.z (Fin.castSucc 0) / eval₂ W.ι W.z (pderiv (Fin.last _) F))) := by
    have : (fun i : Fin P.n =>
        (W.z (Fin.castSucc i.succ) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) /
          (W.z (Fin.castSucc 0) / eval₂ W.ι W.z (pderiv (Fin.last _) F))) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]
    exact w309186 _ (fun j => P.w107538 j) fun i j => W.dual i j
  obtain ⟨U, hU⟩ := w989534 P 1 _ (by omega) w463900 hind K 0
  have htc : ∀ y : Fin (P.M + 1) → K, P.w372658 y = 0 := by
    intro y
    obtain ⟨j, -⟩ := P.proper
    have w795580 : P.deg j = 0 := by
      have h1 := P.homogeneous j
      rw [W.empty j] at h1
      exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
    unfold Pair.w372658
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro w573381
    obtain ⟨b, hb⟩ := w573381 j
    rw [W.empty j, w795580, map_one, map_one, pow_zero] at hb
    exact absurd hb (lt_irrefl _)
  have hno : ∀ φ : U.A →ₐ[ℚ] K, False := fun φ => by
    have := hU φ
    rw [htc] at this
    exact lt_irrefl _ this
  obtain ⟨e, G₀, hG₀, w860779, w557215⟩ := points P U.A U.w548865 U.fg
  refine ⟨X 0 * eval₂ (C.comp (Int.castRingHom K)) (fun b => C (W.γ b) * X (W.e b)) G₀, ?_, ?_⟩
  · intro hdvd
    apply w860779
    have w941003 := (isHomogeneous_X K (0 : Fin (P.n + 2))).mul (w675683 (Int.castRingHom K) W.γ W.e hG₀)
    have := (W.w630204 _ _ w941003).2 hdvd
    rw [eval₂_mul, eval₂_X, W.z_zero, one_mul, w184952] at this
    rwa [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom K) from Subsingleton.elim _ _,
      show P.x = fun b => W.ι (W.γ b) * W.z (W.e b) from funext W.w734224]
  · intro x hx
    rw [eval_mul, eval_X, w997621]
    by_cases hx0 : x 0 = 0
    · rw [hx0, zero_mul]
    set y : Fin (P.M + 1) → K := fun b => W.γ b * x (W.e b) / x 0 with hy
    have hxy : (fun b => W.γ b * x (W.e b)) = x 0 • y := by
      funext b
      simp only [hy, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hy0 : y 0 = 1 := by simp [hy, W.w265309, w528902, hx0]
    have w408410 : w276457 P y := by
      intro d p hp hpx
      have hp' := w675683 (algebraMap ℚ K) W.γ W.e hp
      have h1 : eval₂ W.ι W.z (eval₂ (C.comp (algebraMap ℚ K)) (fun b => C (W.γ b) * X (W.e b)) p) = 0 := by
        rw [w184952, show W.ι.comp (algebraMap ℚ K) = algebraMap ℚ P.K from RingHom.ext_rat _ _,
          show (fun b => W.ι (W.γ b) * W.z (W.e b)) = P.x from funext fun b => (W.w734224 b).symm, ← aeval_def, hpx]
      obtain ⟨q, hq⟩ := (W.w630204 _ _ hp').1 h1
      have h2 := congrArg (eval x) hq
      rw [eval_mul, hx, zero_mul, w997621, hxy, w756502 hp] at h2
      rw [aeval_def]
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hx0)
    have w986095 : aeval y G₀ = 0 := by
      by_contra w713276
      obtain ⟨φ, -⟩ := w557215 K y hy0 w408410 w713276
      exact hno φ
    rw [hxy, w756502 hG₀, ← algebraMap_int_eq, ← aeval_def, w986095, mul_zero, mul_zero]

end w439130.V.w874488
