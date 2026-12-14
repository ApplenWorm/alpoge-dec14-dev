import P.M45419
import P.M41531
import P.M94485
import P.M41558

noncomputable section

open MvPolynomial

namespace w439130.w772194.v782823

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : v748001 n}

omit [Field K] [Algebra k K] in
theorem w197268 (P : Polynomial (MvPolynomial (Fin n) k)) :
    (w379750 P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective
    (MvPolynomial.map_injective _ (algebraMap k ℂ).injective) P

theorem w568229 (w512847 : w744866 ξ t Δ Z) {Q : Polynomial (MvPolynomial (Fin n) k)}
    (hQ : Q.natDegree < Z.eqn.natDegree) (h0 : w492717 ξ t Q = 0) : Q = 0 := by
  obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := w512847
  rw [hP, w197268] at hQ
  exact Polynomial.eq_zero_of_dvd_of_natDegree_lt ((hdvd Q).1 h0) hQ

theorem w423496 (w512847 : w744866 ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  intro h
  have hC : Polynomial.C Δ = 0 :=
    w568229 w512847 (by rw [Polynomial.natDegree_C]; exact Z.degree_pos)
      (by rw [w293528]; exact h)
  apply Z.w176771
  rw [w512847.1, Polynomial.C_eq_zero.1 hC, map_zero]

omit [Algebra k ℂ] in
theorem w705785 {κ : Type} {g : κ → K} {f D : K} (hD : D ≠ 0)
    (h : w685947 k (fun l => D * g l) (f * D)) : w685947 k g f := by
  intro O hO
  obtain ⟨l, hl⟩ := h O hO
  refine ⟨l, ?_⟩
  simp only [map_mul] at hl
  have w573381 : O.valuation D ≠ 0 := by simpa using hD
  rw [mul_comm (O.valuation D)] at hl
  exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 w573381)).1 hl

omit [Algebra k ℂ] [Field K] [Algebra k K] in
theorem w840728 (y : v506607 n) (j : ℕ) :
    (1 + w142498 y) ^ j ≤ ((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 y : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
  set a : Fin (n + 1) → ℝ := fun l => ‖(Fin.cons 1 y : Fin (n + 1) → ℂ) l‖ ^ 2 with ha
  have hsum : 1 + w142498 y = ∑ l, a l := by
    simp [ha, Fin.sum_univ_succ, w142498]
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have h1 : ∑ l, a l ≤ ((n : ℝ) + 1) * a l₀ := by
    have := Finset.sum_le_card_nsmul Finset.univ a (a l₀) fun l _ => hl₀ l (Finset.mem_univ l)
    simpa [nsmul_eq_mul] using this
  have h0 : 0 ≤ ∑ l, a l := Finset.sum_nonneg fun l _ => by positivity
  have h2 : a l₀ ^ j ≤ ∑ l, a l ^ j :=
    Finset.single_le_sum (f := fun l => a l ^ j) (fun l _ => by positivity) (Finset.mem_univ l₀)
  rw [hsum]
  calc (∑ l, a l) ^ j ≤ (((n : ℝ) + 1) * a l₀) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = ((n : ℝ) + 1) ^ j * a l₀ ^ j := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

def w343923 : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 MvPolynomial.X

omit [Algebra k ℂ] in
theorem w108595 (ξ : Fin n → K) (l : Fin (n + 1)) :
    aeval ξ (w343923 (k := k) l) = (Fin.cons 1 ξ : Fin (n + 1) → K) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [w343923]

omit [Field K] [Algebra k K] in
theorem w519709 (y : v506607 n) (l : Fin (n + 1)) :
    eval y (map (algebraMap k ℂ) (w343923 (k := k) l)) =
      (Fin.cons 1 y : Fin (n + 1) → ℂ) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [w343923]

omit [Field K] [Algebra k K] in
theorem w314220 {m : ℕ} (c : Fin m → ℂ) (F : Fin m → Polynomial (MvPolynomial (Fin n) k))
    (p : v506607 n × ℂ) :
    w021680 (∑ a, Polynomial.C (MvPolynomial.C (c a)) * w379750 (F a)) p =
      ∑ a, c a * w765188 p (F a) := by
  simp [w021680, Polynomial.eval₂_finsetSum, w426176]

theorem w458128 {M : ℕ} {x : Fin (M + 1) → K} {C : Cone (M + 1) n} {u : w045503 C Z}
    (w634891 : w956144) (hL : w280005 x ξ t Δ u) {m : ℕ} (c : Fin m → ℂ)
    (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.w715738,
      ‖∑ a, c a * w765188 p (F a)‖ ^ 2 * w142498 (u.v779970 p) ^ E ≤ B * (1 + w142498 p.1) ^ j)
    (a : Fin m) : w884518 k x ξ E j (w492717 ξ t (F a)) := by
  obtain ⟨w512847, he, hX⟩ := hL
  choose X w883988 w944510 using hX
  intro b
  have w113497 := w634891 k K (Fin (n + 1)) (Fin m) n ξ t Δ Z c (fun a => F a * X b ^ E)
    (fun l => Polynomial.C (Δ ^ E * w343923 l ^ j)) (B * ((n : ℝ) + 1) ^ j) w512847 hc ?_ a
  · refine w705785 (pow_ne_zero E (w423496 w512847)) ?_
    have hg : (fun l => w492717 ξ t (Polynomial.C (Δ ^ E * w343923 l ^ j))) =
        fun l => aeval ξ Δ ^ E * (Fin.cons 1 ξ : Fin (n + 1) → K) l ^ j := by
      funext l
      rw [w293528, map_mul, map_pow, map_pow, w108595]
    have hf : w492717 ξ t (F a * X b ^ E) = w492717 ξ t (F a) * x b ^ E * aeval ξ Δ ^ E := by
      rw [← w916771, map_mul, map_pow, w916771, w916771, w944510 b]
      ring
    rw [hg, hf] at w113497
    exact w113497
  · intro p hp
    set D := eval p.1 Z.w739387
    have hD : D ≠ 0 := hp.2
    have w982313 : w765188 p (X b) = u.v779970 p b * D := by
      rw [w426176, ← w883988 b]
      simp only [w045503.v779970, v748001.v455516, he, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * w021680 (w379750 (F a * X b ^ E)) p =
        (∑ a, c a * w765188 p (F a)) * (u.v779970 p b * D) ^ E := by
      simp only [← w426176, map_mul, map_pow, w982313, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => w021680 (w379750 (Polynomial.C (Δ ^ E * w343923 l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← w426176, w318453, map_mul, map_pow, map_pow, ← w512847.1, map_mul, map_pow,
        map_pow,
        w519709]
    rw [hsum, hG]
    set σ := ∑ a, c a * w765188 p (F a)
    set Y := u.v779970 p
    have hn : w142498 (fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j) =
        (‖D‖ ^ 2) ^ E * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
      simp only [w142498, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      ring
    have hl : ‖σ * (Y b * D) ^ E‖ ^ 2 = ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E := by
      rw [norm_mul, norm_pow, norm_mul]
      ring
    rw [hn, hl]
    have w099323 : ‖Y b‖ ^ 2 ≤ w142498 Y :=
      Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
    have w539633 := hb p hp
    have hpos : 0 < (1 + w142498 p.1) ^ j := by
      have : 0 ≤ w142498 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + w142498 p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * w142498 Y ^ E := by
        have : 0 ≤ w142498 Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * w142498 Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w099323 E) (by positivity)
        _ ≤ B * (1 + w142498 p.1) ^ j := w539633
        _ ≤ _ := mul_le_mul_of_nonneg_left (w840728 p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end w439130.w772194.v782823

namespace w439130.w772194

open v782823 in
theorem w533254 : w631774 := by
  intro w634891 k K _ _ _ _ n M x C ξ t Δ Z u E j r S hL hS hbound
  obtain ⟨m, c, F, hc, w045178, hFc⟩ := v008883 k S
  have w512847 := hL.1
  set d := Z.eqn.natDegree
  have w795580 : ∀ i a, F i a ∈ Polynomial.degreeLT (MvPolynomial (Fin n) k) d := by
    intro i a
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro N hN
    exact hFc i a N (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hbound i).1 hN))
  let A : Set (Polynomial (MvPolynomial (Fin n) k)) :=
    Set.range fun ia : Fin r × Fin m => F ia.1 ia.2
  have hinj : ∀ Q ∈ Submodule.span k A, w492717 ξ t Q = 0 → Q = 0 := by
    intro Q hQ h0
    have hQ' : Q ∈ (Polynomial.degreeLT (MvPolynomial (Fin n) k) d).restrictScalars k := by
      refine Submodule.span_le.2 ?_ hQ
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact w795580 i a
    by_contra w713276
    have hlt : Q.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt w713276).2 (Polynomial.mem_degreeLT.1 hQ')
    exact w713276 (w568229 w512847 hlt h0)
  have w477261 : ∀ i, S i ∈ Submodule.span ℂ (w379750 '' A) := by
    intro i
    rw [w045178 i]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [w096877]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i a, ⟨(i, a), rfl⟩, rfl⟩)
  obtain ⟨s, hs, hsA⟩ := v918387 ξ t A (Set.finite_range _) hinj S hS w477261
  refine ⟨s, hs, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hsa⟩ := hsA a
  rw [hsa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine w458128 w634891 hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [w045178 i, w314220] at this

end w439130.w772194
