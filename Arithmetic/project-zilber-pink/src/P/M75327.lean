import Mathlib
import P.M36900

set_option autoImplicit false
noncomputable section
namespace w581521.w873567
open MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section w068457
variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R}
  {δ : σ → Derivation ℂ R R} {𝔇 : MvPolynomial σ ℂ} {d : ℕ} [DecidableEq σ]
theorem w752341 (i : σ) (l : List σ) (r : R) : w247045 x δ 𝔇 (i :: l) r =
    δ i (w247045 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) * w247045 x δ 𝔇 l r := by
  simp only [w247045, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem w491625 (r : R) : w247045 x δ 𝔇 [] r = r := rfl

theorem w586057 (h : w283858 V x δ 𝔇 d) (i : σ) (n : ℕ) : x i ^ n ∈ V n := by
  induction n with
  | zero => simpa using h.w779923.1
  | succ n ih => rw [pow_succ]; exact h.w779923.2.2 n 1 _ ih _ (h.w779923.2.1 i)

theorem w564750 (h : w283858 V x δ 𝔇 d) (μ : σ →₀ ℕ) (s : Finset σ) : ∏ i ∈ s, x i ^ μ i ∈ V (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.w779923.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact h.w779923.2.2 _ _ _ (w586057 h a _) _ ih

theorem w637045 (h : w283858 V x δ 𝔇 d) (μ : σ →₀ ℕ) (c : ℂ) : aeval x (monomial μ c) ∈ V μ.degree := by
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have := w564750 h μ μ.support
  rw [Finsupp.degree_apply]
  simpa [Finsupp.prod] using this

theorem w830032 (h : w283858 V x δ 𝔇 d) (i : σ) : aeval x (pderiv i 𝔇) ∈ V d := by
  classical
  rw [as_sum 𝔇, map_sum, map_sum]
  refine Submodule.sum_mem _ fun v w573381 => ?_
  rw [pderiv_monomial]
  by_cases w731994 : v i = 0
  · simp [w731994]
  · have w795580 : v.degree = d + 1 := by
      have := h.w396367.1 (mem_support_iff.mp w573381)
      rw [Finsupp.degree_eq_weight_one]; exact this
    have hle : Finsupp.single i 1 ≤ v := by
      rw [Finsupp.single_le_iff]; omega
    have : (v - Finsupp.single i 1).degree = d := by
      have h2 : (v - Finsupp.single i 1) + Finsupp.single i 1 = v := tsub_add_cancel_of_le hle
      have h3 := congrArg Finsupp.degree h2
      rw [map_add, Finsupp.degree_single, w795580] at h3
      omega
    rw [← this]
    exact w637045 h _ _

theorem w586706 (h : w283858 V x δ 𝔇 d) (l : List σ) : ∀ k, ∀ r ∈ V k, w247045 x δ 𝔇 l r ∈ V (k + l.length * d) := by
  induction l with
  | nil => intro k r hr; simpa [w491625] using hr
  | cons i l ih =>
    intro k r hr
    rw [w752341]
    have h1 := (h.w107538 i).1 _ _ (ih k r hr)
    have h2 := h.w779923.2.2 _ _ _ (w830032 h i) _ (ih k r hr)
    have e1 : k + (i :: l).length * d = k + l.length * d + d := by simp [List.length_cons]; ring
    have e2 : k + (i :: l).length * d = d + (k + l.length * d) := by simp [List.length_cons]; ring
    refine Submodule.sub_mem _ (e1 ▸ h1) ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (e2 ▸ h2)

theorem w561085 (h : w283858 V x δ 𝔇 d) {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (w513829 : w632181 V x δ 𝔇 ev O) (y : A) (l : List σ) :
    ∀ i k, ∀ r ∈ V k, r ∈ O y (i + l.length) → w247045 x δ 𝔇 l r ∈ O y i := by
  induction l with
  | nil => intro i k r _ hr; simpa [w491625] using hr
  | cons a l ih =>
    intro i k r hrk hr
    have e1 : i + (a :: l).length = i + 1 + l.length := by simp; ring
    rw [e1] at hr
    have h1 : w247045 x δ 𝔇 l r ∈ O y (i + 1) := ih (i + 1) k r hrk hr
    rw [w752341]
    exact (O y i).sub_mem ((w513829.w107538 y i _ _ (w586706 h l k r hrk)).1 h1 a)
      ((O y i).mul_mem_left _ ((w513829.ord y).2 i _ h1).1)

theorem w880571 {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (w513829 : w632181 V x δ 𝔇 ev O) (y : A) (t : ℕ) : ∀ i, ∀ r ∈ O y (i + t), r ∈ O y i := by
  induction t with
  | zero => intro i r hr; simpa using hr
  | succ t ih =>
    intro i r hr
    exact ih i r ((w513829.ord y).2 (i + t) r (by simpa [Nat.add_assoc] using hr)).1

theorem w883167 (h : w283858 V x δ 𝔇 d) {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (w513829 : w632181 V x δ 𝔇 ev O) (y : A) (hy : ev y 1 (aeval x 𝔇) ≠ 0) (j k : ℕ) (r : R) (hr : r ∈ V k)
    (hz : ∀ l : List σ, l.length < j → ev y 1 (w247045 x δ 𝔇 l r) = 0) : r ∈ O y j := by
  have key : ∀ s, ∀ l : List σ, l.length + s ≤ j → w247045 x δ 𝔇 l r ∈ O y s := by
    intro s
    induction s with
    | zero => intro l _; rw [(w513829.ord y).1]; exact Submodule.mem_top
    | succ s ih =>
      intro l hl
      have hg := w586706 h l k r hr
      refine (w513829.w107538 y s _ _ hg).2 hy (hz l (by omega)) (fun i => ?_)
      have h1 := ih (i :: l) (by simp; omega)
      have h2 := ih l (by omega)
      rw [w752341] at h1
      have : δ i (w247045 x δ 𝔇 l r) = (δ i (w247045 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) *
          w247045 x δ 𝔇 l r) + ((l.length : R) * aeval x (pderiv i 𝔇)) * w247045 x δ 𝔇 l r := by ring
      rw [this]
      exact (O y s).add_mem h1 ((O y s).mul_mem_left _ h2)
  simpa [w491625] using key j [] (by simp)

theorem w094949 (h : w283858 V x δ 𝔇 d) (φ : R →ₐ[ℂ] ℂ) (hφ : φ (aeval x 𝔇) ≠ 0) : ∃ i, φ (x i) ≠ 0 := by
  by_contra w264725
  push Not at w264725
  apply hφ
  rw [show φ (aeval x 𝔇) = (φ.comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
  simp only [w264725]
  show MvPolynomial.eval (fun _ => (0 : ℂ)) 𝔇 = 0
  rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq]
  exact h.w396367.1.coeff_eq_zero (by simp)

theorem w351640 (j L k d : ℕ) (hL : L < j) : (j - L) * d + (k + L * d) = k + j * d := by
  obtain ⟨u, rfl⟩ : ∃ u, j = L + u := ⟨j - L, by omega⟩
  rw [Nat.add_sub_cancel_left]
  ring
end w068457

theorem w006483 {A : Type} (T : Finset A) (N : ℕ) (hT : T.card ≤ N) (ι : A → ℕ) (hι : ∀ b ∈ T, ι b < N)
    (hinj : ∀ b ∈ T, ∀ b' ∈ T, ι b = ι b' → b = b') (v : A → A → ℂ) (w573381 : ∀ b ∈ T, v b b ≠ 0) :
    ∃ s ∈ Finset.range (N * N + 1), ∀ b' ∈ T, ∑ b ∈ T, v b' b * (s : ℂ) ^ ι b ≠ 0 := by
  classical
  let p : A → Polynomial ℂ := fun b' => ∑ b ∈ T, Polynomial.C (v b' b) * Polynomial.X ^ ι b
  have hp0 : ∀ b' ∈ T, p b' ≠ 0 := by
    intro b' hb' h0
    have := congrArg (fun q => Polynomial.coeff q (ι b')) h0
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single b'] at this
    · simp at this; exact w573381 b' hb' this
    · intro b hb w713276; rw [if_neg]; intro heq; exact w713276 (hinj b hb b' hb' heq.symm)
    · intro hn; exact absurd hb' hn
  have w795580 : ∀ b' ∈ T, (p b').natDegree ≤ N := fun b' _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun b hb => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_of_lt (hι b hb)))
  have heval : ∀ (s : ℕ) b', (p b').eval (s : ℂ) = ∑ b ∈ T, v b' b * (s : ℂ) ^ ι b := by
    intro s b'; simp [p, Polynomial.eval_finset_sum]
  by_contra w264725
  push Not at w264725
  have hmaps : Set.MapsTo (fun s : ℕ => (s : ℂ)) (Finset.range (N * N + 1) : Set ℕ)
      (T.biUnion fun b' => (p b').roots.toFinset : Set ℂ) := by
    intro s hs
    obtain ⟨b', hb', h0⟩ := w264725 s hs
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    exact ⟨b', hb', (Polynomial.mem_roots (hp0 b' hb')).mpr (by simp only [Polynomial.IsRoot, heval, h0])⟩
  have hcard := Finset.card_le_card_of_injOn _ hmaps (fun a _ b _ h => Nat.cast_injective h)
  have h2 : (T.biUnion fun b' => (p b').roots.toFinset).card ≤ N * N := by
    calc _ ≤ ∑ b' ∈ T, ((p b').roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ b' ∈ T, N := Finset.sum_le_sum fun b' hb' =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (w795580 b' hb'))
      _ = T.card * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right _ hT
  simp at hcard
  omega

theorem w749917 : w230998 := by
  intro e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d hR N
  classical
  let M : ℕ := (N * N + 1) ^ N
  refine ⟨(N : ℝ) * M, ?_⟩
  intro A ev O T n P B k F j w513829 hT hn hP hS hb
  have w601594 : ∀ b ∈ T, ∃ l : List (Fin (e + 1)), l.length < j ∧ ev b 1 (w247045 x δ 𝔇 l F) ≠ 0 := by
    intro b w108647
    by_contra hc
    push Not at hc
    exact (hb b w108647).2 (w883167 hR w513829 b (hb b w108647).1 j k F hS.1 hc)
  have w329077 : ∀ b ∈ T, ∃ i, ev b 1 (x i) ≠ 0 := fun b w108647 => w094949 hR (ev b 1) (hb b w108647).1
  choose! lb hlb using w601594
  choose! ib hib using w329077
  let t : A → R := fun b => x (ib b) ^ ((j - (lb b).length) * d) * v847465 x δ 𝔇 n (lb b) F
  let ι : A → ℕ := fun b => if hb' : b ∈ T then (T.equivFin ⟨b, hb'⟩ : ℕ) else 0
  have hι : ∀ b ∈ T, ι b < N := fun b hb' => by
    simp only [ι, dif_pos hb']
    exact lt_of_lt_of_le (Fin.is_lt _) hT
  have hinj : ∀ b ∈ T, ∀ b' ∈ T, ι b = ι b' → b = b' := by
    intro b hb1 b' hb2 w917417
    simp only [ι, dif_pos hb1, dif_pos hb2] at w917417
    have := T.equivFin.injective (Fin.ext w917417)
    simpa using this
  have w825371 : ∀ b ∈ T, ev b 1 (v847465 x δ 𝔇 n (lb b) F) ≠ 0 := by
    intro b w108647
    simp only [v847465, map_smul, smul_eq_mul]
    refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) ?_) (hlb b w108647).2
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  have w573381 : ∀ b ∈ T, ev b 1 (t b) ≠ 0 := by
    intro b w108647
    simp only [t, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hib b w108647)) (w825371 b w108647)
  obtain ⟨s, hs, w941848⟩ := w006483 T N hT ι hι hinj (fun b' b => ev b' 1 (t b)) w573381
  have hsle : s ≤ N * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have w023473 : ∀ b ∈ T, v847465 x δ 𝔇 n (lb b) F ∈ V (k + (lb b).length * d) := fun b _ =>
    Submodule.smul_mem _ _ (w586706 hR (lb b) k F hS.1)
  have htV : ∀ b ∈ T, t b ∈ V (k + j * d) := by
    intro b w108647
    have := hR.w779923.2.2 _ _ _ (w586057 hR (ib b) ((j - (lb b).length) * d)) _ (w023473 b w108647)
    rwa [w351640 j _ k d (hlb b w108647).1] at this
  let G : R := ∑ b ∈ T, ((s ^ ι b : ℕ) : R) * t b
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun b w108647 => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (htV b w108647)
  · show (w399938 x w048350).IsIntegralElem G
    refine Finset.sum_induction _ (fun r => (w399938 x w048350).IsIntegralElem r)
      (fun a b ha hb => RingHom.IsIntegralElem.add _ ha hb) ?_ (fun b w108647 => ?_)
    · simpa using (w399938 x w048350).isIntegralElem_map (x := 0)
    · have h1 : (w399938 x w048350).IsIntegralElem ((s ^ ι b : ℕ) : R) := by
        simpa using (w399938 x w048350).isIntegralElem_map (x := ((s ^ ι b : ℕ) : MvPolynomial (Fin (e + 1)) w048350))
      have h2 : (w399938 x w048350).IsIntegralElem (x (ib b) ^ ((j - (lb b).length) * d)) := by
        have := (w399938 x w048350).isIntegralElem_map (x := (X (ib b) ^ ((j - (lb b).length) * d) :
          MvPolynomial (Fin (e + 1)) w048350))
        simpa [w399938] using this
      have h3 : (w399938 x w048350).IsIntegralElem (v847465 x δ 𝔇 n (lb b) F) := (hS.2 (lb b)).1
      exact RingHom.IsIntegralElem.mul _ h1 (RingHom.IsIntegralElem.mul _ h2 h3)
  · intro τ χ hχ
    have w076856 : 0 ≤ Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by positivity
    have w220495 : ∀ b ∈ T, ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ ≤
        M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := by
      intro b w108647
      have hl := (hlb b w108647).1
      have w023337 := (hS.2 (lb b)).2 τ χ hχ
      have hxi : ‖χ (x (ib b))‖ ≤ ‖χ ∘ x‖ := norm_le_pi_norm (χ ∘ x) (ib b)
      have hc : ((s ^ ι b : ℕ) : ℝ) ≤ M := by
        exact_mod_cast (Nat.pow_le_pow_left (by omega : s ≤ N * N + 1) _).trans
          (Nat.pow_le_pow_right (by omega) (le_of_lt (hι b w108647)))
      have eq : ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ =
          ((s ^ ι b : ℕ) : ℝ) * (‖χ (x (ib b))‖ ^ ((j - (lb b).length) * d) * ‖χ (v847465 x δ 𝔇 n (lb b) F)‖) := by
        simp only [t, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖χ (x (ib b))‖ ^ ((j - (lb b).length) * d) * ‖χ (v847465 x δ 𝔇 n (lb b) F)‖ ≤
          Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
        calc _ ≤ ‖χ ∘ x‖ ^ ((j - (lb b).length) * d) *
              (Real.exp (B + (lb b).length * P) * ‖χ ∘ x‖ ^ (k + (lb b).length * d)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxi _) w023337 (norm_nonneg _) (by positivity)
          _ = Real.exp (B + (lb b).length * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
              rw [← w351640 j _ k d hl, pow_add]; ring
          _ ≤ Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply Real.exp_le_exp.mpr
              have : ((lb b).length : ℝ) ≤ j := by exact_mod_cast le_of_lt hl
              nlinarith
      rw [eq]
      exact mul_le_mul hc h1 (by positivity) (by positivity)
    calc ‖χ G‖ = ‖∑ b ∈ T, χ (((s ^ ι b : ℕ) : R) * t b)‖ := by simp only [G, map_sum]
      _ ≤ ∑ b ∈ T, ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ T, (M : ℝ) * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := Finset.sum_le_sum w220495
      _ = T.card * (M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d))) := by simp
      _ ≤ N * (M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
      _ ≤ Real.exp (N * M) * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by have := Real.add_one_le_exp ((N : ℝ) * M); linarith) w076856
      _ = Real.exp ((N : ℝ) * M + B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
          rw [show ((N : ℝ) * M + B + j * P) = N * M + (B + j * P) by ring, Real.exp_add ((N : ℝ) * M) (B + j * P), mul_assoc]
  · intro b' hb'
    convert w941848 b' hb' using 1
    simp only [G, map_sum, map_mul, Nat.cast_pow, map_pow, map_natCast]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro y i hF
    refine Ideal.sum_mem _ fun b w108647 => ?_
    have hl := (hlb b w108647).1
    have h1 : w247045 x δ 𝔇 (lb b) F ∈ O y (i + (j - (lb b).length)) :=
      w561085 hR w513829 y (lb b) _ k F hS.1 (by rwa [show i + (j - (lb b).length) + (lb b).length = i + j by omega])
    have h2 := w880571 w513829 y _ i _ h1
    have h3 : v847465 x δ 𝔇 n (lb b) F ∈ O y i := by
      simp only [v847465]
      rw [Algebra.smul_def]
      exact (O y i).mul_mem_left _ h2
    exact (O y i).mul_mem_left _ ((O y i).mul_mem_left _ h3)

end w581521.w873567
