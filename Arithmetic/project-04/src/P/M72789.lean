module

public import P.M41801

@[expose] public section

open Finset Filter Topology

namespace w357961

open w043413

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : w724855} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem w451035.w725465 (hT : Integral T) (h : v949032 S T) : w451035 O S T := by
  obtain ⟨H, h⟩ := h.w097677
  have hH := zero_le_one.trans h.v207317
  refine w451035.w520727 hT (H + v596482 S) fun η hη => (O.w826954 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + v596482 S) * n) :=
    (w205747 hH n).trans (by gcongr; linarith [w271042 S])
  have h2 : v596482 (w857491 n S) ≤ Real.exp ((H + v596482 S) * n) := (w986462 n S).trans (by gcongr; linarith)
  exact (((h.w857491 n).mono h1).w414408 (fun x => (w995144 _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem w451035.trans (hU : Integral U) (h : w451035 O S T) (h' : w451035 O T U) : w451035 O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have w055743 : 0 ≤ b := Nat.cast_nonneg _
  refine w451035.w520727 hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (w724855.w855058.w267601 (w724855.w855058.v873474 (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨w177481, h, h'⟩ θ
  obtain ⟨J, w513829, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [w038163, Nat.cast_pow]
    exact w205747 w055743 n
  have key := w118812.v011456 (S' := fun j => w780338 (A j) (w857491 n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).w780338 (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans w177481
  have w833665 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have w018422 : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have w458178 : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right w513829 (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact w412451 (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right w513829 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem w451035.v391426 (h : w451035 O S T) (c : ℚ) : w451035 O (c • S) T := by
  refine fun η hη => w724855.w855058.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, w513829, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, w513829, A, e, W, fun x => ?_⟩
  have : w857491 n (c • S) x = c ^ n * w857491 n S x := by simp [w857491, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem w451035.w448415 (hU : Integral U) (h : v949032 S T) (h' : w451035 O T U) : w451035 O S U := by
  obtain ⟨q, hq, hT⟩ := w078311 T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := v949032.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (w451035.w725465 hT (h.trans h1)).trans hU (h'.v391426 q)

theorem w451035.w551437 (hU : Integral U) (h : w451035 O S T) (h' : v949032 T U) : w451035 O S U :=
  h.trans hU (w451035.w725465 hU h')

protected theorem w451035.w595371 (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : w451035 O S T) :
    w451035 O (w595371 S U) (w595371 T U) := by
  have hu := w271042 U
  refine fun η hη => (w724855.w855058.w267601 (h η hη) (K := 1 + v596482 U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, w513829, hA⟩ := hn θ
  have h1 := hA.w595371 (hU.w857491 n) fun z => (w995144 _ z).trans (w986462 n U)
  refine ⟨J, w513829, (h1.rename _ _ (w037212 n S U) (w037212 n T U)).mono ?_⟩
  have : v596482 U * n ≤ v596482 U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem w451035.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : w451035 O S T) :
    w451035 O (push f S) (push f T) := by
  refine fun η hη => w724855.w855058.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, w513829, hA⟩ := hn θ
  exact ⟨J, w513829, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem w451035.w857491 (h : w451035 O S T) (k : ℕ) : w451035 O (w857491 k S) (w857491 k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact w451035.w725465 (fun _ => ⟨1, by simp [w857491]⟩) (v949032.sub' (fun _ _ => Fin.elim0) fun _ => by simp [w857491])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (w724855.w855058.v563462 (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, w513829, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, w513829.trans_eq ?_, (hA.rename _ _ (w798291 n k S) (w798291 n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem w546032 {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, w118812 θ acc J H (w857491 l (w857491 m S)) T) (θ : ℝ) :
    w118812 θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (w857491 (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := w979757 l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := w118812.v011456 (θ := θ) (acc := 0) (S := w857491 (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * w857491 l (w857491 m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * w857491 r S x₀) (fun x => ?_) fun x₀ => (h _).v121055 (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, w038163, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, w573381⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, w573381])]
      simp

theorem w451035.w467303 (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      w451035 O (w857491 m S) (w595371 (w472680 (A := Fin J) univ) (w857491 m T))) : w451035 O S T := by
  have ht := w271042 T
  refine w451035.w520727 hT (v596482 T) fun η hη => ?_
  have w018422 : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, w513829, h⟩ := h _ w018422
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have w595136 : 0 ≤ N := by positivity
  refine ((w724855.w855058.v563462 (h _ w018422) (K := 4 * m) (by linarith)).v873474
    ((O.w826954 N).v873474 (O.w826954 (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨w177481, h⟩, w815254, w543778⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have w618577 : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have w652731 : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have w150941 : ∀ θ, w118812 θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (v596482 T * n)) (w857491 l (w857491 m S)) (w857491 n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : w186463 θ _ J' (w857491 l (w857491 m S)) (w595371 (w472680 (A := Fin l → Fin J) univ) (w857491 l (w857491 m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [w037212, Equiv.apply_symm_apply, w581390]
    have h2 : v596482 (w857491 l (w857491 m T)) ≤ Real.exp (v596482 T * (l * m : ℕ)) := by
      rw [w272604, w272604, ← pow_mul']
      exact w205747 ht _
    have h3 : w476846 (v596482 T ^ r) (w857491 l (w857491 m T)) (w857491 n T) := by
      simpa [hn] using (w019502 T l m).2.w214213 (w476846.w423846 hT h0 (w995144 T) (Nat.le_add_right _ r))
    refine ((h1.w108182 (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) w018422.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg w513829 l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (w205747 ht r) (Real.exp_pos _).le
  refine (w546032 w150941 θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (w652731.trans (w815254.trans (w604309 _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' w018422] at w543778
    refine (mul_le_mul_of_nonneg_right (w652731.trans (w543778.trans (w604309 _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem v412880.v974137.le {P : Type} {F : v412880 P} (hF : F.v974137 O) (hT : Integral T) (h0 : T ≠ 0) (h : w451035 O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (w156992 S y) ≤ F.val (w156992 T y) := hF S T y hS hT hS0 h0 h

end w357961
