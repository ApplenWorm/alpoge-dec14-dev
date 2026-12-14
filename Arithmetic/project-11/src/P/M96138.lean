import P.M50334
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem w005796 {α : Type*} {f : α → ℝ} (hf : (Function.mulSupport f).Finite)
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) (a : α) : ∏ᶠ b, f b ≤ f a := by
  classical
  have hs : Function.mulSupport f ⊆ ↑(insert a hf.toFinset) := by
    intro b hb
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Set.mem_insert_of_mem _ hb
  rw [finprod_eq_prod_of_mulSupport_subset f hs,
    ← Finset.mul_prod_erase _ f (Finset.mem_insert_self a _)]
  calc f a * ∏ b ∈ (insert a hf.toFinset).erase a, f b ≤ f a * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun b _ => h0 b) (fun b _ => h1 b)) (h0 a)
    _ = f a := mul_one _

theorem w467318 {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∏ᶠ b, f b ≤ 1 := by
  classical
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset) (by simp)]
    exact Finset.prod_le_one₀ (fun b _ => h0 b) (fun b _ => h1 b)
  · exact (finprod_of_infinite_mulSupport hf).le

theorem w109083 (v : FinitePlace F) (x : 𝓞 F) : v (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F v.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem w651578 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  exact norm_embedding_le_house x w.embedding

theorem w683140 (x : 𝓞 F) (hx : x ≠ 0) :
    1 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have hx' : (x : F) ≠ 0 := by simpa using hx
  have hp := prod_abs_eq_one hx'
  have hle : ∏ᶠ v : FinitePlace F, v (x : F) ≤ 1 :=
    w467318 (fun _ => apply_nonneg _ _) (fun v => w109083 v x)
  have h0 : 0 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
  calc (1 : ℝ) = _ := hp.symm
    _ ≤ _ := mul_le_of_le_one_right h0 hle

theorem w813553 (x : 𝓞 F) (hx : x ≠ 0) (v : FinitePlace F) :
    1 ≤ (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * v (x : F) := by
  have hx' : (x : F) ≠ 0 := by simpa using hx
  have hp := prod_abs_eq_one hx'
  have hle : ∏ᶠ v' : FinitePlace F, v' (x : F) ≤ v (x : F) :=
    w005796 (FinitePlace.hasFiniteMulSupport_int hx) (fun _ => apply_nonneg _ _)
      (fun v' => w109083 v' x) v
  have h0 : 0 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
  calc (1 : ℝ) = _ := hp.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hle h0

theorem w347088 (x : 𝓞 F) (hx : x ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d) {R : ℝ}
    (hR : 1 ≤ R) (hxR : ∀ w : InfinitePlace F, w (x : F) ≤ R) (w : InfinitePlace F)
    (hw : w (x : F) ≤ 1) : 1 ≤ w (x : F) * R ^ d := by
  classical
  subst hd
  have h1 := w683140 x hx
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at h1
  have w220781 : ∏ u ∈ Finset.univ.erase w, u (x : F) ^ u.mult ≤ R ^ Module.finrank ℚ F := by
    calc ∏ u ∈ Finset.univ.erase w, u (x : F) ^ u.mult ≤ ∏ u ∈ Finset.univ.erase w, R ^ u.mult :=
          Finset.prod_le_prod₀ (fun u _ => pow_nonneg (AbsoluteValue.nonneg u.1 _) _)
            (fun u _ => pow_le_pow_left₀ (AbsoluteValue.nonneg u.1 _) (hxR u) _)
      _ = R ^ ∑ u ∈ Finset.univ.erase w, u.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ R ^ ∑ u : InfinitePlace F, u.mult :=
          pow_le_pow_right₀ hR (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
      _ = R ^ Module.finrank ℚ F := by rw [InfinitePlace.sum_mult_eq]
  have w462571 : w (x : F) ^ w.mult ≤ w (x : F) :=
    pow_le_of_le_one (AbsoluteValue.nonneg w.1 _) hw InfinitePlace.mult_ne_zero
  calc (1 : ℝ) ≤ _ := h1
    _ ≤ w (x : F) * R ^ Module.finrank ℚ F :=
        mul_le_mul w462571 w220781
          (Finset.prod_nonneg fun u _ => pow_nonneg (AbsoluteValue.nonneg u.1 _) _)
          (AbsoluteValue.nonneg w.1 _)

theorem w874517 (x : 𝓞 F) (hx : x ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d)
    {R : ℝ} (hR : 0 ≤ R) (hxR : ∀ w : InfinitePlace F, w (x : F) ≤ R) (v : FinitePlace F) :
    1 ≤ R ^ d * v (x : F) := by
  subst hd
  have h1 := w813553 x hx v
  have w728137 : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ R ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, R ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _)
            (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) (hxR w) _)
      _ = R ^ Module.finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  exact h1.trans (mul_le_mul_of_nonneg_right w728137 (apply_nonneg _ _))

theorem w494918 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ w715702 B :=
  le_max_left _ _

theorem w112977 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ w715702 B := by
  unfold w715702
  refine le_max_of_le_right ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove f ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove j le_rfl

omit [NumberField F] in
theorem w639032 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (g : Fin q)
    (i : Fin N) (z : Fin N → 𝓞 F) : ∃ x : 𝓞 F, (x : F) = w577833 B g i (fun j => (z j : F)) :=
  ⟨∑ j, B g i j * z j, by
    rw [w577833, RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul]⟩

def w888533 (N d : ℕ) (H : ℝ) : ℝ :=
  N * H * (N * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1))

theorem w684778 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (g : Fin q)
    (hB : (B g).det ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (x : Fin N → F) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, w (w577833 B g i x) ≤ R) (j : Fin N) :
    w (x j) ≤ N * ((Nat.factorial N : ℝ) * w715702 B ^ N) ^ (d + 1) * R := by
  classical
  have w119855 := w494918 B
  have hP1 : 1 ≤ (Nat.factorial N : ℝ) * w715702 B ^ N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ w119855)
  let A : Matrix (Fin N) (Fin N) F := fun a b => ((B g a b : 𝓞 F) : F)
  have hA : ∀ (w' : InfinitePlace F) a b, w' (A a b) ≤ w715702 B := fun w' a b =>
    (w651578 w' _).trans (w112977 B g a b)
  have w557112 : A.det = (((B g).det : 𝓞 F) : F) := (RingHom.map_det (algebraMap (𝓞 F) F) (B g)).symm
  have w912086 : ∀ w' : InfinitePlace F, w' A.det ≤ (Nat.factorial N : ℝ) * w715702 B ^ N := by
    intro w'
    calc w' A.det ≤ (Fintype.card (Fin N)).factorial • w715702 B ^ Fintype.card (Fin N) :=
          Matrix.det_le (abv := w'.1) (hA w')
      _ = (Nat.factorial N : ℝ) * w715702 B ^ N := by rw [Fintype.card_fin, nsmul_eq_mul]
  have hadj : ∀ a b, w (A.adjugate a b) ≤ (Nat.factorial N : ℝ) * w715702 B ^ N := by
    intro a b
    rw [Matrix.adjugate_apply]
    have w023342 : ∀ k l, w.1 ((A.updateRow b (Pi.single a 1)) k l) ≤ w715702 B := by
      intro k l
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hl : l = a <;> simp [Pi.single_apply, hl] <;> linarith
      · exact hA w k l
    calc w (A.updateRow b (Pi.single a 1)).det
        ≤ (Fintype.card (Fin N)).factorial • w715702 B ^ Fintype.card (Fin N) :=
          Matrix.det_le (abv := w.1) w023342
      _ = (Nat.factorial N : ℝ) * w715702 B ^ N := by rw [Fintype.card_fin, nsmul_eq_mul]
  have w800715 : 1 ≤ w A.det * ((Nat.factorial N : ℝ) * w715702 B ^ N) ^ d := by
    by_cases h1 : w A.det ≤ 1
    · rw [w557112] at h1 ⊢
      exact w347088 ((B g).det) hB hd hP1
        (fun w' => by rw [← w557112]; exact w912086 w') w h1
    · push_neg at h1
      exact one_le_mul_of_one_le_of_one_le h1.le (one_le_pow₀ hP1)
  have w036682 : A.det * x j = ∑ k, A.adjugate j k * w577833 B g k x := by
    have h : A.adjugate.mulVec (A.mulVec x) = A.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    rfl
  have hsum : w (A.det * x j) ≤ N * ((Nat.factorial N : ℝ) * w715702 B ^ N * R) := by
    rw [w036682]
    calc w (∑ k, A.adjugate j k * w577833 B g k x) ≤ ∑ k, w (A.adjugate j k * w577833 B g k x) :=
          IsAbsoluteValue.abv_sum w.1 _ _
      _ = ∑ k, w (A.adjugate j k) * w (w577833 B g k x) :=
          Finset.sum_congr rfl fun k _ => AbsoluteValue.map_mul w.1 _ _
      _ ≤ ∑ _k : Fin N, (Nat.factorial N : ℝ) * w715702 B ^ N * R :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul (hadj j k) (hx k) (AbsoluteValue.nonneg w.1 _) (by linarith)
      _ = N * ((Nat.factorial N : ℝ) * w715702 B ^ N * R) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : w (A.det * x j) = w A.det * w (x j) := AbsoluteValue.map_mul w.1 _ _
  have hxj := AbsoluteValue.nonneg w.1 (x j)
  have w513159 : 0 ≤ ((Nat.factorial N : ℝ) * w715702 B ^ N) ^ d := pow_nonneg (by linarith) _
  calc w (x j) ≤ w (x j) * (w A.det * ((Nat.factorial N : ℝ) * w715702 B ^ N) ^ d) :=
        le_mul_of_one_le_right hxj w800715
    _ = ((Nat.factorial N : ℝ) * w715702 B ^ N) ^ d * w (A.det * x j) := by rw [hm]; ring
    _ ≤ ((Nat.factorial N : ℝ) * w715702 B ^ N) ^ d *
          (N * ((Nat.factorial N : ℝ) * w715702 B ^ N * R)) :=
        mul_le_mul_of_nonneg_left hsum w513159
    _ = N * ((Nat.factorial N : ℝ) * w715702 B ^ N) ^ (d + 1) * R := by ring

theorem w584291 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (g : Fin q)
    (hB : (B g).det ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (x : Fin N → F) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, w (w577833 B g i x) ≤ R) (g' : Fin q)
    (i : Fin N) : w (w577833 B g' i x) ≤ w888533 N d (w715702 B) * R := by
  have w152520 : 0 ≤ w715702 B := zero_le_one.trans (w494918 B)
  unfold w577833 w888533
  calc w (∑ j, ((B g' i j : 𝓞 F) : F) * x j) ≤ ∑ j, w (((B g' i j : 𝓞 F) : F) * x j) :=
        IsAbsoluteValue.abv_sum w.1 _ _
    _ = ∑ j, w ((B g' i j : 𝓞 F) : F) * w (x j) :=
        Finset.sum_congr rfl fun j _ => AbsoluteValue.map_mul w.1 _ _
    _ ≤ ∑ _j : Fin N, w715702 B * (N * ((Nat.factorial N : ℝ) * w715702 B ^ N) ^ (d + 1) * R) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul ((w651578 w _).trans (w112977 B g' i j))
            (w684778 B g hB hd w x hR hx j) (AbsoluteValue.nonneg w.1 _) w152520
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem w832001 {N : ℕ} (hN : 1 ≤ N) (d : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    1 ≤ w888533 N d H := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP1 : 1 ≤ (Nat.factorial N : ℝ) * H ^ N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ hH)
  unfold w888533
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hH)
    (one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hP1))

theorem w185402 {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) {H : ℝ} (hH : 1 ≤ H) :
    w888533 N d H ^ d ≤ Real.exp (6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : 0 ≤ Real.log H := Real.log_nonneg hH
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = N * H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le hN1 hH
  have hNX : (N : ℝ) ≤ X := hX ▸ le_mul_of_one_le_right (by linarith) hH
  have hfac : (Nat.factorial N : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have hP0 : 0 ≤ (Nat.factorial N : ℝ) * H ^ N :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hP : (Nat.factorial N : ℝ) * H ^ N ≤ X ^ N := by
    rw [hX, mul_pow]
    exact mul_le_mul_of_nonneg_right hfac (pow_nonneg (by linarith) _)
  have hC : w888533 N d H ≤ X ^ (2 + N * (d + 1)) := by
    unfold w888533
    rw [← hX]
    have h1 : ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1) ≤ (X ^ N) ^ (d + 1) :=
      pow_le_pow_left₀ hP0 hP _
    have h2 : (N : ℝ) * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1) ≤ X * (X ^ N) ^ (d + 1) :=
      mul_le_mul hNX h1 (pow_nonneg hP0 _) (by linarith)
    calc X * ((N : ℝ) * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1)) ≤ X * (X * (X ^ N) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = X ^ (2 + N * (d + 1)) := by rw [← pow_mul, pow_add, pow_two]; ring
  have w237984 : X ≤ Real.exp (N + Real.log H) := by
    rw [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < H), hX]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (N : ℝ)]) (by linarith)
  have w819175 : 0 ≤ w888533 N d H := zero_le_one.trans (w832001 (by omega) d hH)
  have w354342 : ((d * (2 + N * (d + 1)) : ℕ) : ℝ) * (N + Real.log H) ≤
      6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H) := by
    push_cast
    have w446003 : (N : ℝ) ≤ N * d := le_mul_of_one_le_right (by linarith) w110546
    have h2 : (2 : ℝ) ≤ N * d := by nlinarith
    have e1 : (2 : ℝ) + N * (d + 1) ≤ 3 * N * d := by nlinarith
    have e2 : (N : ℝ) + Real.log H ≤ N * (1 + Real.log H) := by nlinarith
    calc (d : ℝ) * (2 + N * (d + 1)) * (N + Real.log H) ≤ d * (3 * N * d) * (N * (1 + Real.log
           H)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e1 (by positivity)) e2 (by linarith)
            (by positivity)
      _ ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H) := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg (N : ℝ)))
            (by linarith : (0 : ℝ) ≤ 1 + Real.log H)]
  calc w888533 N d H ^ d ≤ (X ^ (2 + N * (d + 1))) ^ d := pow_le_pow_left₀ w819175 hC d
    _ = X ^ (d * (2 + N * (d + 1))) := by rw [← pow_mul, mul_comm]
    _ ≤ Real.exp (N + Real.log H) ^ (d * (2 + N * (d + 1))) :=
        pow_le_pow_left₀ (by linarith) w237984 _
    _ = Real.exp (((d * (2 + N * (d + 1)) : ℕ) : ℝ) * (N + Real.log H)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 w354342

end w403962.w560503
