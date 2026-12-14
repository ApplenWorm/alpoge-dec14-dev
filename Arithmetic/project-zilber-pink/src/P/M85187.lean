import P.M33543

set_option autoImplicit false

open Matrix

namespace w810138.w527224

theorem w035174 {K p : Type} [Field K] [Fintype p] {n : ℕ} (X : Matrix p (Fin n) ℤ) (q : Fin n → K) :
    ((Xᵀ * X).det : K) • q = ((Xᵀ * X).adjugate.map (Int.castRingHom K)) *ᵥ
      ((X.map (Int.castRingHom K))ᵀ *ᵥ ((X.map (Int.castRingHom K)) *ᵥ q)) := by
  have hG : (X.map (Int.castRingHom K))ᵀ * X.map (Int.castRingHom K) = (Xᵀ * X).map (Int.castRingHom K) := by
    rw [Matrix.map_mul, Matrix.transpose_map]
  have hadj : (Xᵀ * X).adjugate.map (Int.castRingHom K) = ((Xᵀ * X).map (Int.castRingHom K)).adjugate := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  have w557112 : ((Xᵀ * X).det : K) = ((Xᵀ * X).map (Int.castRingHom K)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hG, hadj, Matrix.adjugate_mul, w557112,
    smul_mulVec, Matrix.one_mulVec]

theorem w788528 {K p : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype p] {n : ℕ}
    (X : Matrix p (Fin n) ℤ) (hli : LinearIndependent K (fun i a => (X a i : K))) : (Xᵀ * X).det ≠ 0 := by
  intro h0
  set w975236 := X.map (Int.castRingHom K) with w123109
  have hG : w975236ᵀ * w975236 = (Xᵀ * X).map (Int.castRingHom K) := by
    rw [w123109, Matrix.map_mul, Matrix.transpose_map]
  have h1 : ((Xᵀ * X).map (Int.castRingHom K)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  have h2 : (w975236 *ᵥ w) ⬝ᵥ (w975236 *ᵥ w) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hG, hw, zero_dotProduct]
  have h3 : w975236 *ᵥ w = 0 := dotProduct_self_eq_zero.1 h2
  apply hw0
  funext i
  refine Fintype.linearIndependent_iff.1 hli w ?_ i
  funext a
  have := congrFun h3 a
  simp only [Matrix.mulVec, dotProduct, w123109, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  simpa [mul_comm] using this

theorem w826865 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (b : ℝ) (hM : ∀ i j, |M i j| ≤ b) :
    |M.det| ≤ m.factorial * b ^ m := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) hM
  simpa [nsmul_eq_mul] using this

theorem w067126 {p : Type} [Fintype p] {n : ℕ} (X : Matrix p (Fin n) ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ a k, |(X a k : ℝ)| ≤ B) (k l : Fin n) :
    |(((Xᵀ * X) k l : ℤ) : ℝ)| ≤ Fintype.card p * B ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
  calc |∑ a, (X a k : ℝ) * X a l| ≤ ∑ a, |(X a k : ℝ) * X a l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : p, B ^ 2 := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, sq]; exact mul_le_mul (hX a k) (hX a l) (abs_nonneg _) hB
    _ = Fintype.card p * B ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w557974 {p : Type} [Fintype p] {n : ℕ} (X : Matrix p (Fin n) ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ a k, |(X a k : ℝ)| ≤ B) (k l : Fin n) :
    |(((Xᵀ * X).adjugate k l : ℤ) : ℝ)| ≤ n.factorial * (Fintype.card p * B ^ 2 + 1) ^ n := by
  classical
  rw [Matrix.adjugate_apply]
  have e : ((((Xᵀ * X).updateRow l (Pi.single k 1)).det : ℤ) : ℝ) =
      ((Int.castRingHom ℝ).mapMatrix ((Xᵀ * X).updateRow l (Pi.single k 1))).det :=
    RingHom.map_det (Int.castRingHom ℝ) ((Xᵀ * X).updateRow l (Pi.single k 1))
  rw [e]
  have h := w826865 ((Int.castRingHom ℝ).mapMatrix ((Xᵀ * X).updateRow l (Pi.single k 1)))
    (Fintype.card p * B ^ 2 + 1) (fun r s => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
      by_cases hr : r = l
      · subst hr
        rw [Matrix.updateRow_self]
        by_cases hs : s = k
        · subst hs; simp; positivity
        · simp [Pi.single_apply, hs]; positivity
      · rw [Matrix.updateRow_ne hr]
        have := w067126 X B hB hX r s
        linarith)
  simpa [Fintype.card_fin] using h

theorem w995496 {p : Type} [Fintype p] (B : ℝ) (hB : 1 ≤ B) {n : ℕ} (x : Fin n → p → ℤ)
    (hx : ∀ i a, |(x i a : ℝ)| ≤ B) (hli : LinearIndependent ℝ (fun i a => (x i a : ℝ)))
    (t : Fin n → ℝ) (μ : ℝ) (ht : ∀ a, |∑ i, t i * x i a| ≤ μ) (i : Fin n) :
    |t i| ≤ (n * (n.factorial * (Fintype.card p * B ^ 2 + 1) ^ n)) * (Fintype.card p * B * μ) := by
  classical
  let X : Matrix p (Fin n) ℤ := Matrix.of fun a k => x k a
  have hX : ∀ a k, |(X a k : ℝ)| ≤ B := fun a k => hx k a
  have w382661 : LinearIndependent ℝ (fun k a => (X a k : ℝ)) := hli
  have hd := w788528 X w382661
  have w110546 : (1 : ℝ) ≤ |(((Xᵀ * X).det : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have w759487 := congrFun (w035174 X t) i
  set v := X.map (Int.castRingHom ℝ) *ᵥ t with w826706
  have w573381 : ∀ a, |v a| ≤ μ := fun a => by
    have := ht a
    simpa [w826706, Matrix.mulVec, dotProduct, X, mul_comm] using this
  have hμ : 0 ≤ μ := by
    by_cases hp : Nonempty p
    · obtain ⟨a⟩ := hp; exact (abs_nonneg _).trans (w573381 a)
    · exfalso
      have : IsEmpty p := not_nonempty_iff.1 hp
      exact hli.ne_zero i (funext fun a => isEmptyElim a)
  have hu : ∀ l, |((X.map (Int.castRingHom ℝ))ᵀ *ᵥ v) l| ≤ Fintype.card p * B * μ := fun l => by
    rw [Matrix.mulVec_transpose]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    calc |∑ a, v a * (X a l : ℝ)| ≤ ∑ a, |v a * (X a l : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : p, B * μ := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, mul_comm]; exact mul_le_mul (hX a l) (w573381 a) (abs_nonneg _) (by linarith)
      _ = Fintype.card p * B * μ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [Pi.smul_apply, smul_eq_mul] at w759487
  have hA := w557974 X B (by linarith) hX
  calc |t i| ≤ |(((Xᵀ * X).det : ℤ) : ℝ)| * |t i| := le_mul_of_one_le_left (abs_nonneg _) w110546
    _ = |(((Xᵀ * X).adjugate.map (Int.castRingHom ℝ)) *ᵥ ((X.map (Int.castRingHom ℝ))ᵀ *ᵥ v)) i| := by
        rw [← abs_mul, w759487]
    _ ≤ ∑ l, |(((Xᵀ * X).adjugate i l : ℤ) : ℝ)| * |((X.map (Int.castRingHom ℝ))ᵀ *ᵥ v) l| := by
        rw [show (((Xᵀ * X).adjugate.map (Int.castRingHom ℝ)) *ᵥ ((X.map (Int.castRingHom ℝ))ᵀ *ᵥ v)) i =
          ∑ l, ((Xᵀ * X).adjugate.map (Int.castRingHom ℝ)) i l * ((X.map (Int.castRingHom ℝ))ᵀ *ᵥ v) l from rfl]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
        rw [abs_mul, Matrix.map_apply, Int.coe_castRingHom]
    _ ≤ ∑ _l : Fin n, (n.factorial * (Fintype.card p * B ^ 2 + 1) ^ n) * (Fintype.card p * B * μ) :=
        Finset.sum_le_sum fun l _ => mul_le_mul (hA i l) (hu l) (abs_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem w103660 {p : Type} [Fintype p] (B : ℝ) (hB : 1 ≤ B) (s : Set (p → ℤ))
    (hs : ∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) : ∃ Δ : ℕ, 0 < Δ ∧
      (Δ : ℝ) ≤ (Fintype.card p).factorial * (Fintype.card p * B ^ 2 + 1) ^ Fintype.card p ∧
      ∀ z, w729349 z ∈ Submodule.span ℚ (w729349 '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s := by
  classical
  obtain ⟨b, hbs, w477261, hli⟩ := exists_linearIndependent ℚ (w729349 '' s)
  have : Finite b := hli.finite
  have : Fintype b := Fintype.ofFinite b
  set n := Fintype.card b with hn
  let e : b ≃ Fin n := Fintype.equivFin b
  have hpre : ∀ v : b, ∃ x, x ∈ s ∧ w729349 x = v := fun v => hbs v.2
  choose xs hxs hxq using hpre
  let X : Matrix p (Fin n) ℤ := Matrix.of fun a k => xs (e.symm k) a
  have hcol : (fun k a => (X a k : ℚ)) = (Subtype.val : b → (p → ℚ)) ∘ e.symm := funext fun k => by
    rw [Function.comp_apply, ← hxq (e.symm k)]; rfl
  have w964828 : LinearIndependent ℚ (fun k a => (X a k : ℚ)) := by
    rw [hcol]; exact hli.comp _ e.symm.injective
  have hd := w788528 X w964828
  have hX : ∀ a k, |(X a k : ℝ)| ≤ B := fun a k => hs _ (hxs _) a
  have w683593 : n ≤ Fintype.card p := by
    have := w964828.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  refine ⟨(Xᵀ * X).det.natAbs, Int.natAbs_pos.2 hd, ?_, fun z hz => ?_⟩
  · have e1 : (((Xᵀ * X).det.natAbs : ℕ) : ℝ) = |(((Xᵀ * X).det : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have e2 : ((((Xᵀ * X).det : ℤ)) : ℝ) = ((Int.castRingHom ℝ).mapMatrix (Xᵀ * X)).det :=
      RingHom.map_det (Int.castRingHom ℝ) (Xᵀ * X)
    rw [e1, e2]
    have hb1 : (1 : ℝ) ≤ Fintype.card p * B ^ 2 + 1 := by
      have : (0 : ℝ) ≤ Fintype.card p * B ^ 2 := by positivity
      linarith
    refine (w826865 _ (Fintype.card p * B ^ 2 + 1) fun r t => ?_).trans ?_
    · rw [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
      have := w067126 X B (by linarith) hX r t
      linarith
    · gcongr
      all_goals first | exact_mod_cast Nat.factorial_le w683593 | exact hb1 | exact w683593
  · rw [← w477261] at hz
    have hrange : (b : Set (p → ℚ)) = Set.range (fun k a => (X a k : ℚ)) := by
      rw [hcol, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange] at hz
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
    have w984751 : X.map (Int.castRingHom ℚ) *ᵥ q = w729349 z := by
      rw [← hq]; funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have w759487 := w035174 X q
    rw [w984751] at w759487
    set m : Fin n → ℤ := (Xᵀ * X).adjugate *ᵥ (Xᵀ *ᵥ z) with hm
    have w125084 : ∀ k, (m k : ℚ) = ((Xᵀ * X).det : ℚ) * q k := fun k => by
      have := congrFun w759487 k
      rw [Pi.smul_apply, smul_eq_mul] at this
      have h3 : (Int.castRingHom ℚ) ∘ (Xᵀ *ᵥ z) = (X.map (Int.castRingHom ℚ))ᵀ *ᵥ w729349 z := by
        funext l
        rw [Function.comp_apply, RingHom.map_mulVec, Matrix.transpose_map]; rfl
      rw [this, ← h3]
      exact RingHom.map_mulVec (f := Int.castRingHom ℚ) (M := (Xᵀ * X).adjugate) (v := Xᵀ *ᵥ z) (i := k)
    have hsum : (Xᵀ * X).det • z = ∑ k, m k • xs (e.symm k) := by
      funext a
      have h1 : (((Xᵀ * X).det • z) a : ℚ) = ((∑ k, m k • xs (e.symm k)) a : ℚ) := by
        have hza : (z a : ℚ) = ∑ k, (X a k : ℚ) * q k := by
          have := congrFun w984751 a
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at this
          exact this.symm
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Int.cast_mul, Int.cast_sum, w125084]
        rw [hza, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [X]; ring
      exact_mod_cast h1
    have hmem : (Xᵀ * X).det • z ∈ Submodule.span ℤ s := by
      rw [hsum]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hxs _))
    rcases Int.natAbs_eq (Xᵀ * X).det with h | h
    · rw [← h]; exact hmem
    · have : ((Xᵀ * X).det.natAbs : ℤ) = -(Xᵀ * X).det := by linarith
      rw [this, neg_smul]; exact Submodule.neg_mem _ hmem

theorem v376252 : w699476 := by
  intro p _
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have w982678 : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have w462571 : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have w347809 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have w683593 : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := w995496 B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast w683593
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n w683593
          · exact w462571 n w683593
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, w484094, w398841⟩ := w103660 B hB1 s hs
    refine ⟨Δ, hΔ, w484094.trans ?_, w398841⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (w462571 P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)

end w810138.w527224
