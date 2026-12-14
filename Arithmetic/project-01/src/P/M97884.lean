import P.M86950
set_option autoImplicit false

namespace w858682.w638482
open MvPolynomial w955610 E291425 w740347 w456828 Height
noncomputable section
attribute [local irreducible] w456828.w731930

theorem w177406 (K : IntermediateField ℚ w687479) (a : ℚ) : ((algebraMap ℚ K a : K) : w687479) = (a : w687479) :=
  (IsScalarTower.algebraMap_apply ℚ K w687479 a).symm.trans (eq_ratCast _ a)

theorem w589666 {ι : Type} [Fintype ι] (q : ι → ℚ) : v818239 (fun i => (q i : w687479)) = logHeight q := by
  let K := v896959.gen (fun i => (q i : w687479))
  have h1 := w466653 K (fun i => algebraMap ℚ K.F (q i))
  have h2 := w625857 (K := ℚ) (L := K.F) q
  have e : (fun i => ((algebraMap ℚ K.F (q i) : K.F) : w687479)) = fun i => (q i : w687479) :=
    funext fun i => w177406 K.F (q i)
  rw [e] at h1
  rw [h1, h2]
  have hd : (Module.finrank ℚ K.F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

def w672220 (u : ℕ) : Finset ℚ :=
  (Finset.Icc (1 : ℕ) (3 ^ u) ×ˢ Finset.Icc (-((3 ^ u : ℕ) : ℤ)) ((3 ^ u : ℕ) : ℤ)).image fun p => (p.2 : ℚ) / p.1

theorem w733594 (u : ℕ) (r : ℚ) (h : logHeight₁ r ≤ u) : r ∈ w672220 u := by
  have hH : mulHeight₁ r ≤ (3 : ℝ) ^ u := by
    have e : mulHeight₁ r = Real.exp (logHeight₁ r) := by
      rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos r)]
    rw [e]
    calc Real.exp (logHeight₁ r) ≤ Real.exp u := Real.exp_le_exp.mpr h
      _ = Real.exp 1 ^ u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ u := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) u
  rw [Rat.mulHeight₁_eq_max] at hH
  have h1 : (r.num.natAbs : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_left r.num.natAbs r.den) hH
  have h2 : (r.den : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_right r.num.natAbs r.den) hH
  have w860464 : r.num.natAbs ≤ 3 ^ u := by exact_mod_cast h1
  have h2' : r.den ≤ 3 ^ u := by exact_mod_cast h2
  have h3 : |r.num| ≤ ((3 ^ u : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast w860464
  exact Finset.mem_image.mpr ⟨(r.den, r.num), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, h2'⟩,
    Finset.mem_Icc.mpr ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩⟩, Rat.num_div_den r⟩

theorem w939858 (u : ℕ) : (w672220 u).card ≤ 4 ^ (2 * u + 1) := by
  unfold w672220
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
  have h3 : 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by norm_num) u
  have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ u = B at h3 h1 ⊢
  have e : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  calc B * (2 * B + 1) ≤ 4 ^ u * (4 * 4 ^ u) := Nat.mul_le_mul h3 (by linarith)
    _ = 4 ^ (2 * u + 1) := by ring

theorem w147557 {M κ δ : ℕ} (D : w886607 M κ δ) (s : w480226 M) :
    ∃ l : w387038 M w687479, l.IsHomogeneous 1 ∧ l ∉ D.I ∧ ∀ c : w687479, eval (c • s) l = 0 := by
  by_contra hno
  have key : ∀ l : w387038 M w687479, l.IsHomogeneous 1 → (∀ c : w687479, eval (c • s) l = 0) → l ∈ D.I :=
    fun l hl w573381 => by_contra fun hn => hno ⟨l, hl, hn, w573381⟩
  obtain ⟨i0, a, ha⟩ : ∃ (i0 : Fin (M + 1)) (a : Fin (M + 1) → w687479), ∀ j (c : w687479),
      eval (c • s) (X j - MvPolynomial.C (a j) * X i0 : w387038 M w687479) = 0 := by
    by_cases hs : s = 0
    · exact ⟨0, 0, fun j c => by simp [hs]⟩
    · obtain ⟨i0, w802658⟩ := Function.ne_iff.mp hs
      have w069362 : s i0 ≠ 0 := w802658
      refine ⟨i0, fun j => s j / s i0, fun j c => ?_⟩
      have e : s j / s i0 * (c * s i0) = c * s j := by
        rw [mul_comm c (s i0), ← mul_assoc, div_mul_cancel₀ _ w069362, mul_comm]
      simp only [map_sub, map_mul, eval_X, eval_C, Pi.smul_apply, smul_eq_mul]
      rw [e, sub_self]
  have hh : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : w387038 M w687479).IsHomogeneous 1 := fun j => by
    rw [← mem_homogeneousSubmodule, C_mul']
    exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := w687479) (i := j)))
      (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := w687479) (i := i0))))
  have hI : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : w387038 M w687479) ∈ D.I := fun j => key _ (hh j) (ha j)
  let mk := Ideal.Quotient.mkₐ w687479 D.I
  have hx : ∀ j, mk (X j) = a j • mk (X i0) := fun j => by
    have h0 : mk (X j - MvPolynomial.C (a j) * X i0) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI j)
    have hc : mk (MvPolynomial.C (a j)) = algebraMap w687479 _ (a j) := mk.commutes (a j)
    rw [map_sub, map_mul, hc, ← Algebra.smul_def, sub_eq_zero] at h0
    exact h0
  let φ : Polynomial w687479 →ₐ[w687479] (w387038 M w687479 ⧸ D.I) := Polynomial.aeval (mk (X i0))
  let ψ : w387038 M w687479 →ₐ[w687479] Polynomial w687479 := aeval fun j => Polynomial.C (a j) * Polynomial.X
  have hc : φ.comp ψ = mk := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, ψ, φ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hx j, Algebra.smul_def]
  have hs : Function.Surjective φ := fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective w687479 D.I z
    exact ⟨ψ P, by rw [← AlgHom.comp_apply, hc]⟩
  have h1 := trdeg_le_of_surjective φ hs
  rw [Polynomial.trdeg_of_isDomain, D.dim] at h1
  have h2 : κ + 1 ≤ 1 := by exact_mod_cast h1
  have := D.pos
  omega

theorem w581444 {M κ δ : ℕ} (D : w886607 M κ δ) (k G : ℕ) (ok : D.v364617 k G) (u : ℕ) (hu : w456828.T 6 (k + u) ≤ G)
    (hl : D.w135607 1 u) : False := by
  classical
  let S : Finset (w480226 M) := (Fintype.piFinset fun _ : Fin (M + 1) => w672220 u).image fun r j => (r j : w687479)
  choose l w239942 w667311 w491648 using w147557 D
  have hH : (∏ s ∈ S, l s).IsHomogeneous S.card := by
    rw [Finset.card_eq_sum_ones]; exact IsHomogeneous.prod S l _ fun s _ => w239942 s
  have w521087 : (∏ s ∈ S, l s) ∉ D.I := fun h => by
    obtain ⟨s, _, hs⟩ := (Ideal.IsPrime.prod_mem_iff (hp := D.prime)).mp h
    exact w667311 s hs
  have hk : M + 1 ≤ k := by have := ok.le; have := D.two; omega
  have hR : k + u ≤ w456828.T 0 (k + u) := w456828.w433651 0 (k + u)
  have hT : 4 ^ ((2 * u + 1) * (M + 1)) ≤ w456828.T 6 (k + u) := by
    refine w456828.w560616 4 0 ?_
    refine w456828.Le.pow w456828.Le.v952775 ?_
    refine w456828.Le.v558824 (b := (4 * w456828.T 0 (k + u)) * w456828.T 0 (k + u)) ?_
      ((w456828.Le.mul w456828.Le.v952775 (w456828.Le.v570375 le_rfl)).mul (w456828.Le.mono (k := 1) (w456828.Le.v570375 (j := 0) le_rfl) (by norm_num)))
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcard : S.card ≤ G := by
    calc S.card ≤ (w672220 u).card ^ (M + 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 ^ (2 * u + 1)) ^ (M + 1) := Nat.pow_le_pow_left (w939858 u) _
      _ = 4 ^ ((2 * u + 1) * (M + 1)) := (pow_mul _ _ _).symm
      _ ≤ w456828.T 6 (k + u) := hT
      _ ≤ G := hu
  obtain ⟨x, hxP, hx⟩ := ok.dense _ ⟨w521087, S.card, hcard, hH⟩
  apply hx
  choose q hq using hxP.2.2.1
  have hxq : x = fun j => (q j : w687479) := funext hq
  have w190203 : q ≠ 0 := fun h => hxP.1 (by rw [hxq, h]; funext j; simp)
  obtain ⟨i0, w802658⟩ := Function.ne_iff.mp w190203
  have w069362 : q i0 ≠ 0 := w802658
  set r : Fin (M + 1) → ℚ := (q i0)⁻¹ • q with w350856
  have hr0 : r i0 = 1 := by simp [w350856, w069362]
  have hgr : logHeight r ≤ u := by
    rw [w350856, logHeight_smul_eq_logHeight q (inv_ne_zero w069362), ← w589666, ← hxq]
    simpa [Matrix.one_mulVec] using hl x (D.v034485 (le_trans (le_trans (by norm_num) (w456828.w896229 _ _)) hu) hxP)
  have hrR : ∀ j, r j ∈ w672220 u := fun j => w733594 u (r j) (by
    rw [logHeight₁_eq_logHeight]
    have e : ![r j, 1] = r ∘ ![j, i0] := by funext i; fin_cases i <;> simp [hr0]
    rw [e]; exact (logHeight_comp_le _ _).trans hgr)
  have hsS : (fun j => (r j : w687479)) ∈ S := Finset.mem_image.mpr ⟨r, Fintype.mem_piFinset.mpr hrR, rfl⟩
  have hc : (q i0 : w687479) ≠ 0 := by exact_mod_cast w069362
  have hxs : x = (q i0 : w687479) • fun j => (r j : w687479) := by
    rw [hxq]; funext j; simp [w350856, hc]
  rw [map_prod]
  exact Finset.prod_eq_zero hsS (by rw [hxs]; exact w491648 _ _)

theorem w211874 {σ : Type} (K : IntermediateField ℚ w687479) (P : MvPolynomial σ w687479) (h : ∀ d, P.coeff d ∈ K) :
    ∃ P' : MvPolynomial σ K, map (algebraMap K w687479) P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, monomial d ⟨P.coeff d, h d⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl

theorem w497676 {σ : Type} (K : IntermediateField ℚ w687479) {P : MvPolynomial σ K} {n : ℕ}
    (h : (map (algebraMap K w687479) P).IsHomogeneous n) : P.IsHomogeneous n := fun d hd =>
  h (by rwa [coeff_map, map_ne_zero_iff _ (algebraMap K w687479).injective])

theorem w833709 {σ : Type} (K : IntermediateField ℚ w687479) (P : MvPolynomial σ K) (y : σ → K) :
    aeval (fun i => (y i : w687479)) (map (algebraMap K w687479) P) = ((eval y P : K) : w687479) := by
  apply MvPolynomial.induction_on P
  · intro a; rw [map_C, aeval_C, eval_C]; rfl
  · intro p q hp hq; simp only [map_add, hp, hq] <;> rfl
  · intro p i hp; simp only [map_mul, map_X, aeval_X, eval_X, hp] <;> rfl

theorem w534275 {M κ δ : ℕ} (D : w886607 M κ δ) {z : w480226 M} (h : D.I ≤ w001567 w687479 z) : D.I ≤ w001567 w687479 (v987712 D.F z) :=
  fun P hP => by
    have := h (D.maps P hP)
    rw [w001567, RingHom.mem_ker] at this ⊢
    rw [aeval_bind₁] at this; exact this

theorem w961494 (w234448 : w842685) {M κ δ : ℕ} (D : w886607 M κ δ) (k G : ℕ) (ok : D.v364617 k G) : ∃ U : ℝ, D.w135607 1 U := by
  classical
  obtain ⟨t, -, w141995, hG⟩ := w234448 M κ δ D k G ok
  let poly : Fin (M + 1) ⊕ (Fin (M + 1) × Fin (M + 1)) → w387038 M w687479 := Sum.elim D.F fun p => w141995 p.1 p.2
  let c : (Σ o, (poly o).support) → w687479 := fun z => (poly z.1).coeff z.2.1
  have hcf : ∀ o d, (poly o).coeff d ∈ (v896959.gen c).F := fun o d => by
    by_cases h : d ∈ (poly o).support
    · exact v896959.w551681 c ⟨o, d, h⟩
    · have : (poly o).coeff d = 0 := by by_contra h'; exact h (mem_support_iff.mpr h')
      rw [this]; exact zero_mem _
  set K := v896959.gen c with w423438
  choose F' hF' using fun j => w211874 K.F (D.F j) (hcf (Sum.inl j))
  choose G' hG' using fun i j => w211874 K.F (w141995 i j) (hcf (Sum.inr (i, j)))
  have w941003 : ∀ i j, (G' i j).IsHomogeneous t := fun i j => w497676 K.F (by rw [hG' i j]; exact (hG i).2 j)
  have w000881 : ∀ (P : w387038 M K.F) (y : Fin (M + 1) → K.F),
      aeval (fun i => (y i : w687479)) (map (algebraMap K.F w687479) P) = ((eval y P : K.F) : w687479) :=
    fun P y => w833709 K.F P y
  have happ : ∀ y : Fin (M + 1) → K.F, v987712 D.F (fun i => (y i : w687479)) = fun j => ((eval y (F' j) : K.F) : w687479) :=
    fun y => by funext j; simp only [v987712]; rw [← hF' j, w000881]
  have w759487 : ∀ y : Fin (M + 1) → K.F, D.I ≤ w001567 w687479 (fun i => (y i : w687479)) →
      ∀ i, ∑ j, eval y (G' i j) * eval y (F' j) = y i ^ (t + δ) := fun y hy i => by
    have hm := hy (hG i).1
    rw [w001567, RingHom.mem_ker, map_sub, map_pow, aeval_X, map_sum] at hm
    simp only [map_mul, ← hG', ← hF', w000881] at hm
    rw [sub_eq_zero] at hm
    apply Subtype.ext
    push_cast
    exact hm.symm
  obtain ⟨C0, w819175⟩ := logHeight_eval_ge' (K := K.F) (ι := Fin (M + 1)) (ι' := Fin (M + 1)) (M := t) (N := δ)
    (q := fun p => G' p.1 p.2) fun p => w941003 p.1 p.2
  have hd : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C1, w821773⟩ : ∃ C1 : ℝ, ∀ y : Fin (M + 1) → K.F, D.I ≤ w001567 w687479 (fun i => (y i : w687479)) →
      C1 + δ * v818239 (fun i => (y i : w687479)) ≤ v818239 (v987712 D.F fun i => (y i : w687479)) := by
    refine ⟨C0 / Module.finrank ℚ K.F, fun y hy => ?_⟩
    have h1 := w819175 F' (x := y) (w759487 y hy)
    rw [happ y, w466653 K, w466653 K]
    calc _ = (C0 + δ * logHeight y) / (Module.finrank ℚ K.F : ℝ) := by ring
      _ ≤ _ := by gcongr
  refine ⟨2 + |C1|, fun x hxP => ?_⟩
  rw [Matrix.one_mulVec]
  choose q hq using hxP.2.2.1
  have hx0 : x = fun i => ((algebraMap ℚ K.F (q i) : K.F) : w687479) := funext fun i => by rw [hq i, w177406]
  have w168412 : ∀ n, ∃ y : Fin (M + 1) → K.F, (v987712 D.F)^[n] x = (fun i => (y i : w687479)) ∧
      D.I ≤ w001567 w687479 (fun i => (y i : w687479)) ∧ (fun i => (y i : w687479)) ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨_, hx0, by rw [← hx0]; exact hxP.2.1, by rw [← hx0]; exact hxP.1⟩
    | succ n ih =>
      obtain ⟨y, hy, hyI, hy0⟩ := ih
      refine ⟨fun j => eval y (F' j), ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hy, happ]
      · rw [← happ y]; exact w534275 D hyI
      · rw [← happ y]; exact fun h => hy0 (D.nd _ hyI h)
  have w424931 : ∀ n, C1 + δ * v818239 ((v987712 D.F)^[n] x) ≤ v818239 ((v987712 D.F)^[n + 1] x) := fun n => by
    obtain ⟨y, hy, hyI, -⟩ := w168412 n
    rw [Function.iterate_succ_apply', hy]; exact w821773 y hyI
  obtain ⟨n, h⟩ := hxP.2.2.2.w059429 D.two v818239 (C := 0) fun _ => (add_zero _).ge
  have h1 := w424931 n
  rw [Function.iterate_succ_apply'] at h1
  rcases h with h | h <;> linarith [abs_nonneg C1, neg_abs_le C1]

theorem w375114 (w234448 : w842685) : w675701 := fun M κ δ D k G ok => ⟨w961494 w234448 D k G ok, fun u hu hl => w581444 D k G ok u hu hl⟩

end
end w858682.w638482
