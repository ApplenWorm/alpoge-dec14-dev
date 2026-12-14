import P.M85346

noncomputable section

namespace w439130.w057554

open Classical w439130.w469703 Polynomial IntermediateField Module

namespace w528393

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]

structure w075764 (K : Type) [NormedField K] [Algebra K F] (w : Valuation F Γ) (π : Γ) (e : F → F) :
    Prop where
  add : ∀ g h, w (e (g + h) - e g - e h) ≤ π * max (w g) (w h)
  mul : ∀ g h, w (e (g * h) - g * e h - h * e g) ≤ π * (w g * w h)
  w220534 : ∀ t : K, e (algebraMap K F t) = 0

variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem w075764.v665726 (h : w075764 K w π e) : e 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem w075764.v078602 (h : w075764 K w π e) {ι : Type} (s : Finset ι) (f : ι → F) (r : Γ)
    (h1 : ∀ i ∈ s, w (f i) ≤ r) (h2 : ∀ i ∈ s, w (e (f i)) ≤ π * r) :
    w (e (∑ i ∈ s, f i)) ≤ π * r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.v665726, Valuation.map_zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ r :=
      w.map_sum_le (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have e1 := h.add (f a) (∑ i ∈ s, f i)
    have w759487 : e (f a + ∑ i ∈ s, f i) = (e (f a + ∑ i ∈ s, f i) - e (f a) - e (∑ i ∈ s, f i))
        + e (f a) + e (∑ i ∈ s, f i) := by ring
    rw [w759487]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) (h2 a (Finset.mem_insert_self a s)))
      (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h2 i (Finset.mem_insert_of_mem hi)))
    exact mul_le_mul_right (max_le (h1 a (Finset.mem_insert_self a s)) hs) π

theorem w075764.pow (h : w075764 K w π e) {z : F} (hz : w z ≤ 1) (w134867 : e z = 0) (n : ℕ) :
    w (e (z ^ n)) ≤ π := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap K F), h.w220534, Valuation.map_zero]; exact zero_le
  | succ n ih =>
    have e1 := h.mul (z ^ n) z
    rw [w134867, mul_zero, sub_zero] at e1
    have w759487 : e (z ^ (n + 1)) = (e (z ^ n * z) - z * e (z ^ n)) + z * e (z ^ n) := by
      rw [pow_succ]; ring
    rw [w759487]
    refine w.map_add_le (e1.trans ?_) ?_
    · calc π * (w (z ^ n) * w z) ≤ π * 1 :=
            mul_le_mul_right (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz n) hz) π
        _ = π := mul_one π
    · rw [map_mul]
      calc w z * w (e (z ^ n)) ≤ 1 * π := mul_le_mul' hz ih
        _ = π := one_mul π

theorem w075764.v185148 (h : w075764 K w π e) {z : F} (hz : w z ≤ 1) (w134867 : e z = 0) (P : K[X]) :
    w (e (aeval z P)) ≤ π * P.support.sup fun n => w (algebraMap K F (P.coeff n)) := by
  set r := P.support.sup fun n => w (algebraMap K F (P.coeff n)) with hr
  have hle : ∀ i ∈ P.support, w (algebraMap K F (P.coeff i)) ≤ r := fun i hi =>
    Finset.le_sup (f := fun n => w (algebraMap K F (P.coeff n))) hi
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  refine h.v078602 _ _ r (fun i hi => ?_) (fun i hi => ?_)
  · rw [map_mul, map_pow]
    calc w (algebraMap K F (P.coeff i)) * w z ^ i ≤ r * 1 :=
          mul_le_mul' (hle i hi) (pow_le_one' hz i)
      _ = r := mul_one r
  · have e1 := h.mul (algebraMap K F (P.coeff i)) (z ^ i)
    rw [h.w220534, mul_zero, sub_zero] at e1
    have w759487 : e (algebraMap K F (P.coeff i) * z ^ i) =
        (e (algebraMap K F (P.coeff i) * z ^ i) - algebraMap K F (P.coeff i) * e (z ^ i)) +
          algebraMap K F (P.coeff i) * e (z ^ i) := by ring
    rw [w759487]
    refine w.map_add_le (e1.trans ?_) ?_
    · refine mul_le_mul_right ?_ π
      calc w (algebraMap K F (P.coeff i)) * w (z ^ i) ≤ r * 1 :=
            mul_le_mul' (hle i hi) (by rw [map_pow]; exact pow_le_one' hz i)
        _ = r := mul_one r
    · rw [map_mul, mul_comm]
      exact mul_le_mul' (h.pow hz w134867 i) (hle i hi)

theorem w075764.v964276 (h : w075764 K w π e) {g k : F} (hk : k ≠ 0) (hg : w (e g) ≤ π * w g)
    (hk' : w (e k) ≤ π * w k) : w (e (g / k)) ≤ π * w (g / k) := by
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g hk).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have hwk : w k ≠ 0 := (Valuation.ne_zero_iff w).2 hk
  have key : w (k * e (g / k)) ≤ w k * (π * w (g / k)) := by
    have w759487 : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
    rw [w759487]
    refine w.map_sub_le (w.map_sub_le ?_ ?_) ?_
    · calc w (e g) ≤ π * w g := hg
        _ = w k * (π * w (g / k)) := by rw [hgq, map_mul, mul_left_comm, ← hgq]
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ w (g / k) * (π * w k) := mul_le_mul_right hk' _
        _ = w k * (π * w (g / k)) := by ac_rfl
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ = w k * (π * w (g / k)) := mul_left_comm _ _ _
  rw [map_mul] at key
  calc w (e (g / k)) = (w k)⁻¹ * (w k * w (e (g / k))) := (inv_mul_cancel_left₀ hwk _).symm
    _ ≤ (w k)⁻¹ * (w k * (π * w (g / k))) := mul_le_mul_right key _
    _ = π * w (g / k) := inv_mul_cancel_left₀ hwk _

end w528393

namespace w528393

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem w075764.v113546 (h : w075764 K w π e) (x : Fin 3 → F)
    (hI : ∀ A : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) → w (MvPolynomial.aeval x A) ≤ 1)
    (hx : ∀ n, e (x n) = MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K)) * e (x 2))
    (hx1 : ∀ n, w (MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K))) ≤ 1)
    (hxw : ∀ n, w (x n) ≤ 1) (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (e (MvPolynomial.aeval x A) - MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2)) ≤ π ∧
      w (MvPolynomial.aeval x (MvPolynomial.pderiv 2 A)) ≤ 1 := by
  induction A using MvPolynomial.induction_on'' with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, sub_zero, h.w220534]
    exact ⟨zero_le, zero_le⟩
  | monomial_add a b f ha hb hf hm =>
    have w741467 : f.coeff a = 0 := by simpa using ha
    have w004698 : ∀ m, ‖f.coeff m‖ ≤ 1 := by
      intro m
      by_cases w960052 : m = a
      · subst w960052; simp [w741467]
      · have := hA m
        rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_neg (Ne.symm w960052),
          zero_add] at this
    have w106705 : ∀ m, ‖(MvPolynomial.monomial a b).coeff m‖ ≤ 1 := by
      intro m
      rw [MvPolynomial.coeff_monomial]
      split_ifs with w960052
      · subst w960052
        have := hA a
        rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, w741467,
          add_zero] at this
      · simp
    obtain ⟨hm1, w304552⟩ := hm w106705
    obtain ⟨hf1, hf2⟩ := hf w004698
    set M := MvPolynomial.aeval x (MvPolynomial.monomial a b)
    set f' := MvPolynomial.aeval x f
    set w069117 := MvPolynomial.aeval x (MvPolynomial.pderiv 2 (MvPolynomial.monomial a b))
    set w309973 := MvPolynomial.aeval x (MvPolynomial.pderiv 2 f)
    have hsum : MvPolynomial.aeval x (MvPolynomial.monomial a b + f) = M + f' := map_add _ _ _
    have w051224 : MvPolynomial.aeval x (MvPolynomial.pderiv 2 (MvPolynomial.monomial a b + f)) =
        w069117 + w309973 := by rw [map_add, map_add]
    rw [hsum, w051224]
    refine ⟨?_, w.map_add_le w304552 hf2⟩
    have e1 := h.add M f'
    have w759487 : e (M + f') - (w069117 + w309973) * e (x 2) =
        (e (M + f') - e M - e f') + (e M - w069117 * e (x 2)) + (e f' - w309973 * e (x 2)) := by ring
    rw [w759487]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) hm1) hf1
    calc π * max (w M) (w f') ≤ π * 1 := mul_le_mul_right (max_le (hI _ w106705) (hI _ w004698)) π
      _ = π := mul_one π
  | mul_X q n hq =>
    have w665042 : ∀ m, ‖q.coeff m‖ ≤ 1 := by
      intro m
      have := hA (m + Finsupp.single n 1)
      rwa [MvPolynomial.coeff_mul_X] at this
    obtain ⟨w094685, w423175⟩ := hq w665042
    have hqw := hI q w665042
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      MvPolynomial.aeval_X]
    set Q := MvPolynomial.aeval x q
    set w926911 := MvPolynomial.aeval x (MvPolynomial.pderiv 2 q)
    set dX := MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K))
    refine ⟨?_, w.map_add_le ?_ ?_⟩
    · have e1 := h.mul Q (x n)
      rw [hx n] at e1
      have w759487 : e (Q * x n) - (Q * dX + x n * w926911) * e (x 2) =
          (e (Q * x n) - Q * (dX * e (x 2)) - x n * e Q) + x n * (e Q - w926911 * e (x 2)) := by ring
      rw [w759487]
      refine w.map_add_le (e1.trans ?_) ?_
      · calc π * (w Q * w (x n)) ≤ π * 1 := mul_le_mul_right (mul_le_one' hqw (hxw n)) π
          _ = π := mul_one π
      · rw [map_mul]
        calc w (x n) * w (e Q - w926911 * e (x 2)) ≤ 1 * π := mul_le_mul' (hxw n) w094685
          _ = π := one_mul π
    · rw [map_mul]; exact mul_le_one' hqw (hx1 n)
    · rw [map_mul]; exact mul_le_one' (hxw n) w423175

theorem v201910 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a b : L)
    (A : MvPolynomial (Fin 3) R) :
    derivative (MvPolynomial.aeval ![C a, C b, (X : L[X])] A) =
      MvPolynomial.aeval ![C a, C b, (X : L[X])] (MvPolynomial.pderiv 2 A) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, map_add,
      derivative_mul, hA]
    fin_cases n <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem w363425 {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] (a b : L) (t : F) (A : MvPolynomial (Fin 3) K) :
    aeval t (MvPolynomial.aeval ![C a, C b, (X : L[X])] A) =
      MvPolynomial.aeval ![algebraMap L F a, algebraMap L F b, t] A := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, hA]
    fin_cases n <;> simp

theorem v259204 {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] (a b : L) (A : MvPolynomial (Fin 3) K) :
    (MvPolynomial.aeval ![C a, C b, (X : L[X])] A).map (algebraMap L F) =
      MvPolynomial.aeval ![C (algebraMap L F a), C (algebraMap L F b), (X : F[X])] A := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, hA, Polynomial.map_mul]
    fin_cases n <;> simp

end w528393

namespace w528393

theorem w698546 {K F : Type} [NormedField K] [CharZero K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z η : F) (Φ : MvPolynomial (Fin 3) K)
    (w685657 : ∀ P : K[X], w (aeval z P) = P.support.sup fun n => w (algebraMap K F (P.coeff n)))
    (gen : K⟮z, η⟯ = ⊤) (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (root : η = MvPolynomial.aeval ![z, 0, η] Φ)
    (least : (X - MvPolynomial.aeval ![C z, C 0, X] Φ : F[X]).natDegree = finrank K⟮z⟯ F) :
    1 - MvPolynomial.aeval ![z, 0, η] (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have : CharZero K⟮z⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮z⟯).injective
  set w982633 : K⟮z⟯ := AdjoinSimple.gen K z
  set g : (K⟮z⟯)[X] := X - MvPolynomial.aeval ![C w982633, C 0, X] Φ with hg
  have w811480 : algebraMap K⟮z⟯ F w982633 = z := rfl
  have w428092 : g.map (algebraMap K⟮z⟯ F) = X - MvPolynomial.aeval ![C z, C 0, X] Φ := by
    rw [hg, Polynomial.map_sub, Polynomial.map_X, v259204, w811480, map_zero]
  have w795580 : g.natDegree = finrank K⟮z⟯ F := by
    rw [← least, ← w428092, Polynomial.natDegree_map]
  have w000881 : ∀ t : F, aeval t g = t - MvPolynomial.aeval ![z, 0, t] Φ := by
    intro t; rw [hg, map_sub, aeval_X, w363425, w811480, map_zero]
  have w695075 : ∀ t : F, aeval t (derivative g) =
      1 - MvPolynomial.aeval ![z, 0, t] (MvPolynomial.pderiv 2 Φ) := by
    intro t; rw [hg, derivative_sub, derivative_X, v201910, map_sub, map_one, w363425, w811480,
      map_zero]
  have w486733 : aeval η g = 0 := by rw [w000881, ← root, sub_self]
  rw [← w695075]
  by_cases hg0 : g = 0
  · exfalso
    have h0 := w695075 0
    rw [hg0, derivative_zero, map_zero] at h0
    set B := MvPolynomial.pderiv 2 Φ
    set P : K[X] := MvPolynomial.aeval ![(X : K[X]), 0, 0] B with hP
    have hPz : MvPolynomial.aeval ![z, 0, 0] B = aeval z P := by
      rw [hP, MvPolynomial.comp_aeval_apply]
      have : (fun i => aeval z (![(X : K[X]), 0, 0] i)) = ![z, 0, 0] := by
        funext i; fin_cases i <;> simp
      rw [this]
    have hP0 : P.coeff 0 = Φ.coeff (Finsupp.single 2 1) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hP,
        MvPolynomial.comp_aeval_apply]
      have : (fun i => (aeval (0 : K)) (![(X : K[X]), 0, 0] i)) = 0 := by
        funext i; fin_cases i <;> simp
      rw [this, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
      simp
    have hc : (1 - P).coeff 0 ≠ 0 := by
      rw [coeff_sub, coeff_one_zero, hP0, sub_ne_zero]
      intro h1; rw [← h1, norm_one] at one; exact lt_irrefl _ one
    have hw : w (aeval z (1 - P)) ≠ 0 := by
      rw [w685657]
      intro h2
      have h3 := Finset.le_sup (f := fun n => w (algebraMap K F ((1 - P).coeff n)))
        (mem_support_iff.2 hc)
      rw [h2] at h3
      exact ((Valuation.ne_zero_iff w).2 ((_root_.map_ne_zero _).2 hc)) (le_antisymm h3 zero_le)
    apply hw
    rw [map_sub, map_one, ← hPz, ← h0, Valuation.map_zero]
  · have hint : IsIntegral K⟮z⟯ η := IsAlgebraic.isIntegral ⟨g, hg0, w486733⟩
    obtain ⟨q, hq⟩ := minpoly.dvd K⟮z⟯ η w486733
    have htop : K⟮z⟯⟮η⟯ = ⊤ := by
      have h := adjoin_simple_adjoin_simple K (α := z) η
      rw [gen] at h
      rw [eq_top_iff]; intro y _
      have : y ∈ (K⟮z⟯⟮η⟯).restrictScalars K := by rw [h]; trivial
      exact this
    have w047508 : (minpoly K⟮z⟯ η).natDegree = finrank K⟮z⟯ F := by
      rw [← adjoin.finrank hint, htop, finrank_top']
    have hμ0 : minpoly K⟮z⟯ η ≠ 0 := minpoly.ne_zero hint
    have w190203 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hg0 hq
    have w577688 : q.natDegree = 0 := by
      have := congrArg natDegree hq
      rw [natDegree_mul hμ0 w190203, w795580, ← w047508] at this
      omega
    rw [hq, derivative_mul, eq_C_of_natDegree_eq_zero w577688, derivative_C, mul_zero, add_zero,
      map_mul, aeval_C]
    refine mul_ne_zero ?_ ?_
    · exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
        (minpoly.aeval K⟮z⟯ η)
    · rw [Ne, map_eq_zero]
      intro h0; apply w190203
      rw [eq_C_of_natDegree_eq_zero w577688, h0, C_0]

end w528393
theorem w528393 : v903803 := by
  intro p _ F _ _ D z η Φ w δ δ' he w156763 hDz _ _ w685657 hloc hδ w472162 hcst
  obtain ⟨φ, hφ⟩ : ∃ φ : F, φ = (δ' z - δ z) / D z := ⟨_, rfl⟩
  refine ⟨φ, ?_⟩
  obtain ⟨e, w878028⟩ : ∃ e : F → F, ∀ g, e g = δ' g - δ g - φ * D g := ⟨_, fun _ => rfl⟩
  have hE : w528393.w075764 (PadicAlgCl p) w (w p) e :=
    { add := fun g h => by
        have w759487 : e (g + h) - e g - e h =
            (δ' (g + h) - δ' g - δ' h) - (δ (g + h) - δ g - δ h) := by
          simp only [w878028, map_add]; ring
        rw [w759487]; exact w.map_sub_le (w472162.add g h) (hδ.add g h)
      mul := fun g h => by
        have w759487 : e (g * h) - g * e h - h * e g =
            (δ' (g * h) - g * δ' h - h * δ' g) - (δ (g * h) - g * δ h - h * δ g) := by
          simp only [w878028, Derivation.leibniz, smul_eq_mul]; ring
        rw [w759487]; exact w.map_sub_le (w472162.mul g h) (hδ.mul g h)
      w220534 := fun t => by rw [w878028, hcst t, sub_self, Derivation.map_algebraMap, mul_zero,
        sub_zero] }
  have w134867 : e z = 0 := by rw [w878028, hφ, div_mul_cancel₀ _ hDz, sub_self]
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F 0 / z, η] := ⟨_, rfl⟩
  have w944729 : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have w888154 : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  have hI : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      w (MvPolynomial.aeval x A) ≤ 1 := fun A hA =>
    hloc _ ⟨A, 1, hA, w944729, w888154, by rw [hx, map_one, div_one]⟩
  have hxe : ∀ n, e (x n) = MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p))) *
        e (x 2) := by
    intro n; fin_cases n <;> simp [hx, w134867, MvPolynomial.pderiv_X, hE.v665726]
  have hx1 : ∀ n, w (MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p)))) ≤ 1 := by
    intro n; fin_cases n <;> simp [MvPolynomial.pderiv_X]
  have hxw : ∀ n, w (x n) ≤ 1 := by
    intro n
    have := hI (MvPolynomial.X n) (fun m => by rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at this
  have hx2 : x 2 = η := by rw [hx]; rfl
  have hzw : w z ≤ 1 := by have := hxw 0; rwa [hx] at this
  have chain := hE.v113546 x hI hxe hx1 hxw
  set U := MvPolynomial.aeval x (MvPolynomial.pderiv 2 Φ) with hU
  have h1 : w (e η - U * e η) ≤ w p := by
    have := (chain Φ he.int).1
    rwa [show MvPolynomial.aeval x Φ = η by rw [hx]; exact he.root.symm, hx2] at this
  have hUne : 1 - U ≠ 0 := by
    have w432456 := he.root
    rw [map_zero, zero_div] at w432456
    have w464930 := he.least
    rw [map_zero, zero_div] at w464930
    have := w528393.w698546 w z η Φ w685657 he.gen he.one w432456 w464930
    rwa [hU, hx, map_zero, zero_div]
  have hBint : ∀ m, ‖(1 - MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (w944729 m) ?_)
    rw [norm_neg, norm_mul]
    have h2 : ‖((m 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
      push_cast at this; exact this
    calc _ ≤ 1 * 1 := mul_le_mul (he.int _) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB0 : ‖(1 - MvPolynomial.pderiv 2 Φ).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, sub_eq_add_neg]
    simp only [MvPolynomial.coeff_zero_one, zero_add, Finsupp.coe_zero, Pi.zero_apply,
      CharP.cast_eq_zero, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, norm_neg]
    · exact max_eq_left he.one.le
    · rw [norm_one, norm_neg]; exact he.one.ne'
  have hUinv : w (1 - U)⁻¹ ≤ 1 := by
    refine hloc _ ⟨1, 1 - MvPolynomial.pderiv 2 Φ, w944729, hBint, hB0, ?_⟩
    rw [map_one, map_sub, map_one, one_div, hU, hx]
  have w124301 : w (e η) ≤ w p := by
    have w759487 : e η = (1 - U)⁻¹ * (e η - U * e η) := by
      rw [show e η - U * e η = (1 - U) * e η by ring, inv_mul_cancel_left₀ hUne]
    rw [w759487, map_mul]
    calc _ ≤ 1 * w p := mul_le_mul' hUinv h1
      _ = w p := one_mul _
  have w740289 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      w (e (MvPolynomial.aeval x A)) ≤ w p := by
    intro A hA
    obtain ⟨c1, c2⟩ := chain A hA
    have w759487 : e (MvPolynomial.aeval x A) =
        (e (MvPolynomial.aeval x A) - MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2)) +
          MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2) := by ring
    rw [w759487]
    refine w.map_add_le c1 ?_
    rw [map_mul, hx2]
    calc _ ≤ 1 * w p := mul_le_mul' c2 w124301
      _ = w p := one_mul _
  have w300225 : ∀ u ∈ v807956 z (0 : PadicAlgCl p) η, w (e u) ≤ w p := by
    rintro u ⟨A, B, hA, hB, w632791, rfl⟩
    rw [← hx]
    by_cases w670538 : MvPolynomial.aeval x B = 0
    · rw [w670538, div_zero, hE.v665726, Valuation.map_zero]; exact zero_le
    have w965153 : w (MvPolynomial.aeval x B) ≠ 0 := (Valuation.ne_zero_iff w).2 w670538
    have hwB : w (MvPolynomial.aeval x B) = 1 := by
      refine le_antisymm (hI B hB) ?_
      have := hloc _ ⟨1, B, w944729, hB, w632791, rfl⟩
      rw [← hx, map_one, one_div, map_inv₀] at this
      calc 1 = w (MvPolynomial.aeval x B) * (w (MvPolynomial.aeval x B))⁻¹ :=
            (mul_inv_cancel₀ w965153).symm
        _ ≤ w (MvPolynomial.aeval x B) * 1 := mul_le_mul_right this _
        _ = _ := mul_one _
    have hu1 : w (MvPolynomial.aeval x A / MvPolynomial.aeval x B) ≤ 1 :=
      hloc _ ⟨A, B, hA, hB, w632791, by rw [hx]⟩
    have e1 := hE.mul (MvPolynomial.aeval x A / MvPolynomial.aeval x B) (MvPolynomial.aeval x B)
    rw [div_mul_cancel₀ _ w670538] at e1
    set u := MvPolynomial.aeval x A / MvPolynomial.aeval x B
    set b := MvPolynomial.aeval x B
    have w759487 : b * e u = e (MvPolynomial.aeval x A) - u * e b -
        (e (MvPolynomial.aeval x A) - u * e b - b * e u) := by ring
    have key : w (b * e u) ≤ w p := by
      rw [w759487]
      refine w.map_sub_le (w.map_sub_le (w740289 A hA) ?_) ?_
      · rw [map_mul]
        calc _ ≤ 1 * w p := mul_le_mul' hu1 (w740289 B hB)
          _ = w p := one_mul _
      · calc _ ≤ w p * (w u * w b) := e1
          _ ≤ w p * (1 * 1) := mul_le_mul_right (mul_le_mul' hu1 hwB.le) _
          _ = w p := by rw [mul_one, mul_one]
    rwa [map_mul, hwB, one_mul] at key
  intro g
  rw [← w878028]
  by_cases hg : g = 0
  · rw [hg, hE.v665726, Valuation.map_zero]; exact zero_le
  obtain ⟨P, Q, -, hP, hQ, hu, hu'⟩ := w156763 g hg
  have hPz : aeval z P ≠ 0 := fun h => he.free ⟨P, hP, h⟩
  have hQz : aeval z Q ≠ 0 := fun h => he.free ⟨Q, hQ, h⟩
  have w724196 : ∀ R : (PadicAlgCl p)[X], w (e (aeval z R)) ≤ w p * w (aeval z R) := fun R => by
    rw [w685657 R]; exact hE.v185148 hzw w134867 R
  have hR := hE.v964276 hQz (w724196 P) (w724196 Q)
  have w152904 := w300225 _ hu
  have w906648 := hloc _ hu
  have w874190 := hloc _ hu'
  have hu0 : g * aeval z Q / aeval z P ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hgu : g = g * aeval z Q / aeval z P * (aeval z P / aeval z Q) := by
    field_simp
  have hinv : aeval z P / (g * aeval z Q) = (g * aeval z Q / aeval z P)⁻¹ := (inv_div _ _).symm
  rw [hinv, map_inv₀] at w874190
  generalize g * aeval z Q / aeval z P = u at hgu w152904 w906648 w874190 hu0
  generalize aeval z P / aeval z Q = r at hgu hR
  have w897043 : w u ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hwu : w u = 1 := by
    refine le_antisymm w906648 ?_
    calc 1 = w u * (w u)⁻¹ := (mul_inv_cancel₀ w897043).symm
      _ ≤ w u * 1 := mul_le_mul_right w874190 _
      _ = w u := mul_one _
  subst hgu
  have e1 := hE.mul u r
  have w759487 : e (u * r) = (e (u * r) - u * e r - r * e u) + u * e r + r * e u := by ring
  rw [w759487, map_mul w u r, hwu, one_mul]
  rw [hwu, one_mul] at e1
  refine w.map_add_le (w.map_add_le e1 ?_) ?_
  · rw [map_mul, hwu, one_mul]; exact hR
  · rw [map_mul, mul_comm]; exact mul_le_mul' w152904 le_rfl

end w439130.w057554
