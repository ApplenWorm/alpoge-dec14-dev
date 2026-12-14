import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

theorem w532609 {a m e l w : ℕ} {μ : ENNReal} (hμ : μ = (l : ENNReal) / w)
    (h : (a : ENNReal) + m / (e * μ) ≤ m) : a ≤ m ∧ m * w ≤ (m - a) * e * l := by
  have ham : a ≤ m := by
    have : (a : ENNReal) ≤ m := le_trans le_self_add h
    exact_mod_cast this
  refine ⟨ham, ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  subst hμ
  have h1 : (m : ENNReal) / (e * ((l : ENNReal) / w)) ≤ ((m - a : ℕ) : ENNReal) := by
    rw [ENNReal.natCast_sub]
    exact ENNReal.le_sub_of_add_le_left (ENNReal.natCast_ne_top _) h
  have hw0 : (w : ENNReal) ≠ 0 := by exact_mod_cast hw.ne'
  have w713276 : (e : ENNReal) * ((l : ENNReal) / w) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hw0)
  rw [ENNReal.div_le_iff_le_mul (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl w713276)] at h1
  have h2 : (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * e * l :=
    calc (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * (e * ((l : ENNReal) / w)) * w := by gcongr
      _ = ((m - a : ℕ) : ENNReal) * e * l := by
        rw [mul_assoc, mul_assoc, mul_assoc, ENNReal.div_mul_cancel hw0 (ENNReal.natCast_ne_top _)]
  exact_mod_cast h2

theorem w070569 {a m e l w k : ℕ} (hl : 0 < l) (hwl : w ≤ l) (w815056 : k ≤ m)
    (ham : a ≤ m) (h : m * w ≤ (m - a) * e * l) : a * e + k ≤ m * e + k * (l - w) / l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hwl
  simp only [Nat.add_sub_cancel_left] at h ⊢
  have w157548 := Nat.div_add_mod (k * v) (w + v)
  have w245098 := Nat.mod_lt (k * v) hl
  by_contra hc
  push Not at hc
  have h3 : d * e + k * v / (w + v) + 1 ≤ k := by nlinarith
  nlinarith [Nat.mul_le_mul_left (w + v) h3, Nat.mul_le_mul_right w w815056]

theorem w706530 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {γ x : Γ₀}
    (h0 : γ ≠ 0) (h1 : γ ≤ 1) {N M : ℕ} (hNM : N ≤ M) (h : γ ^ N * x ≤ γ ^ M) : x ≤ 1 :=
  (pow_ne_zero N h0).isUnit.le_of_mul_le_mul_left
    (by rw [mul_one]; exact h.trans (pow_le_pow_right_of_le_one' h1 hNM))

theorem w843868 {K : Type} [Field K] (O : ValuationSubring K) {p : ℕ}
    (M : Matrix (Fin p) (Fin p) K) (h : ∀ a i, M a i ∈ O) : M.det ∈ O := by
  have hM : M = (O.subtype : O →+* K).mapMatrix (Matrix.of fun a i => (⟨M a i, h a i⟩ : O)) := by
    ext a i; rfl
  rw [hM, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a i => (⟨M a i, h a i⟩ : O))).2

theorem w215902 {K : Type} [Field K] (O : ValuationSubring K) {π U G : K}
    {t m a e : ℕ} {c : Fin t → K} (M : Fin t → Fin m → K) (cf : Fin m → ℕ)
    (hU : O.valuation U = O.valuation π ^ e) (heq : U ^ a * G = ∑ i, c i * ∏ j, M i j)
    (hc : ∀ i, c i ∈ O)
    (hM : ∀ i j, O.valuation (M i j) * O.valuation π ^ cf j ≤ O.valuation π ^ e) :
    O.valuation π ^ (a * e + ∑ j, cf j) * O.valuation G ≤ O.valuation π ^ (m * e) := by
  have hs : O.valuation ((∑ i, c i * ∏ j, M i j) * π ^ ∑ j, cf j) ≤ O.valuation π ^ (m * e) := by
    rw [Finset.sum_mul]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_mul, map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
      ← Finset.prod_mul_distrib]
    calc _ ≤ 1 * ∏ j : Fin m, O.valuation π ^ e :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (hc i)) (Finset.prod_le_prod fun j _ => hM i j)
      _ = _ := by
        rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [← heq, map_mul, map_mul, map_pow, map_pow, hU] at hs
  convert hs using 1
  rw [← pow_mul, pow_add, mul_comm e a, mul_right_comm]

theorem w419530 {m p n : ℕ} (J : Fin m → Fin p → Fin n) (i : Fin n) :
    Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} =
      ∑ e, (Finset.univ.filter fun a => J e a = i).card := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

theorem w161707 : w351919 := by
  intro w840653 w845615 w505907 w720662 w345046 w230038 w820612 L K _ _ _ _ X Δ n p m E Y τ g b q z ι w286148 w489460 hτ
    w277161 hq w437290
  obtain ⟨hn, w065407, hwl, -⟩ := w286148
  obtain ⟨D, w637352, w238492⟩ := w505907 L K X n b q z hn hq w437290.parameters
  have w333658 : ∀ j i, ι j = some i → z i ≠ 0 := by
    intro j i hji hz
    obtain ⟨l, hl⟩ := Δ.proper j
    have hmem := w604169 q (w399135 Δ b j) l
    rw [w437290.ideal j, hji] at hmem
    obtain ⟨c, -, hc⟩ := hmem
    simp only [Option.elim, hz, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero] at hc
    simp only [w399135, div_eq_zero_iff, pow_eq_zero_iff', X.x_ne b, false_and, or_false] at hc
    exact hl hc
  refine ⟨fun J => (g : K) * (∏ e, v015178 (D ∘ J e) fun a => (τ a : K)) / (p.factorial : K) ^ m *
    ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) / Δ.level),
    fun J => ?_, ?_⟩
  swap
  · rw [w720662 L K n p m D z (fun a => (τ a : K)) (g : K) w637352]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_div_cancel_right₀]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    cases hj : ι j with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero _ (w333658 j i hj)
  apply w845615 L K X n b q _ hn w065407
  intro O p' w791811 hp' w140321
  have hmem : ∀ w, w ∈ O ↔ w ∈ X.w461946 b p' := fun w => by rw [← w140321]; rfl
  have w820497 : ∀ c : L, algebraMap L K c ∈ O := fun c =>
    (hmem _).2 (w784135 p' ((X.w667821 b).algebraMap_mem c))
  have w886360 : ∀ i, ∀ w ∈ O, D i w ∈ O := fun i w hw => (hmem _).2 (w238492 p' hp' i w ((hmem w).1 hw))
  have w966650 : X.w461946 b q ⊆ O := fun w hw => (hmem w).2 (w727194 hp' hw)
  have w490566 : ∀ i, z i ∈ O := fun i =>
    w966650 (w330633 q (by rw [← w437290.parameters]; exact w604169 q z i))
  have w883164 : w561641 X O := ⟨w791811, b, p', w140321⟩
  have hfac : ((p.factorial : K) ^ m)⁻¹ ∈ O := by
    have := w820497 (((p.factorial : L) ^ m)⁻¹)
    simpa using this
  have w285601 : ∀ (j) (f : Fin n → ℕ), (ι j).elim 1 (fun i => z i ^ f i) ∈ O := by
    intro j f
    cases ι j with
    | none => exact O.one_mem
    | some i => exact pow_mem (w490566 i) _
  have w580944 : ∀ f : Fin Δ.count → Fin n → ℕ, (∏ j, (ι j).elim 1 fun i => z i ^ f j i) ∈ O :=
    fun f => prod_mem fun j _ => w285601 j (f j)
  beta_reduce
  rw [div_eq_mul_inv, mul_right_comm]
  refine mul_mem ?_ hfac
  rcases w489460 O w883164 with hW | hW
  · have hE : ∀ x : E, (x : K) ∈ O := fun x => by
      have : x ∈ O.comap (algebraMap E K) := hW ▸ ValuationSubring.mem_top x
      exact ValuationSubring.mem_comap.1 this
    refine mul_mem (mul_mem (hE g) (prod_mem fun e _ => ?_)) (w580944 _)
    exact w843868 O _ fun a i => w886360 _ _ (hE _)
  obtain ⟨u, a, hu, ham, hreg⟩ := w277161 _ hW
  have w537471 : w818004 L p m (O.comap (algebraMap E K) : Set E) (v440608 L m τ (u ^ a * g)) := by
    simpa only [v440608, smul_smul] using hreg
  obtain ⟨t, c, y, hc, hy, hpb⟩ := w345046 L K E p m τ (u ^ a * g) _ hτ w537471
  have w515693 : ∀ i, (c i : K) ∈ O := fun i => ValuationSubring.mem_comap.1 (hc i)
  have w598112 : ∀ i e i', (y i e i' : K) ∈ O := fun i e i' => ValuationSubring.mem_comap.1 (hy i e i')
  have heq : ∀ J : Fin m → Fin p → Fin n,
      (u : K) ^ a * ((g : K) * ∏ e, v015178 (D ∘ J e) fun a => (τ a : K)) =
      ∑ i, (c i : K) * ∏ e, v015178 (D ∘ J e) fun i' => (y i e i' : K) := fun J => by
    have h := hpb fun e => D ∘ J e
    push_cast at h
    rw [← h, mul_assoc]
  obtain ⟨-, π, hπ, hdisc⟩ := w840653 L K X O w883164
  have hu0 : (u : K) ≠ 0 := by simpa using hu.1
  have w099337 : O.valuation (u : K) < 1 := (w108203 (algebraMap E K) O u).1 hu.v277543
  obtain ⟨j, hj⟩ := hdisc _ hu0
  have w452736 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1
  have w237831 : O.valuation π < 1 := hπ.v277543
  have w569242 : 0 ≤ j := by
    by_contra hneg
    push Not at hneg
    have := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 w452736) w237831.le hneg.le
    rw [← hj] at this
    exact absurd w099337 (not_lt.2 this)
  obtain ⟨e0, rfl⟩ := Int.eq_ofNat_of_zero_le w569242
  rw [zpow_natCast] at hj
  have w337813 : w731871 E O (O.comap (algebraMap E K)) e0 := ⟨rfl, π, u, hπ, hu, hj⟩
  have he0 := w337813.v585129
  have w367314 : w260606 X (v700469 Δ) E (O.comap (algebraMap E K)) ≤
      e0 * v700469 Δ O :=
    iInf_le_of_le O (iInf_le_of_le e0 (iInf_le_of_le ⟨w883164, w337813⟩ le_rfl))
  have w371584 : (a : ENNReal) + m / (e0 * v700469 Δ O) ≤ m :=
    le_trans (add_le_add_right (ENNReal.div_le_div_left w367314 _) _) ham
  have w351038 : w502629 L E p := ⟨τ, hτ⟩
  rcases w820612 L K X Δ n b q z ι D O w437290 w637352 w883164 w966650 w886360 with hμ | ⟨w271445, i0, hj0, hzi, hμ⟩
  · obtain ⟨ha, w660186⟩ := w532609 (l := 1) (w := 1) (by rw [hμ]; simp) w371584
    refine mul_mem ?_ (w580944 _)
    rw [← O.valuation_le_one_iff]
    refine w706530 w452736 w237831.le (N := a * e0 + ∑ _e : Fin m, 1) (M := m * e0) ?_
      (w215902 O _ (fun _ => 1) hj (heq J) w515693 fun i e => ?_)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at w660186 ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
      simp only [Nat.add_sub_cancel_left] at w660186
      nlinarith
    · rw [pow_one, ← hj]
      exact (w230038 L K E p e0 O π u (D ∘ J e) (y i e) w351038 w820497 hπ hu hj (fun a' => w886360 _)
        (w598112 i e)).1
  have hγ : O.valuation π = O.valuation (z i0) := hπ.eq hzi
  rw [hγ] at hj
  have w353545 : O.valuation (z i0) ≠ 0 := (Valuation.ne_zero_iff _).2 hzi.1
  obtain ⟨ha, w660186⟩ := w532609 hμ w371584
  by_cases hinj : ∀ e, Function.Injective (J e)
  swap
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨e, a1, a2, h12, w713276⟩ := hinj
    have w557112 : v015178 (D ∘ J e) (fun a => (τ a : K)) = 0 :=
      Matrix.det_zero_of_row_eq w713276 (funext fun i => by simp [h12])
    rw [Finset.prod_eq_zero (Finset.mem_univ e) w557112, mul_zero, zero_mul]
    exact O.zero_mem
  set cf : Fin m → ℕ := fun e => (Finset.univ.filter fun a => J e a = i0).card with hcf
  have w560445 : ∀ e, cf e ≤ 1 := fun e => Finset.card_le_one.2 fun a1 h1 a2 h2 => hinj e (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2])
  have hk : ∑ e, cf e ≤ m :=
    calc ∑ e, cf e ≤ ∑ _e : Fin m, 1 := Finset.sum_le_sum fun e _ => w560445 e
      _ = m := by simp
  have hcard : Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i0} = ∑ e, cf e :=
    w419530 J i0
  have w700477 := w215902 O _ cf hj (heq J) w515693 fun i e => by
    by_cases hce : cf e = 0
    · rw [hce, pow_zero, mul_one, ← hj]
      refine (w230038 L K E p e0 O (z i0) u (D ∘ J e) (y i e) w351038 w820497 hzi hu hj (fun a' => w886360 _)
        (w598112 i e)).2 fun a' => ?_
      have w713276 : J e a' ≠ i0 := Finset.card_filter_eq_zero_iff.1 hce a' (Finset.mem_univ _)
      simp [w637352.1, w713276]
    · rw [le_antisymm (w560445 e) (Nat.pos_of_ne_zero hce), pow_one, ← hj]
      exact (w230038 L K E p e0 O (z i0) u (D ∘ J e) (y i e) w351038 w820497 hzi hu hj (fun a' => w886360 _)
        (w598112 i e)).1
  have w776354 : O.valuation (∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) /
        Δ.level)) ≤
      O.valuation (z i0) ^ ((∑ e, cf e) * (Δ.level - Δ.weight w271445) / Δ.level) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w271445), hj0, map_mul, Option.elim_some, map_pow,
      hcard]
    refine le_trans (mul_le_mul' le_rfl (d := 1) ?_) (le_of_eq (mul_one _))
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => (O.valuation_le_one_iff _).2 (w285601 j _)
  rw [← O.valuation_le_one_iff, map_mul]
  refine w706530 w353545 hzi.v277543.le (N := a * e0 + ∑ e, cf e)
    (M := m * e0 + (∑ e, cf e) * (Δ.level - Δ.weight w271445) / Δ.level)
    (w070569 Δ.w124439 (hwl w271445) hk ha w660186) ?_
  rw [← mul_assoc, pow_add _ (m * e0)]
  exact mul_le_mul' w700477 w776354


end w439130.w633140
