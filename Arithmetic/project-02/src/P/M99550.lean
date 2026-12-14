module
public import P.M32514
public import P.M61868
public import P.M35996
public import P.M97056

@[expose] public section

noncomputable section
namespace w387988.w430892.w121596
open MvPolynomial Module Height NumberField w439130.V.w618655

variable {k : Type} [Field k] [NumberField k]

private theorem w176930 {g : ℕ} {H : MvPolynomial Unit ℤ} (hH : H ≠ 0) (hb : v992012 g H) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ g ∧ (∀ j, (p.coeff j).natAbs ≤ 2 ^ g) ∧
      ∀ (E : Type) [CommRing E] (e : E), aeval (fun _ : Unit => e) H = Polynomial.aeval e p := by
  classical
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have hs : p = ∑ d ∈ H.support, Polynomial.C (H.coeff d) * Polynomial.X ^ (d ()) := by
    rw [hp]
    conv_lhs => rw [H.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show MvPolynomial.pUnitAlgEquiv ℤ (MvPolynomial.monomial d (H.coeff d)) =
        MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.monomial d (H.coeff d)) from rfl,
      MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
  refine ⟨p, fun h => hH ((MvPolynomial.pUnitAlgEquiv ℤ).injective (by rw [map_zero]; exact h)), ?_, ?_, ?_⟩
  · rw [hs]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hb.1))
    simp [Finsupp.sum_fintype]
  · intro j
    rw [hs, Polynomial.finset_sum_coeff]
    refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum fun d _ => ?_).trans hb.2)
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp
  · intro E _ e
    have h : (Polynomial.aeval e).comp (MvPolynomial.pUnitAlgEquiv ℤ).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun _ => by simp [MvPolynomial.pUnitAlgEquiv]
    exact (AlgHom.congr_fun h H).symm

theorem v259755 {g : ℕ} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : w536890 g fun _ : Unit => θ) :
    finrank ℚ k ≤ g := by
  obtain ⟨H, w152520, w954584, w528251⟩ := hex
  obtain ⟨p, hp0, hpd, -, w000881⟩ := w176930 w152520 w954584
  set P := p.map (Int.castRingHom ℚ)
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).2 hp0
  have hP : Polynomial.aeval θ P = 0 := by
    rw [show P = p.map (algebraMap ℤ ℚ) from rfl, Polynomial.aeval_map_algebraMap, ← w000881, w528251]
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  calc finrank ℚ k = finrank ℚ (⊤ : IntermediateField ℚ k) := IntermediateField.finrank_top'.symm
    _ = finrank ℚ (IntermediateField.adjoin ℚ {θ}) := by rw [hθ]
    _ = (minpoly ℚ θ).natDegree := IntermediateField.adjoin.finrank hint
    _ ≤ P.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ θ hP) hP0
    _ ≤ p.natDegree := Polynomial.natDegree_map_le
    _ ≤ g := hpd

theorem w443546 {G : ℕ → ℕ} (hR : w805659.w210951 G) {g : ℕ} {θ : k} (hex : w536890 g fun _ : Unit => θ) :
    logHeight₁ θ ≤ finrank ℚ k * G g := by
  classical
  obtain ⟨H, w152520, w954584, w528251⟩ := hex
  obtain ⟨p, hp0, hpd, hpc, w000881⟩ := w176930 w152520 w954584
  set R : Polynomial (MvPolynomial Empty ℤ) := p.map MvPolynomial.C
  have w797648 : ∀ j, R.coeff j = monomial 0 (p.coeff j) := fun j => by
    simp only [R, Polynomial.coeff_map, MvPolynomial.C_apply]
  have w638418 : w596923 g R := by
    refine ⟨Polynomial.natDegree_map_le.trans hpd, fun j => ⟨?_, ?_⟩⟩
    · rw [w797648, ← C_apply, totalDegree_C]
      exact Nat.zero_le _
    · rw [w797648, support_monomial]
      split_ifs
      · simp
      · rw [Finset.sum_singleton, coeff_monomial, if_pos rfl]
        exact hpc j
  have w713276 : ∃ j, aeval (Empty.elim : Empty → k) (R.coeff j) ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, p.coeff j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hp0 (Polynomial.ext fun j => by simpa using h j)
    exact ⟨j, by simpa [R, Polynomial.coeff_map] using hj⟩
  have w432456 : R.eval₂ (aeval (Empty.elim : Empty → k)).toRingHom θ = 0 := by
    rw [Polynomial.eval₂_map]
    have : (aeval (Empty.elim : Empty → k)).toRingHom.comp MvPolynomial.C = algebraMap ℤ k := RingHom.ext_int _ _
    rw [this, ← Polynomial.aeval_def, ← w000881, w528251]
  have h := hR g k Empty Empty.elim θ R w638418 w713276 w432456
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one] at h
  have hpos : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  unfold w351061.ht at h
  rw [div_le_iff₀ hpos] at h
  linarith

private theorem w315283 {τ : Type} (θ : k) (d : Option τ →₀ ℕ) (a : ℤ) :
    (aeval (fun v : Option τ => v.elim (C θ) X) (monomial d a) : MvPolynomial τ k) =
      monomial d.some ((a : k) * θ ^ d none) := by
  classical
  rw [aeval_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    monomial_eq, eq_intCast, ← map_intCast (C : k →+* MvPolynomial τ k), C_mul, map_pow]
  simp only [Option.elim]
  ring

private theorem w326191 {τ : Type} (p : MvPolynomial τ k) {S : Finset (τ →₀ ℕ)}
    (h : p.support ⊆ S) : w913095 p = ∑ α ∈ S, logHeight₁ (p.coeff α) :=
  Finset.sum_subset h fun α _ hα => by rw [notMem_support_iff.mp hα, logHeight₁_zero]

private theorem w993035 {τ : Type} (p : MvPolynomial τ k) (S : Finset (τ →₀ ℕ)) :
    ∑ α ∈ S, logHeight₁ (p.coeff α) ≤ w913095 p := by
  classical
  rw [w326191 p (Finset.subset_union_right (s₁ := S))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => zero_le_logHeight₁ _

private theorem w240297 {τ : Type} (a : τ →₀ ℕ) (c : k) : w913095 (monomial a c) ≤ logHeight₁ c :=
  (w326191 _ support_monomial_subset).le.trans
    (by classical simp [coeff_monomial])

private theorem w962069 {τ ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ k) :
    w913095 (∑ j ∈ t, f j) ≤
      (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ k * Real.log t.card) + ∑ j ∈ t, w913095 (f j) := by
  classical
  have hcard : ((∑ j ∈ t, f j).support.card : ℝ) ≤ ∑ j ∈ t, ((f j).support.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card support_sum).trans Finset.card_biUnion_le
  have hw : 0 ≤ (finrank ℚ k : ℝ) * Real.log t.card := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc w913095 (∑ j ∈ t, f j)
        = ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ (∑ j ∈ t, (f j).coeff α) := by
          simp only [w913095, coeff_sum]
    _ ≤ ∑ α ∈ (∑ j ∈ t, f j).support,
          ((finrank ℚ k : ℝ) * Real.log t.card + ∑ j ∈ t, logHeight₁ ((f j).coeff α)) :=
        Finset.sum_le_sum fun α _ => by
          simpa [totalWeight_eq_finrank] using logHeight₁_sum_le t fun j => (f j).coeff α
    _ = ((∑ j ∈ t, f j).support.card : ℝ) * (finrank ℚ k * Real.log t.card) +
          ∑ j ∈ t, ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ ((f j).coeff α) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcard hw)
          (Finset.sum_le_sum fun j _ => w993035 _ _)

theorem w336173 {τ : Type} {g : ℕ} (θ : k) {q : MvPolynomial (Option τ) ℤ} (hq : v992012 g q) :
    w913095 (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k) ≤
      (g * 2 ^ (g + 1) : ℝ) * (finrank ℚ k + logHeight₁ θ) := by
  classical
  have hp : (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k) =
      ∑ d ∈ q.support, monomial d.some ((q.coeff d : k) * θ ^ d none) := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => w315283 θ d _
  have hF : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ logHeight₁ θ := zero_le_logHeight₁ θ
  have hcoeff : ∀ d ∈ q.support, (q.coeff d).natAbs ≤ 2 ^ g := fun d hd =>
    (Finset.single_le_sum (f := fun a => (q.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hq.2
  have w712323 : q.support.card ≤ 2 ^ g := by
    calc q.support.card = ∑ d ∈ q.support, 1 := by simp
      _ ≤ ∑ d ∈ q.support, (q.coeff d).natAbs :=
          Finset.sum_le_sum fun d hd => Int.natAbs_pos.2 (mem_support_iff.1 hd)
      _ ≤ 2 ^ g := hq.2
  have w203211 : ∀ {N : ℕ}, N ≤ 2 ^ g → Real.log N ≤ g := fun {N} hN => by
    rcases Nat.eq_zero_or_pos N with rfl | w595136
    · simp
    calc Real.log N ≤ Real.log ((2 : ℝ) ^ g) := Real.log_le_log (by exact_mod_cast w595136) (by exact_mod_cast hN)
      _ = g * Real.log 2 := Real.log_pow _ _
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
      _ = g := mul_one _
  have w220495 : ∀ d ∈ q.support, w913095 (monomial d.some ((q.coeff d : k) * θ ^ d none)) ≤
      finrank ℚ k * g + g * logHeight₁ θ := fun d hd => by
    refine (w240297 _ _).trans ((logHeight₁_mul_le _ _).trans ?_)
    rw [logHeight₁_pow]
    have he : d none ≤ g := by
      refine le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hq.1)
      by_cases h0 : d none = 0
      · rw [h0]; exact Nat.zero_le _
      · exact Finset.single_le_sum (f := fun v => d v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h0)
    have hn : logHeight₁ ((q.coeff d : ℤ) : k) ≤ finrank ℚ k * g := by
      have h1 : logHeight₁ ((q.coeff d : ℤ) : k) = logHeight₁ (((q.coeff d).natAbs : ℕ) : k) := by
        rcases Int.natAbs_eq (q.coeff d) with h | h
        · conv_lhs => rw [h]
          simp
        · conv_lhs => rw [h]
          simp
      rw [h1]
      have w713276 : (q.coeff d).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (mem_support_iff.1 hd)
      exact (w439130.V.v756704.w556068 k _ w713276).trans
        (mul_le_mul_of_nonneg_left (w203211 (hcoeff d hd)) hF)
    have : (d none : ℝ) * logHeight₁ θ ≤ g * logHeight₁ θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast he) hT
    linarith
  have hcard : (q.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast w712323
  rw [hp]
  refine (w962069 _ _).trans ?_
  have h1 : (∑ d ∈ q.support, ((monomial d.some ((q.coeff d : k) * θ ^ d none)).support.card : ℝ)) ≤
      q.support.card := by
    have : ∀ d ∈ q.support, ((monomial d.some ((q.coeff d : k) * θ ^ d none)).support.card : ℝ) ≤ 1 :=
      fun d _ => by exact_mod_cast (Finset.card_le_card support_monomial_subset).trans (by simp)
    simpa using Finset.sum_le_sum this
  have h2 : ∑ d ∈ q.support, w913095 (monomial d.some ((q.coeff d : k) * θ ^ d none)) ≤
      q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) := by
    refine (Finset.sum_le_sum w220495).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (finrank ℚ k : ℝ) * Real.log q.support.card ≤ finrank ℚ k * g :=
    mul_le_mul_of_nonneg_left (w203211 w712323) hF
  have hc0 : (0 : ℝ) ≤ q.support.card := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  calc _ ≤ (q.support.card : ℝ) * (finrank ℚ k * g) + q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) := by
        gcongr
    _ ≤ (2 ^ g : ℝ) * (2 * g * (finrank ℚ k + logHeight₁ θ)) := by
        have : (q.support.card : ℝ) * (finrank ℚ k * g) + q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) ≤
            q.support.card * (2 * g * (finrank ℚ k + logHeight₁ θ)) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hg0 hT, mul_nonneg hF hg0]) hc0
        exact this.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = (g * 2 ^ (g + 1) : ℝ) * (finrank ℚ k + logHeight₁ θ) := by ring

theorem w633062 {τ : Type} (θ : k) (q : MvPolynomial (Option τ) ℤ) :
    (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k).totalDegree ≤ q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [w315283]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  rw [Finsupp.sum_option_index d (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

theorem w425495 {G : ℕ → ℕ} (hG : w767388 G) (hR : w805659.w210951 G) {g r m n : ℕ} {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : w536890 g fun _ : Unit => θ) (hmn : m + n + r ≤ g)
    {ρ₁ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (w691115 : ∀ i, v686540 g θ (ρ₁ i))
    (hls : ∀ j l, ∃ q, v992012 g q ∧ aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) :
    ∑ i, w913095 (ρ₁ i) + ∑ j, ∑ l, w913095 (law j l) + (finrank ℚ k : ℝ) ≤
      ((G^[2] g : ℕ) : ℝ) ^ (G^[2] g + 12) := by
  set A := G^[2] g with hA
  have hgA : g + 2 ≤ A := (hG.w188650 g).trans (le_trans (by omega) (hG.w188650 (G g)))
  have w091380 : G g + 2 ≤ A := hG.w188650 (G g)
  have hfin : finrank ℚ k ≤ g := v259755 hθ hex
  have w196146 : logHeight₁ θ ≤ finrank ℚ k * G g := w443546 hR hex
  have hK : m + n * (r + 1) ≤ A ^ 3 := by
    have h1 : m + n * (r + 1) ≤ A + A * A := add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
    have h2 : A + A * A ≤ A ^ 3 := by nlinarith
    omega
  have hB : g * 2 ^ (g + 1) ≤ A ^ (A + 1) := by
    have h1 : 2 ^ (g + 1) ≤ A ^ A :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : g + 1 ≤ A)).trans (Nat.pow_le_pow_left (by omega) _)
    calc g * 2 ^ (g + 1) ≤ A * A ^ A := Nat.mul_le_mul (by omega) h1
      _ = A ^ (A + 1) := by ring
  have hs0 : (finrank ℚ k : ℝ) + logHeight₁ θ ≤ (A : ℝ) ^ 3 := by
    have h1 : (finrank ℚ k : ℝ) * G g ≤ (A : ℝ) * A :=
      mul_le_mul (by exact_mod_cast (by omega : finrank ℚ k ≤ A)) (by exact_mod_cast (by omega : G g ≤ A))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : (A : ℝ) + A * A ≤ (A : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
      nlinarith
    have h3 : (finrank ℚ k : ℝ) ≤ A := by exact_mod_cast (by omega : finrank ℚ k ≤ A)
    linarith
  have w404670 : (0 : ℝ) ≤ finrank ℚ k + logHeight₁ θ := add_nonneg (Nat.cast_nonneg _) (zero_le_logHeight₁ θ)
  set C₀ : ℝ := ((g * 2 ^ (g + 1) : ℕ) : ℝ) * (finrank ℚ k + logHeight₁ θ) with hC₀
  have w178376 : ∀ i, w913095 (ρ₁ i) ≤ C₀ := fun i => by
    obtain ⟨q, hq, he⟩ := w691115 i
    rw [← he]
    unfold w607049.w809924
    refine (w336173 θ hq).trans (le_of_eq ?_)
    rw [hC₀]
    push_cast
    ring
  have hlh : ∀ j l, w913095 (law j l) ≤ C₀ := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    simpa [hC₀] using w336173 θ hq
  have w703883 : ∑ i, w913095 (ρ₁ i) ≤ m * C₀ := by
    refine (Finset.sum_le_sum fun i _ => w178376 i).trans ?_
    simp
  have w182475 : ∑ j, ∑ l, w913095 (law j l) ≤ n * ((r + 1) * C₀) := by
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hlh j l).trans ?_
    simp
  have w514439 : C₀ ≤ (A : ℝ) ^ (A + 1) * (A : ℝ) ^ 3 :=
    mul_le_mul (by exact_mod_cast hB) hs0 w404670 (by positivity)
  have w205450 : (m : ℝ) + n * (r + 1) ≤ (A : ℝ) ^ 3 := by exact_mod_cast hK
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have w819175 : 0 ≤ C₀ := by positivity
  have w546687 : (finrank ℚ k : ℝ) ≤ A := by exact_mod_cast (by omega : finrank ℚ k ≤ A)
  have w626069 : (A : ℝ) ≤ (A : ℝ) ^ (A + 7) := le_self_pow₀ (by linarith) (by omega)
  calc ∑ i, w913095 (ρ₁ i) + ∑ j, ∑ l, w913095 (law j l) + (finrank ℚ k : ℝ)
      ≤ ((m : ℝ) + n * (r + 1)) * C₀ + A := by nlinarith
    _ ≤ (A : ℝ) ^ 3 * ((A : ℝ) ^ (A + 1) * (A : ℝ) ^ 3) + A := by gcongr
    _ = (A : ℝ) ^ (A + 7) + A := by ring
    _ ≤ 2 * (A : ℝ) ^ (A + 7) := by linarith
    _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 7) := mul_le_mul_of_nonneg_right hA2 (by positivity)
    _ = (A : ℝ) ^ (A + 8) := by ring
    _ ≤ (A : ℝ) ^ (A + 12) := pow_le_pow_right₀ (by linarith) (by omega)

end w387988.w430892.w121596
