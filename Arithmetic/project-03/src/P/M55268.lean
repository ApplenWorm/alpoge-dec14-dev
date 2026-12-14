module
public import P.M26121
public import P.M55831

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private theorem w238713 {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) :
    w389621 e z m = w429092 e z R m +
      ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖z s‖ = R), e s * z s ^ m := by
  unfold w389621 w429092
  rw [Finset.sum_filter_add_sum_filter_not]

private theorem w139515 {a b : ℂ} (hb : b.im = 0) (hab : ‖a - b‖ < ‖b‖) :
    (0 < a.re ∧ 0 < b.re) ∨ (a.re < 0 ∧ b.re < 0) := by
  have w410707 : b = (b.re : ℂ) := Complex.ext rfl (by simp [hb])
  have hb' : ‖b‖ = |b.re| := by
    conv_lhs => rw [w410707]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |a.re - b.re| < |b.re| := by
    calc |a.re - b.re| = |(a - b).re| := by rw [Complex.sub_re]
      _ ≤ ‖a - b‖ := Complex.abs_re_le_norm _
      _ < ‖b‖ := hab
      _ = |b.re| := hb'
  rcases lt_trichotomy b.re 0 with h | h | h
  · rw [abs_of_neg h] at h1
    have := (abs_lt.mp h1).2
    exact Or.inr ⟨by linarith, h⟩
  · rw [h, abs_zero] at h1
    exact absurd h1 (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at h1
    have := (abs_lt.mp h1).1
    exact Or.inl ⟨by linarith, h⟩

private theorem w884621 (d h : ℕ) : 2 ≤ w230892 d h := by
  unfold w230892
  have := Nat.one_le_pow (d * (4 * h + 1)) 3 (by norm_num)
  omega

variable {K : Type} [Field K] [NumberField K]

private theorem w008619 (w060308 : w663054) (w170365 : w643663)
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {n h : ℕ}
    (α e : Fin n → K) (hα0 : ∀ s, α s ≠ 0) (w066438 : ∀ s, w321066 (α s) ≤ h)
    (w845982 : ∀ s, w321066 (e s) ≤ h) {R : ℝ} (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R)
    (hR : ∀ s, ‖σ (α s)‖ ≤ R) (m : ℕ) :
    ‖∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), σ (e s) * σ (α s) ^ m‖ ≤
      n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (w230892 (Module.finrank ℚ K) h : ℝ)) * R) ^ m) := by
  have hG : (1 : ℝ) ≤ w230892 (Module.finrank ℚ K) h := by
    exact_mod_cast Nat.le_of_succ_le (w884621 _ h)
  have w736210 : 0 ≤ 1 - 1 / (w230892 (Module.finrank ℚ K) h : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hG
  have w221876 : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have w220495 : ∀ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R),
      ‖σ (e s) * σ (α s) ^ m‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (w230892 (Module.finrank ℚ K) h : ℝ)) * R) ^ m := by
    intro s hs
    have hs' : ¬ ‖σ (α s)‖ = R := (Finset.mem_filter.mp hs).2
    have hlt : ‖σ (α s)‖ < ‖σ (α s₀)‖ := hs₀ ▸ lt_of_le_of_ne (hR s) hs'
    have w328243 := w060308 K σ τ hστ (α s) (α s₀) h (hα0 s) (hα0 s₀) (w066438 s) (w066438 s₀) hlt
    rw [hs₀] at w328243
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) w328243 m) (by positivity)
      (Real.exp_pos _).le
    exact ((w170365 K).2.2.2.2.2 σ (e s)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (w845982 s) (Nat.cast_nonneg _)))
  have hcard : ((Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), ‖σ (e s) * σ (α s) ^ m‖ :=
        norm_sum_le _ _
    _ ≤ (Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card •
          (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
            ((1 - 1 / (w230892 (Module.finrank ℚ K) h : ℝ)) * R) ^ m) :=
        Finset.sum_le_card_nsmul _ _ _ w220495
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem w832627 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (w368621 : w498912)
    (w765761 : w283715 A) (σ : K →+* ℂ) {n h D : ℕ} (α e : Fin n → K)
    (hα : w792472 α) (he0 : ∀ s, e s ≠ 0) (w066438 : ∀ s, w321066 (α s) ≤ h)
    (w845982 : ∀ s, w321066 (e s) ≤ h) (hD : Real.log |(discr K : ℝ)| ≤ D) {R : ℝ}
    (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R) (t A' : ℕ)
    (hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K) t ≤ A') (m : ℕ)
    (hm : (A' : ℝ) * (1 + 2 * n * h + D) ≤ m) :
    R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (t + 1)))) ≤
      ‖w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m‖ := by
  have w221876 : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have hmem : s₀ ∈ Finset.univ.filter (fun s => ‖σ (α s)‖ = R) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩
  have hcard : 1 ≤ (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card :=
    Finset.card_pos.mpr ⟨s₀, hmem⟩
  have w203073 : (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  rcases Nat.lt_or_ge 1 (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, i₀, hi₀⟩ : ∃ ι : Fin (Finset.univ.filter
        (fun s => ‖σ (α s)‖ = R)).card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ s ∈ Finset.univ.filter
          (fun s => ‖σ (α s)‖ = R), f s) ∧ ∃ i₀, ι i₀ = s₀ := by
      refine ⟨fun j => ((Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin.symm j : Fin n),
        fun i j hij => (Finset.equivFin _).symm.injective (Subtype.ext hij), fun f => ?_,
        (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin ⟨s₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)) f]
      exact Equiv.sum_comp (Finset.equivFin _).symm (fun x => f x.1)
    have hnr : w792472 (fun j => α (ι j)) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have w795580 : ∀ j, (Polynomial.C (e (ι j))).natDegree ≤ 0 :=
      fun j => (Polynomial.natDegree_C _).le
    have hP : ∀ j, w819823 (fun i : Fin (0 + 1) => (Polynomial.C (e (ι j))).coeff i) =
        w321066 (e (ι j)) := by
      intro j
      unfold w321066
      congr 1
      funext i
      fin_cases i
      simp
    have w225589 : ∀ x : Fin (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card → K,
        (∀ j, w321066 (x j) ≤ h) → ∑ j, w321066 (x j) ≤ n * h := by
      intro x hx
      calc ∑ j, w321066 (x j) ≤ ∑ _j : Fin (Finset.univ.filter
            (fun s => ‖σ (α s)‖ = R)).card, (h : ℝ) := Finset.sum_le_sum fun j _ => hx j
        _ = (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card * h := by simp
        _ ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast w203073) (Nat.cast_nonneg _)
    obtain ⟨hF, hg⟩ := w368621 K _ (fun j => α (ι j))
    have w569623 := hF.trans (w225589 _ fun j => w066438 _)
    have hrec : w561748 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) =
        w819823 (fun j => α (ι j)) + ∑ j, w321066 (e (ι j)) := by
      unfold w561748
      congr 1
      exact Finset.sum_congr rfl fun j _ => hP j
    have w285666 : (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0
        (Module.finrank ℚ K) t : ℝ) *
          (1 + w561748 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
            Real.log |(discr K : ℝ)|) ≤ m := by
      have hX : 1 + w561748 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
          Real.log |(discr K : ℝ)| ≤ 1 + 2 * n * h + D := by
        rw [hrec]
        linarith [w225589 _ fun j => w845982 (ι j)]
      calc _ ≤ (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0 (Module.finrank ℚ K) t : ℝ) *
            (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
        _ ≤ (A' : ℝ) * (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hA' _ w203073) (by positivity)
        _ ≤ m := hm
    have w793207 := w765761 _ 0 (Module.finrank ℚ K) t h2 K rfl (fun j => α (ι j))
      (fun j => Polynomial.C (e (ι j))) hnr w795580 m w285666 (InfinitePlace.mk σ) i₀
      (by rw [Polynomial.eval_C]; exact he0 _)
    have hV : ∑ j, σ (e (ι j)) * σ (α (ι j)) ^ m =
        w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m := by
      unfold w429092
      exact hsum fun s => σ (e s) * σ (α s) ^ m
    simp only [InfinitePlace.apply, Polynomial.eval_C, map_sum, map_mul, map_pow] at w793207
    rw [hV, hi₀, hs₀] at w793207
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg w221876 _)) w793207
    have hgn : v818239 (fun j => α (ι j)) ≤ n * h := hg.trans w569623
    have h3 : 1 / ((t : ℝ) + 1) * m * v818239 (fun j => α (ι j)) ≤ 1 / ((t : ℝ) + 1) * m * (n * h) :=
      mul_le_mul_of_nonneg_left hgn (by positivity)
    have h4 : 1 / ((t : ℝ) + 1) * m * (n * h) = m * ((n * h : ℝ) / (t + 1)) := by ring
    have h5 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * h := by positivity
    linarith
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 hcard)
    have w994966 : a = s₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst w994966
    have hV : w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m = σ (e a) * σ (α a) ^ m := by
      unfold w429092
      rw [ha, Finset.sum_singleton]
    rw [hV, norm_mul, norm_pow, hs₀, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg w221876 _)
    refine le_trans (Real.exp_le_exp.mpr ?_) (w777965 K σ (e a) (he0 a))
    have h3 : (Module.finrank ℚ K : ℝ) * w819823 ![e a] ≤ (Module.finrank ℚ K : ℝ) * h :=
      mul_le_mul_of_nonneg_left (w845982 a) (Nat.cast_nonneg _)
    have h4 : (0 : ℝ) ≤ m * ((n * h : ℝ) / (t + 1)) := by positivity
    linarith

theorem w725581 : w866871 := by
  intro A w060308 w093715 w170365 w368621 w765761 K _ _ σ τ hστ n h D α e hα he0 w066438 w845982 hD hE R w285918 w551013
    m hm
  obtain ⟨s₀, hs₀⟩ := w285918
  have hz : Function.Injective fun s => σ (α s) := by
    intro i j hij
    by_contra w713276
    have hij' : α i = α j := σ.injective hij
    apply hα.2 i j w713276 1 one_pos
    rw [hij', div_self (hα.1 j), one_pow]
  have w699624 := w093715 n _ _ hz hE R m
  refine ⟨w699624, ?_⟩
  apply w139515 w699624
  rw [w238713 _ _ R m, add_sub_cancel_left]
  have w221876 : 0 < R := hs₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 s₀))
  have w495959 := w884621 (Module.finrank ℚ K) h
  obtain ⟨G, w281082⟩ : ∃ G : ℝ, G = w230892 (Module.finrank ℚ K) h := ⟨_, rfl⟩
  have w688451 : 2 ≤ G := by rw [w281082]; exact_mod_cast w495959
  have hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K)
      (2 * w230892 (Module.finrank ℚ K) h * n * h) ≤ (Finset.range (n + 1)).sup
        (fun n' => A n' 0 (Module.finrank ℚ K)
          (2 * w230892 (Module.finrank ℚ K) h * n * h)) :=
    fun k hk => Finset.le_sup (f := fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * w230892 (Module.finrank ℚ K) h * n * h))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hm1 : (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * w230892 (Module.finrank ℚ K) h * n * h)) * (1 + 2 * n * h + D) ≤ m :=
    le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hm
  have w304552 : 2 * w230892 (Module.finrank ℚ K) h * (n + 2 * Module.finrank ℚ K * h) + 1
      ≤ m := le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 1) hm
  set S := (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * w230892 (Module.finrank ℚ K) h * n * h)) with hS
  clear_value S
  have w490736 : (S : ℝ) * (1 + 2 * n * h + D) ≤ m := by
    exact_mod_cast hm1
  have w281586 : 2 * G * (n + 2 * (Module.finrank ℚ K : ℝ) * h) + 1 ≤ m := by
    rw [w281082]
    exact_mod_cast w304552
  have w800715 := w832627 A w368621 w765761 σ α e hα he0 w066438 w845982 hD s₀ hs₀ _ _ hA' m w490736
  have w974735 := w008619 w060308 w170365 σ τ hστ α e hα.1 w066438 w845982 s₀ hs₀ w551013 m
  rw [← w281082] at w974735
  have ht : (((2 * w230892 (Module.finrank ℚ K) h * n * h : ℕ) : ℝ)) = 2 * G * n * h := by
    rw [w281082]
    push_cast
    ring
  rw [ht] at w800715
  refine lt_of_le_of_lt w974735 (lt_of_lt_of_le ?_ w800715)
  have w736210 : 0 < G := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Fin.pos s₀
    exact_mod_cast this
  have hq : (n * h : ℝ) / (2 * G * n * h + 1) ≤ 1 / (2 * G) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have w125084 : (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m / (2 * G) := by
    calc (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m * (1 / (2 * G)) :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = m / (2 * G) := by ring
  have w763151 : (n : ℝ) + 2 * ((Module.finrank ℚ K : ℝ) * h) < m / (2 * G) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have w117673 : (m : ℝ) / G = m / (2 * G) + m / (2 * G) := by
    field_simp
    ring
  have w036682 : (n : ℝ) + (Module.finrank ℚ K : ℝ) * h - m / G <
      -((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (2 * G * n * h + 1))) := by
    linarith
  have w596979 : 0 ≤ 1 - 1 / G := by
    rw [sub_nonneg, div_le_one w736210]
    linarith
  have w462571 : (1 - 1 / G) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / G) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ w596979 (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  calc (n : ℝ) * (Real.exp ((Module.finrank ℚ K : ℝ) * h) * ((1 - 1 / G) * R) ^ m)
      ≤ Real.exp n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
          (Real.exp (-(m / G)) * R ^ m)) := by
        rw [mul_pow]
        refine mul_le_mul hn (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right w462571 (pow_nonneg w221876.le _)) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = R ^ m * Real.exp (n + (Module.finrank ℚ K : ℝ) * h - m / G) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
    _ < R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h +
          m * ((n * h : ℝ) / (2 * G * n * h + 1)))) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr w036682) (pow_pos w221876 m)

end w439130.v447140.v804606
