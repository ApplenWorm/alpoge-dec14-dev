import P.M26910
import P.M04381

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130

def w947420 {F : Type} [Field F] [NumberField F] {N q : ℕ} (r : ℕ) (T : Finset (FinitePlace F))
    (w461042 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ) (g : Fin q × Fin N) :
             Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => w461042 v = g.1), v.maximalIdeal.asIdeal ^ (a v g.2 / r)

theorem w320504 {c m r : ℕ} (a : ℕ) (hc : 0 < c) (hr : r = c * (m + 1)) :
    (1 - 1 / (c : ℝ)) * a - r ≤ ((r - m : ℕ) : ℝ) * (a / r : ℕ) := by
  have hm : m + 1 ≤ r := hr ▸ Nat.le_mul_of_pos_left _ hc
  have h₁ : (a : ℝ) ≤ r * (a / r : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod a r).symm.trans_le
        (Nat.add_le_add_left (Nat.mod_lt a (by omega)).le _)
  have h₂ : (m : ℝ) * (a / r : ℕ) ≤ 1 / c * a := by
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast hc), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (hr ▸ Nat.mul_le_mul_left c m.le_succ)).trans
        (Nat.mul_div_le a r)
  rw [Nat.cast_sub (by omega)]
  linarith

theorem w755273 {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (x : ι → 𝓞 F) :
    v896959.w168457 (∏ i ∈ s, x i) ≤ ∑ i ∈ s, v896959.w168457 (x i) := by
  refine (w319334 _ (∏ i ∈ s, max 1 (house (x i : F)))
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
        le_max_left _ _)
    fun φ => ?_).trans_eq (Real.log_prod fun _ _ => by positivity)
  simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_embedding_le_house _ φ).trans (le_max_right _ _)

theorem w528187 (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * w988487 N q t + 1 ≤ w993189 N q d t ∧ 3 + 6 * N * w362988 N q t * d ≤ w993189 N q d t := by
  have hr : 0 < w362988 N q t := by unfold w362988; positivity
  have hl : 1 ≤ w852908 N q t := by
    show 0 < _
    unfold w852908
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold w786239; omega))
        (by omega)
  have h4 : 2 ≤ w016952 N q t := hN.trans (Nat.le_mul_of_pos_left N hq)
  have hgs : w492922 N q t = w852908 N q t * N * w362988 N q t := rfl
  have hw : w492922 N q t * w016952 N q t * (8 * d * N + 8) + 4 * N + 4 ≤ w993189 N q d t := by
    unfold w993189; omega
  constructor
  · have hG : 2 * w988487 N q t ≤ w492922 N q t :=
      calc _ ≤ N * (w362988 N q t * w852908 N q t) := Nat.mul_le_mul hN
            (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = _ := by rw [hgs]; ring
    have : 6 * N * (d + 2) * w988487 N q t ≤ w492922 N q t * w016952 N q t * (8 * d * N + 8) :=
      calc _ = 2 * w988487 N q t * (3 * N * (d + 2)) := by ring
        _ ≤ w492922 N q t * (2 * (8 * d * N + 8)) := Nat.mul_le_mul hG (by nlinarith)
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)).trans_eq (mul_assoc _ _ _).symm
    omega
  · have hA : 6 * N * w362988 N q t * d ≤ N * w362988 N q t * (8 * d * N) := by
      have h0 : 6 * (N * w362988 N q t * d) ≤ (8 * N) * (N * w362988 N q t * d) :=
          Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * w362988 N q t * d = 6 * (N * w362988 N q t * d) := by ring
        _ ≤ (8 * N) * (N * w362988 N q t * d) := h0
        _ = N * w362988 N q t * (8 * d * N) := by ring
    have hB : 1 ≤ N * w362988 N q t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ w852908 N q t * w016952 N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * w362988 N q t * d ≤ w492922 N q t * w016952 N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * w362988 N q t * d ≤ N * w362988 N q t * (8 * d * N) + N * w362988 N q t * 8 := by omega
        _ = N * w362988 N q t * (8 * d * N + 8) := by ring
        _ ≤ (w852908 N q t * w016952 N q t) * (N * w362988 N q t * (8 * d * N + 8)) :=
            Nat.le_mul_of_pos_left _ hln
        _ = w492922 N q t * w016952 N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

theorem w480112 (w675665 : w510321) : w741936 w248940 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T w461042 y _hy a J w439617 w064672 w672631 w472461 w107972 w556473 w513829 w251034
  replace w251034 := PLift.up w251034
  have hN1 : 1 ≤ N := by omega
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w751008 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have card : Fintype.card (Fin q × Fin N) = w016952 N q t := by simp [w016952]
  obtain ⟨v₀⟩ := w344309 (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (w461042 v₀).elim0)
  have w003307 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (w003307 v).le
  have w679236 : ∀ g, (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => w461042 v = g.1), (Ideal.absNorm v.maximalIdeal.asIdeal :
          ℝ) ^ (a v g.2 / w362988 N q t) := by
    intro g
    simp only [w947420, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have w631038 : ∀ g, (0 : ℝ) < Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g) := by
    intro g
    rw [w679236]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [w003307 v]) _
  have w304639 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g) := by exact_mod_cast w631038 g
    exact_mod_cast h
  have w591960 : ∀ g, w947420 (w362988 N q t) T w461042 a g ≠ ⊥ := by
    intro g h
    have h1 := w631038 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have w977939 : ∀ g, Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) =
      ∑ v ∈ T.filter (fun v => w461042 v = g.1),
      ((a v g.2 / w362988 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [w679236, Real.log_prod (fun v _ => (pow_pos (by linarith [w003307 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have w828175 : ∑ g, Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) = ∑ v ∈ T,
      ((∑ i, a v i / w362988 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    simp_rw [w977939, Nat.cast_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right, Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_fiberwise T w461042 fun v =>
      ((a v i / w362988 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have w067121 : ∑ g, Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) ≤ 6 * (d : ℝ) * N * J :=
    w828175.trans_le (le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _)) (hlg v)) w472461)
  have w679438 : ∀ g, Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (w304639 g')) (Finset.mem_univ g)).trans w067121
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have w054555 : 1 ≤ w715702 B := le_max_left _ _
  have w240610 : 0 ≤ Real.log (w715702 B) := Real.log_nonneg w054555
  have hH : w758976 B = 1 + Real.log |(discr F : ℝ)| + Real.log (w715702 B) := rfl
  have w119855 : 1 ≤ w758976 B := by rw [hH]; linarith
  have hS0 : 0 ≤ w730594 F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w126156 : w730594 F d ≤ w087953 d * w758976 B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have w632629 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) w513829
  have w133564 : ∀ X Y : ℕ, X ≤ 2 + w016952 N q t * d + (d + 2) * w492922 N q t * w016952 N q t +
      w492922 N q t * w016952 N q t * d + w016952 N q t + w362988 N q t * w016952 N q t * d + w362988 N q t * d →
      Y ≤ N + 1 → w087953 d * X + Y ≤ w248940 N q d t u := by
    intro X Y hX hY
    unfold w248940
    have := Nat.mul_le_mul_left (w087953 d) hX
    omega
  have w472424 : ∀ X Y : ℕ, w087953 d * X + Y ≤ w248940 N q d t u →
      (X : ℝ) * w730594 F d + Y * w758976 B ≤ (w248940 N q d t u : ℝ) * w758976 B := by
    intro X Y h
    have h1 : ((w087953 d * X + Y : ℕ) : ℝ) * w758976 B ≤ (w248940 N q d t u : ℝ) * w758976 B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * w730594 F d ≤ X * (w087953 d * w758976 B) :=
        mul_le_mul_of_nonneg_left w126156 (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have w159584 : w730594 F d ≤ J := by
    have h := w472424 1 0 (w133564 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ w947420 (w362988 N q t) T w461042 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (w730594 F d) * (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g) :
          ℝ) ^ ((1 : ℝ) / d) :=
    fun g => w507019 d F hd (w947420 (w362988 N q t) T w461042 a g) (w591960 g)
  choose w916375 w459517 w235109 w878530 using hsg
  have w926313 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {w916375 g} = w947420 (w362988 N q t) T w461042 a g * m :=
      fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (w947420 (w362988 N q t) T w461042 a g)).mpr
        (w459517 g))
  choose m hm using w926313
  have w708502 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact w235109 g h1
  have w194011 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => w708502 g (Ideal.absNorm_eq_zero_iff.mp h)
  have w906811 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast w194011 g
  obtain ⟨M, w357003⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have w415955 : 0 < M := by
    rw [w357003]
    exact Finset.prod_pos fun g _ => by exact_mod_cast w194011 g
  have w377352 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
        (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (w377352 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [w357003]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (w916375 g) : ℝ)| =
      (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (w916375 g)).natAbs : ℝ) = |(Algebra.norm ℤ (w916375 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have w350018 : ∀ g, v896959.w168457 (w916375 g) ≤ w730594 F d + Real.log
      (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (w730594 F d) * (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g) :
        ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0)
          (Real.one_le_rpow (w304639 g) (by positivity))
    refine (w319334 (w916375 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact w878530 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (w631038 g) _).ne', Real.log_exp,
        Real.log_rpow (w631038 g)]
      ring
  have w148125 : ∀ g, v896959.w168457 (w916375 g) ≤ w730594 F d + 6 * N * J := by
    intro g
    have h1 := w350018 g
    have h2 : Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [w679438 g]
    linarith
  have w425990 : ∑ g, v896959.w168457 (w916375 g) ≤ w016952 N q t * w730594 F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [w067121]
    calc ∑ g, v896959.w168457 (w916375 g) ≤ ∑ g, (w730594 F d + Real.log
          (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) / d) :=
          Finset.sum_le_sum fun g _ => w350018 g
      _ = w016952 N q t * w730594 F d + (∑ g, Real.log
          (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have w496657 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * w730594 F d := by
    intro g
    have h1 := (w476106 d F hd (w916375 g)).1
    have hpos : 0 < |(Algebra.norm ℤ (w916375 g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (w631038 g) (by linarith [w906811 g])
    have h2 : Real.log |(Algebra.norm ℤ (w916375 g) : ℝ)| ≤ w439130.v023688 (Algebra.norm ℤ (w916375 g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (w631038 g).ne' (by linarith [w906811 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (w350018 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (w730594 F d + Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) / d) =
        d * w730594 F d + Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) := by
      field_simp
    linarith
  have w260099 : Real.log (M : ℝ) ≤ w016952 N q t * d * w730594 F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [w357003, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (w194011 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : Fin q × Fin N, (d : ℝ) * w730594 F d :=
          Finset.sum_le_sum fun g _ => w496657 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have w840199 : w439130.v023688 M = Real.log M := by
    unfold w439130.v023688
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : Fin q) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ w362988 N q t * ∑ j, B g i j * y b j = w916375 (g, i) ^ w362988 N q t * z := by
    intro g i b
    have w844436 : w947420 (w362988 N q t) T w461042 a (g, i) ^ w362988 N q t ∣ Ideal.span
        {∑ j, B g i j * y b j} := by
      unfold w947420
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ w920957
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          w920957 ((FinitePlace.maximalIdeal_inj v v').mp
                  (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v w573381
        obtain ⟨w674706, w173606⟩ := Finset.mem_filter.mp w573381
        apply w460835
        have hf : w461042 v = g := w173606
        have h1 := w107972 v w674706 i b
        rw [hf] at h1
        have w646658 : w577833 B g i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g i j * y b j : 𝓞 F) : F) := by
          simp only [w577833, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [w646658] at h1
        have w759457 : a v i / w362988 N q t * w362988 N q t ≤ a v i := Nat.div_mul_le_self _ _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [w003307 v]) _)
            (pow_le_pow_right₀ (w003307 v).le w759457))
    have w641729 : m (g, i) ^ w362988 N q t ∣ Ideal.span {(M : 𝓞 F) ^ w362988 N q t} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd (hmM (g, i)) _
    have w157548 : Ideal.span {w916375 (g, i) ^ w362988 N q t} ∣
        Ideal.span {(M : 𝓞 F) ^ w362988 N q t * ∑ j, B g i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm (g, i), mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (w947420 (w362988 N q t) T w461042 a (g, i) ^ _)]
      exact mul_dvd_mul w641729 w844436
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp w157548
  choose w580876 w315725 using hrel
  have hW : ∀ v : FinitePlace F, ∃ f, v (((M ^ w492922 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ f' ∈ Finset.univ.erase f, ∏ i, w916375 (f', i) ^ w988487 N q t : 𝓞 F) : F) := by
    intro v
    refine ⟨w461042 v, ?_⟩
    rw [← Finset.prod_product' (f := fun f' i => w916375 (f', i) ^ w988487 N q t)]
    generalize hs : Finset.univ.erase (w461042 v) ×ˢ (Finset.univ : Finset (Fin N)) = s
    have hnot : ¬ (∏ g ∈ s, w947420 (w362988 N q t) T w461042 a g ^ w988487 N q t) ≤ v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g, hg, hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have w573381 := w685437 v _ _ (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp (Finset.mem_product.mp (hs ▸ hg)).1).1
          (Finset.mem_filter.mp w573381).2.symm
    obtain ⟨z, w453528, w138866⟩ := SetLike.not_le_iff_exists.mp hnot
    apply w365170 v z _ _ w138866
    have e1 : ∀ g, Ideal.span {w916375 g ^ w988487 N q t} =
        w947420 (w362988 N q t) T w461042 a g ^ w988487 N q t * m g ^ w988487 N q t := by
      intro g
      rw [← Ideal.span_singleton_pow, hm g, mul_pow]
    have w157548 : Ideal.span {∏ g ∈ s, w916375 g ^ w988487 N q t} ∣
        (∏ g ∈ s, w947420 (w362988 N q t) T w461042 a g ^ w988487 N q t) * Ideal.span
            {((M ^ w492922 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g ∈ s, m g ^ w988487 N q t ∣ ∏ g ∈ s,
            Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ w492922 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g _ =>
              (pow_dvd_pow_of_dvd (w377352 g) _).trans (pow_dvd_pow _ (w065864 q t hN1))
        _ ∣ ∏ g, Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ w492922 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
        _ = Ideal.span {((M ^ w492922 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, w357003]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp w157548 (Ideal.mul_mem_mul w453528 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, w666939, w588766⟩ := w675665 d F hd (Fin q) (fun f => ∏ i, w916375 (f, i) ^ w988487 N q t)
      (M ^ w492922 N q t)
    (fun f => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (w235109 _))
        (pow_ne_zero _ w415955.ne') hW
  have w659683 : ∀ g, 0 ≤ v896959.w168457 (w916375 g) := fun g => w193309 (w916375 g)
  have hwb := w528187 N q d t hN hq w110546
  have w274851 : w439130.v023688 M ≤ (w248940 N q d t u : ℝ) * w758976 B := by
    have h := w472424 (w016952 N q t * d) 0 (w133564 _ 0 (by omega) (by omega))
    push_cast at h
    rw [w840199]
    linarith
  have w594722 : ∀ g, v896959.w168457 (w916375 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := w148125 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left
        (mul_nonneg (by positivity) w632629) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) w632629
    linarith
  have w137796 : ∀ g, v896959.w168457 (A g) ≤ w993189 N q d t * J := by
    intro g
    have h1 := w588766 g
    have hV : ∑ f, v896959.w168457 (∏ i, w916375 (f, i) ^ w988487 N q t) ≤
        w492922 N q t * (w016952 N q t * w730594 F d) + w988487 N q t * (6 * N * J) :=
      calc _ ≤ ∑ f, ∑ i, (w988487 N q t : ℝ) * v896959.w168457 (w916375 (f, i)) := Finset.sum_le_sum fun f _ =>
            (w755273 _ _).trans (Finset.sum_le_sum fun i _ => w289750 _ _)
        _ = w988487 N q t * ∑ g', v896959.w168457 (w916375 g') := by rw [Finset.mul_sum, Fintype.sum_prod_type]
        _ ≤ w988487 N q t * (w016952 N q t * w730594 F d) + w988487 N q t * (6 * N * J) :=
            (mul_le_mul_of_nonneg_left w425990 (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w065864 q t hN1))
            (by positivity)) le_rfl
    have w679150 := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ).2 (show q ≤ w016952 N q t from Nat.le_mul_of_pos_right q hN1)) hS0
    have hx : w439130.v023688 (M ^ w492922 N q t) ≤ w492922 N q t * (w016952 N q t * d * w730594 F d) := by
      have w844882 : (1 : ℝ) ≤ ((M ^ w492922 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold w439130.v023688
      rw [abs_of_pos (by linarith), max_eq_right w844882]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left w260099 (Nat.cast_nonneg _)
    simp only [Fintype.card_fin] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := w472424 ((d + 2) * w492922 N q t * w016952 N q t + w492922 N q t * w016952 N q t * d + w016952 N q
        t + 1) 0
      (w133564 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * w988487 N q t + 1 : ℕ) : ℝ) * J ≤ w993189 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) w632629
    push_cast at h5
    linarith
  have w626951 : ∀ g i b, v896959.w168457 (w580876 g i b) ≤ w993189 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp
          (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (w556473 b' j))
    have w659220 : ∀ j, house ((B g i j : 𝓞 F) : F) ≤ w715702 B := fun j => by
      unfold w715702
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g i j' : 𝓞 F) : F)).bddAbove j
    have w017120 : house (((∑ j, B g i j * y b j : 𝓞 F)) : F) ≤
        N * (w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (w659220 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * v896959.w168457 (w916375 (g, i)))) with hc0
    have w826582 : 0 < c0 := Real.exp_pos _
    have w055025 := (w476106 d F hd (w916375 (g, i))).2 (w235109 (g, i))
    set Q := (M : ℝ) ^ w362988 N q t * (N * (w715702 B * Real.exp
        ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (w362988 N q t * (((d : ℝ) - 1) * v896959.w168457 (w916375 (g, i)))) with hE
    have w613851 : c0 ^ w362988 N q t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have w146387 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          one_le_mul_of_one_le_of_one_le w054555 e1
      have w694113 : (1 : ℝ) ≤ N * (w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) w694113
    have w400209 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) (w659683 (g, i))))
    have w402477 : ∀ φ : F →+* ℂ, ‖φ ((w580876 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((w916375 (g, i) : 𝓞 F) : F)‖ := by
        have h := w055025 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((w916375 (g, i) : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr
              ((RingOfIntegers.coe_ne_zero_iff).mpr (w235109 (g, i))))
        calc c0 ≤ Real.exp (Real.log ‖φ ((w916375 (g, i) : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have w810129 : ((M : ℤ) : F) ^ w362988 N q t * ((∑ j, B g i j * y b j : 𝓞 F) : F) =
          ((w916375 (g, i) : 𝓞 F) : F) ^ w362988 N q t * ((w580876 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (w315725 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) w810129
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ w362988 N q t ≤ ‖φ ((w916375 (g, i) : 𝓞 F) : F)‖ ^ w362988 N q t :=
        pow_le_pow_left₀ w826582.le hw _
      have w679918 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [w679918] at hn
      have w286368 := norm_nonneg (φ ((w580876 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((w580876 g i b : 𝓞 F) : F)‖ * c0 ^ w362988 N q t ≤ Q := by
        rw [hQ]
        calc ‖φ ((w580876 g i b : 𝓞 F) : F)‖ * c0 ^ w362988 N q t ≤
              ‖φ ((w580876 g i b : 𝓞 F) : F)‖ * ‖φ ((w916375 (g, i) : 𝓞 F) : F)‖ ^ w362988 N q t :=
              mul_le_mul_of_nonneg_left hce w286368
          _ = (M : ℝ) ^ w362988 N q t * ‖φ (((∑ j, B g i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans w017120) (pow_nonneg (by linarith) _)
      calc ‖φ ((w580876 g i b : 𝓞 F) : F)‖ = ‖φ ((w580876 g i b : 𝓞 F) : F)‖ * (c0 ^ w362988 N q t * E) := by
            rw [w613851, mul_one]
        _ = (‖φ ((w580876 g i b : 𝓞 F) : F)‖ * c0 ^ w362988 N q t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have w463900 := w319334 (w580876 g i b) (Q * E)
        (one_le_mul_of_one_le_of_one_le w146387 w400209) w402477
    have w012174 : Real.log (Q * E) = w362988 N q t * Real.log M + (Real.log N + (Real.log (w715702 B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + w362988 N q t * (((d : ℝ) - 1) * v896959.w168457 (w916375 (g, i))) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ w362988 N q t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          mul_pos (by linarith) (Real.exp_pos _)
      have w013477 : (0 : ℝ) < N * (w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
          mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr w013477).ne' (Real.exp_pos _).ne',
          Real.log_mul hMr.ne' w013477.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
            Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [w012174] at w463900
    have w456038 : (w362988 N q t : ℝ) * Real.log M ≤ w362988 N q t * (w016952 N q t * d * w730594 F d) :=
      mul_le_mul_of_nonneg_left w260099 (Nat.cast_nonneg _)
    have w475049 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have w303567 : Real.log (w715702 B) ≤ w758976 B := by rw [hH]; linarith
    have w824431 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have w027522 := mul_le_mul_of_nonneg_right w824431 w632629
    have w353047 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have w629055 : ((d : ℝ) - 1) * v896959.w168457 (w916375 (g, i)) ≤ d * (w730594 F d + 6 * N * J) :=
      mul_le_mul (by linarith) (w148125 (g, i)) (w659683 (g, i)) (by positivity)
    have w839076 := mul_le_mul_of_nonneg_left w629055 (Nat.cast_nonneg (w362988 N q t))
    have w670006 : (N : ℝ) ≤ N * w758976 B := le_mul_of_one_le_right (by positivity) w119855
    have h4 := w472424 (w362988 N q t * w016952 N q t * d + w362988 N q t * d) (N + 1)
        (w133564 _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * w362988 N q t * d : ℕ) : ℝ) * J ≤ w993189 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) w632629
    push_cast at h5
    linarith

  have w169087 : (w852908 N q t : ℝ) * w940780 T a - w852908 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * w786239 N q * J ≤ ∑ g, (w988487 N q t : ℝ) * Real.log |(Algebra.norm ℤ (w916375 g) : ℝ)| := by
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hl : (0 : ℝ) ≤ w852908 N q t := Nat.cast_nonneg _
    have hT : Real.log (w285502 T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Real.log_prod fun v _ => (one_pos.trans (w003307 v)).ne'
    have h1 : (1 - 1 / (48 * N * (t + 1))) * w508213 T a - N * w362988 N q t * Real.log (w285502 T) ≤
        ((w362988 N q t - w401937 N q t : ℕ) : ℝ) * ∑ g,
            Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) := by
      rw [w828175, hT, w508213, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
        w320504 (c := 48 * N * (t + 1)) (a v i) (by positivity)
            (by unfold w362988; ring))) (hlg v)
      simp [Finset.sum_sub_distrib]
    have h2 : w940780 T a ≤ w508213 T a := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (hlg v)
    have h3 : 1 / (48 * N * (t + 1)) * w508213 T a ≤ d * J / (8 * (t + 1)) :=
      (mul_le_mul_of_nonneg_left w472461 (by positivity)).trans_eq (by field_simp; ring)
    have h4 : N * w362988 N q t * Real.log (w285502 T) ≤ d * J / (8 * (t + 1)) := by
      have h := w251034.down
      simp only [w458572, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, le_mul_of_one_le_left w632629 hdR]
    have h5 : ∑ g, Real.log (Ideal.absNorm (w947420 (w362988 N q t) T w461042 a g)) ≤
        ∑ g, Real.log |(Algebra.norm ℤ (w916375 g) : ℝ)| := Finset.sum_le_sum fun g _ => by
      rw [hnorm]
      exact Real.log_le_log (w631038 g) (le_mul_of_one_le_right (w631038 g).le (w906811 g))
    calc _ ≤ w852908 N q t * (w940780 T a - 2 * (d * J / (8 * (t + 1)))) :=
          (sub_le_self _ (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ w852908 N q t * (((w362988 N q t - w401937 N q t : ℕ) : ℝ) * ∑ g,
          Real.log |(Algebra.norm ℤ (w916375 g) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith only [h2, h3, h4])
            (h1.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))) hl
      _ = _ := by rw [← Finset.mul_sum, w988487, Nat.cast_mul]; ring
  refine ⟨w916375, fun x => w580876 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { w905831 := w415955.ne'
      w721049 := w274851
      w004220 := w235109
      w624367 := fun g i b => w315725 g i b
      w207501 := by
        have h := w666939
        push_cast at h
        exact h
      w637182 := w594722
      w141714 := fun x => w626951 x.1 x.2.1 x.2.2
      w736049 := w137796
      w464261 := w169087 }

end w403962.w560503.w338905
