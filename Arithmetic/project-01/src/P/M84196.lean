module
public import P.M55081
public import P.M18494
public import P.M78028
public import P.M32868
import P.M07486
import P.M24340
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

open Filter Topology

private theorem w679935 {σ : Type} (v : σ → w034115 g) (P : MvPolynomial σ ℂ) (x : w144373 g) :
    (MvPolynomial.aeval v P).1 x = MvPolynomial.eval (fun i => (v i).1 x) P := by
  change w999892.v080867 x (MvPolynomial.aeval v P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem w179219 {ι : Type} (s : Finset ι) (F : ι → w034115 g) (x : w144373 g) :
    (∏ i ∈ s, F i).1 x = ∏ i ∈ s, (F i).1 x :=
  map_prod (w999892.v080867 x) F s

private theorem w678875 {M : ℕ} (hM : 0 < M) {F : w034115 g}
    (hF : F ∈ w544918 g M) : w395818 ⊤ M F := by
  unfold w544918 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact (w980476 hM (w666302 g M hF)).mono le_top
  | algebraMap r => exact w995490 M (Subfield.mem_top r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

private theorem w395818.w229993 {L : Subfield ℂ} {M : ℕ} (hM : M ≠ 0) {F : w034115 g}
    (hF : w395818 L M F) {x y : w144373 g} (h0 : y.1 none = x.1 none)
    (hs : ∀ p, ∃ n : ℤ, y.1 (some p) = x.1 (some p) + n * (M : ℂ) ^ 2) : F.1 y = F.1 x := by
  obtain ⟨ι, d, m, a, -, -, -, hF⟩ := hF
  choose n hn using hs
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have ht : ∀ i, w410844 M (d i) (m i) y.1 = w410844 M (d i) (m i) x.1 := by
    intro i
    have hsum : ∑ p, (m i p : ℂ) * y.1 (some p) / (M : ℂ) ^ 2 =
        ∑ p, (m i p : ℂ) * x.1 (some p) / (M : ℂ) ^ 2 + ((∑ p, m i p * n p : ℤ) : ℂ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hn p]
      field_simp
    rw [w410844, w410844, h0, hsum, mul_add, exp_add,
      mul_comm (2 * (Real.pi : ℂ) * I) ((∑ p, m i p * n p : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := (hF y).1
  simp only [ht] at h1
  exact h1.unique (hF x).1

private theorem w398124.w488194 {M : ℕ} (Γ : w398124 g M) {F : w034115 g}
    (hF : F ∈ w544918 g M) : ∃ G ∈ w544918 g M, Γ.v576004 G = F := by
  unfold w544918 at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨S, hS, w045178⟩ := w995457 hF
    obtain ⟨G, hG, w927910⟩ := w045178 Γ
    exact ⟨G, Algebra.subset_adjoin (hS G hG), w927910⟩
  | algebraMap r => exact ⟨algebraMap ℂ (w034115 g) r, Subalgebra.algebraMap_mem _ r, Γ.v576004.commutes r⟩
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', map_add _ _ _⟩
  | mul F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' * G', mul_mem hF' hG', map_mul _ _ _⟩

private theorem w398124.w430899 {M : ℕ} (hM : 0 < M) {Γ Γ' : w398124 g M}
    (h : Γ.w925134 = Γ'.w925134) {F : w034115 g} (hF : F ∈ w544918 g M) :
    Γ.v576004 F = Γ'.v576004 F := by
  have hle : w544918 g M ≤ Γ.v576004.equalizer Γ'.v576004 :=
    Algebra.adjoin_le fun G hG => (AlgHom.mem_equalizer _ _ _).2 (Γ.w156449 hM h hG)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hF)

private theorem w440839 (M : ℕ) : ‖w794249 M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [w794249, h, norm_exp_ofReal_mul_I]

private theorem w393861 {M : ℕ} (Γ : w398124 g M) (x : w144373 g) (a : w935068 g M) :
    ‖(w252331 M a).1 x‖ = ‖Γ.map x.1 none‖ * ‖w667951 M (Γ.act (w144437 x.1)) (Γ.perm a)‖ := by
  have h := congrArg (fun H : w034115 g => H.1 x) (Γ.w327721 a)
  change (w252331 M a).1 x = w794249 M ^ Γ.exponent a * (w252331 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
    at h
  rw [h, w025360, norm_mul, norm_mul, norm_pow, w440839, one_pow, one_mul]
  change ‖Γ.map x.1 none‖ * ‖w667951 M (w144437 (Γ.map x.1)) (Γ.perm a)‖ = _
  rw [Γ.w987717 x]

private theorem w304940 {x y : w594081 g → ℂ} (h : ∀ p, (y (some p)).im = (x (some p)).im) :
    (w144437 y).map Complex.im = (w144437 x).map Complex.im := by
  ext i j
  simp only [Matrix.map_apply, w144437, w412351]
  split_ifs <;> simp [h]

private theorem w027161 (v : w594081 g → ℂ) (p : w574215 g) :
    |(v (some p)).im| ≤ |(w144437 v p.1.1 p.1.2).im| := by
  rw [w144437, w412351, dite_eq_left p.2]
  split_ifs with h
  · have hp : (⟨(p.1.2, p.1.1), h⟩ : w574215 g) = p :=
      Subtype.ext (Prod.ext (le_antisymm h p.2) (le_antisymm h p.2).symm)
    rw [hp, Complex.add_im, ← two_mul, abs_mul, abs_two]
    linarith [abs_nonneg (v (some p)).im]
  · simp

private theorem w782878 {c : ℝ} (hc : 0 < c) {v : w594081 g → ℂ} (w573381 : w149763 c (w144437 v))
    (p : w574215 g) : |(v (some p)).im| ≤ w090844 (w144437 v) / c := by
  rw [le_div_iff₀ hc]
  calc |(v (some p)).im| * c ≤ |(w144437 v p.1.1 p.1.2).im| * c :=
        mul_le_mul_of_nonneg_right (w027161 v p) hc.le
    _ = c * |(w144437 v p.1.1 p.1.2).im| := mul_comm _ _
    _ ≤ (w144437 v p.1.1 p.1.1).im := w573381.2.2.2 _ _
    _ ≤ w090844 (w144437 v) := Finset.single_le_sum (f := fun j => (w144437 v j j).im)
        (fun j _ => hc.le.trans (w573381.2.2.1 j)) (Finset.mem_univ _)

private def w139042 (c : ℝ) : Set (w594081 g → ℂ) :=
  {y | (∀ v : Fin g → ℝ, c * ∑ j, (w144437 y).map Complex.im j j * v j ^ 2 ≤
      v ⬝ᵥ (w144437 y).map Complex.im *ᵥ v) ∧ ∀ j, c ≤ (w144437 y).map Complex.im j j}

private theorem w221871 (i j : Fin g) :
    Continuous fun y : w594081 g → ℂ => w144437 y i j := by
  simp only [w144437, w708874, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem w307964 (c : ℝ) : IsClosed (w139042 (g := g) c) := by
  simp only [w139042, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun j => isClosed_le continuous_const ?_)
  · simp only [Matrix.map_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_im.comp (w221871 j j)).mul continuous_const)
  · have he : (fun y : w594081 g → ℂ => v ⬝ᵥ (w144437 y).map Complex.im *ᵥ v) =
        fun y => ∑ p, (y (some p)).im * (2 * (v p.1.1 * v p.1.2)) :=
      funext fun y => w804830 _ v
    rw [he]
    fun_prop
  · exact Complex.continuous_im.comp (w221871 j j)

private theorem w285288 {c : ℝ} (hc : 0 < c) {y : w594081 g → ℂ} (hy : y ∈ w139042 c) :
    w137641 (w144437 y) := by
  refine (w349358 _).2 fun v w573381 => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w573381
  have hpos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (Finset.single_le_sum
    (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : c * ∑ i, v i ^ 2 ≤ ∑ i, (w144437 y).map Complex.im i i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (sq_nonneg _)
  have h2 : 0 < v ⬝ᵥ (w144437 y).map Complex.im *ᵥ v :=
    (mul_pos hc (mul_pos hc hpos)).trans_le ((mul_le_mul_of_nonneg_left h1 hc.le).trans (hy.1 v))
  exact h2.trans_eq (w804830 _ v)

private def w933661 (M : ℕ) (v : w594081 g → ℂ) : w594081 g → ℂ :=
  fun o => o.elim (v none) fun p => v (some p) - ((⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 : ℝ) : ℂ)

private theorem w540506 (M : ℕ) (v : w594081 g → ℂ) (p : w574215 g) :
    (w933661 M v (some p)).im = (v (some p)).im := by
  simp only [w933661, Option.elim_some, Complex.sub_im, Complex.ofReal_im, sub_zero]

private theorem w564805 (M : ℕ) (v : w594081 g → ℂ) (p : w574215 g) :
    ∃ n : ℤ, w933661 M v (some p) = v (some p) + n * (M : ℂ) ^ 2 :=
  ⟨-⌊(v (some p)).re / (M : ℝ) ^ 2⌋, by simp only [w933661, Option.elim_some]; push_cast; ring⟩

private theorem w728030 {M : ℕ} (hM : 0 < M) (v : w594081 g → ℂ) (p : w574215 g) :
    |(w933661 M v (some p)).re| ≤ (M : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((v (some p)).re / (M : ℝ) ^ 2)) hP.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((v (some p)).re / (M : ℝ) ^ 2)) hP
  have e : (v (some p)).re / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 = (v (some p)).re := div_mul_cancel₀ _ hP.ne'
  have w795422 : (w933661 M v (some p)).re =
      (v (some p)).re - ⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 := by
    simp only [w933661, Option.elim_some, Complex.sub_re, Complex.ofReal_re]
  rw [w795422, abs_le]
  constructor <;> nlinarith

private theorem w263119 (M : ℕ) {v : w594081 g → ℂ} (w573381 : v ∈ w144373 g) :
    w933661 M v ∈ w144373 g := by
  have hv' : w137641 (w144437 v) := w573381
  change w137641 (w144437 (w933661 M v))
  exact ⟨w047290 _, by rw [w304940 (w540506 M v)]; exact hv'.2⟩

private theorem w634037 {e : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {E : ℕ → ℂ} {d : ℕ}
    (hrel : ∀ n, ∑ j ∈ Finset.range (d + 1), e n j * u n ^ j = 0)
    (he : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (E j))) (hE : E 0 ≠ 0) {R : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ ‖u n‖ := by
  set R' := max R 0
  set K := ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j + 1
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have w076856 : 0 < ‖E 0‖ := norm_pos_iff.2 hE
  refine ⟨‖E 0‖ / 2 / K, by positivity, ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, ‖e n (j + 1)‖ ≤ ‖E (j + 1)‖ + 1 :=
    (eventually_all_finset _).2 fun j _ =>
      ((he (j + 1)).norm.eventually_lt_const (lt_add_one _)).mono fun n h => h.le
  have h0 : ∀ᶠ n in atTop, ‖E 0‖ / 2 < ‖e n 0‖ := (he 0).norm.eventually_const_lt (by linarith)
  filter_upwards [hu, hb, h0] with n w916552 w872332 w729378
  have hsplit := hrel n
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsplit
  have heq : e n 0 = -(u n * ∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j) := by
    rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ ≤ K := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖e n (j + 1)‖ * ‖u n‖ ^ j :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul, norm_pow]))
      _ ≤ ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j :=
          Finset.sum_le_sum fun j hj => mul_le_mul (w872332 j hj)
            (pow_le_pow_left₀ (norm_nonneg _) (w916552.trans (le_max_left _ _)) j) (by positivity) (by positivity)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [div_le_iff₀ hK0]
  calc ‖E 0‖ / 2 ≤ ‖e n 0‖ := w729378.le
    _ = ‖u n‖ * ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ := by rw [heq, norm_neg, norm_mul]
    _ ≤ ‖u n‖ * K := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)


theorem w841679.w279797 {M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∀ N : w841679 g M, ∃ δ₀ : MvPolynomial (w594081 g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : w594081 g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → w144373 g,
        Filter.Tendsto (fun k i => (N.v489398 i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : w144373 g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ w544918 g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  have hc := hL.w219980
  have w646646 := hL.v585129
  have h4 := hL.w047387
  have w418967 : w669896 g M c := hL.w592122 le_rfl
  have hdom := w550369 w646646 hL.w054646
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / 2 := ⟨_, rfl⟩
  have w654677 : 0 < c₀ := by rw [hc₀]; norm_num
  have halg := w841679.w579621 hL
  obtain ⟨w873598, c', hc', w592256⟩ := w634585 g hc
  intro N
  obtain ⟨t₀, ht₀⟩ := w208607 (g := g)
  obtain ⟨σ₀, w645331, w718068⟩ := w138380 w646646 h4 ht₀
  obtain ⟨χ, hχ⟩ : ∃ χ : w034115 g, χ = ∏ s, w252331 M (σ₀ s) := ⟨_, rfl⟩
  have w549795 : χ ≠ 0 := by
    obtain ⟨x₁, hx₁, hκ⟩ := w959643 ht₀ 1
    intro h0
    have h1 : χ.1 x₁ = w941579 M (w708874 t₀) σ₀ := by
      rw [hχ, w179219, w941579]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [w025360, hκ, hx₁, one_mul]
    rw [h0] at h1
    exact w718068 h1.symm
  have w430986 : χ ∈ w544918 g M :=
    hχ ▸ prod_mem fun s _ => Algebra.subset_adjoin (w343485 M (σ₀ s))
  obtain ⟨q, w190203, hq⟩ := (halg N χ w430986).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero w549795)
  have hP : ∀ j, ∃ P : MvPolynomial (w594081 g) ℂ, MvPolynomial.aeval N.v489398 P = (q.coeff j : w034115 g) := by
    intro j
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ N.v489398).le (q.coeff j).2)
  choose P hP using hP
  refine ⟨P 0, fun h0 => w190203 (Subtype.ext ?_), fun w₀ hw₀ x hx => ?_⟩
  · rw [← hP 0, h0, map_zero]
    rfl
  have hrel : ∀ n, ∑ j ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (fun i => (N.v489398 i).1 (x n)) (P j) * χ.1 (x n) ^ j = 0 := by
    intro n
    have h1 : w999892.v080867 (x n) (Polynomial.aeval χ q) = 0 := by rw [hq, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hP j]
    change _ = (MvPolynomial.aeval N.v489398 (P j)).1 (x n) * χ.1 (x n) ^ j
    rw [w679935]
  have he : ∀ j, Tendsto (fun n => MvPolynomial.eval (fun i => (N.v489398 i).1 (x n)) (P j)) atTop
      (𝓝 (MvPolynomial.eval w₀ (P j))) := fun j => ((MvPolynomial.continuous_eval (P j)).tendsto w₀).comp hx
  obtain ⟨w089798, w418097⟩ := N.w578432
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max w089798 0 * (‖w₀‖ + 1) := ⟨_, rfl⟩
  have w671926 : 0 ≤ A := hA ▸ mul_nonneg (le_max_right _ _) (by positivity)
  have hθ : ∀ᶠ n in atTop, ‖fun a => (w252331 M a).1 (x n)‖ ≤ A :=
    (hx.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hA ▸
      (w418097 (x n)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn.le (le_max_right _ _)))
  have w064682 : ∀ y : w144373 g,
      ‖χ.1 y‖ ≤ ‖fun a => (w252331 M a).1 y‖ ^ Fintype.card (w935068 g 2) := by
    intro y
    rw [hχ, w179219, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
      norm_le_pi_norm (fun a => (w252331 M a).1 y) (σ₀ s)
  obtain ⟨L, hL, w452441⟩ := w634037 (e := fun n j => MvPolynomial.eval (fun i => (N.v489398 i).1 (x n)) (P j))
    (u := fun n => χ.1 (x n)) (E := fun j => MvPolynomial.eval w₀ (P j)) hrel he hw₀
    (hθ.mono fun n hn => (w064682 (x n)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
  choose w342320 w904030 using fun n => w418967 _ (x n).2
  have hSn : ∀ n, w149763 c (w144437 ((w342320 n).map (x n).1)) := fun n => by
    rw [(w342320 n).w987717 (x n)]
    exact w904030 n
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (A / c₀) ^ Fintype.card (w935068 g 2) * w873598 := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = -Real.log (L / K) / c' := ⟨_, rfl⟩
  have w926297 : ∀ n, ‖fun a => (w252331 M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      ‖(w342320 n).map (x n).1 none‖ ≤ A / c₀ ∧ w090844 (w144437 ((w342320 n).map (x n).1)) ≤ T₀ := by
    intro n hAn w452441
    obtain ⟨a, ha⟩ := hdom _ (hSn n)
    rw [← hc₀] at ha
    have hκ : ‖(w342320 n).map (x n).1 none‖ ≤ A / c₀ := by
      rw [le_div_iff₀ w654677]
      have h1 := w393861 (w342320 n) (x n) ((w342320 n).perm.symm a)
      rw [Equiv.apply_symm_apply, ← (w342320 n).w987717 (x n)] at h1
      calc ‖(w342320 n).map (x n).1 none‖ * c₀ ≤
            ‖(w342320 n).map (x n).1 none‖ * ‖w667951 M (w144437 ((w342320 n).map (x n).1)) a‖ :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖(w252331 M ((w342320 n).perm.symm a)).1 (x n)‖ := h1.symm
        _ ≤ ‖fun a => (w252331 M a).1 (x n)‖ := norm_le_pi_norm (fun a => (w252331 M a).1 (x n)) _
        _ ≤ A := hAn
    refine ⟨hκ, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : w935068 g 2 → w935068 g M,
        σ' = fun s => (w342320 n).perm (σ₀ ((w342320 n).w132652.symm s)) := ⟨_, rfl⟩
    have w839761 : w778806 σ' := fun s => by
      have h1 := (w342320 n).w261735 _ _ (w645331 ((w342320 n).w132652.symm s))
      rw [Equiv.apply_symm_apply] at h1
      rw [hσ']
      exact h1
    have w773950 : ‖χ.1 (x n)‖ = ‖(w342320 n).map (x n).1 none‖ ^ Fintype.card (w935068 g 2) *
        ‖w941579 M (w144437 ((w342320 n).map (x n).1)) σ'‖ := by
      rw [hχ, w179219, norm_prod, w941579, norm_prod, (w342320 n).w987717 (x n), hσ']
      simp only [w393861 (w342320 n) (x n)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      exact (Equiv.prod_comp (w342320 n).w132652.symm fun s =>
        ‖w667951 M ((w342320 n).act (w144437 (x n).1)) ((w342320 n).perm (σ₀ s))‖).symm
    have hLK : L ≤ K * Real.exp (-c' * w090844 (w144437 ((w342320 n).map (x n).1))) := by
      calc L ≤ ‖χ.1 (x n)‖ := w452441
        _ = _ := w773950
        _ ≤ (A / c₀) ^ Fintype.card (w935068 g 2) *
              (w873598 * Real.exp (-c' * w090844 (w144437 ((w342320 n).map (x n).1)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _) (w592256 M w646646 h4 _ (hSn n) σ' w839761) (norm_nonneg _)
              (pow_nonneg (div_nonneg w671926 w654677.le) _)
        _ = _ := by rw [hK, mul_assoc]
    have hK0 : 0 < K := by
      by_contra hK0
      replace hK0 := not_lt.1 hK0
      nlinarith [Real.exp_pos (-c' * w090844 (w144437 ((w342320 n).map (x n).1)))]
    have w463900 : Real.log (L / K) ≤ -c' * w090844 (w144437 ((w342320 n).map (x n).1)) := by
      rw [Real.log_le_iff_le_exp (div_pos hL hK0), div_le_iff₀ hK0, mul_comm]
      exact hLK
    rw [hT₀, le_div_iff₀ hc']
    calc w090844 (w144437 ((w342320 n).map (x n).1)) * c' =
          -(-c' * w090844 (w144437 ((w342320 n).map (x n).1))) := by ring
      _ ≤ -Real.log (L / K) := neg_le_neg w463900
  obtain ⟨y, hy⟩ : ∃ y : ℕ → w594081 g → ℂ, ∀ n, y n = w933661 M ((w342320 n).map (x n).1) :=
    ⟨_, fun _ => rfl⟩
  have w441031 : ∀ n, y n ∈ w144373 g := fun n => by
    rw [hy n]
    exact w263119 M ((w342320 n).mapsTo (x n).2)
  obtain ⟨w022940, w489504⟩ : ∃ w022940 : ℝ, w022940 = A / c₀ + (M : ℝ) ^ 2 + |T₀| / c := ⟨_, rfl⟩
  have w539986 : 0 ≤ A / c₀ := div_nonneg w671926 w654677.le
  have w236722 : 0 ≤ |T₀| / c := div_nonneg (abs_nonneg _) hc.le
  have hyb : ∀ n, ‖fun a => (w252331 M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      y n ∈ Metric.closedBall 0 w022940 := by
    intro n hAn w452441
    obtain ⟨hκ, hT⟩ := w926297 n hAn w452441
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by rw [w489504]; positivity)]
    intro o
    cases o with
    | none =>
      rw [hy n]
      calc ‖w933661 M ((w342320 n).map (x n).1) none‖ = ‖(w342320 n).map (x n).1 none‖ := rfl
        _ ≤ A / c₀ := hκ
        _ ≤ w022940 := by
          rw [w489504, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
    | some p =>
      rw [hy n]
      calc ‖w933661 M ((w342320 n).map (x n).1) (some p)‖ ≤
            |(w933661 M ((w342320 n).map (x n).1) (some p)).re| +
              |(w933661 M ((w342320 n).map (x n).1) (some p)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M : ℝ) ^ 2 + |T₀| / c := by
          refine add_le_add (w728030 w646646 _ p) ?_
          rw [w540506]
          exact (w782878 hc (hSn n) p).trans
            (div_le_div_of_nonneg_right (hT.trans (le_abs_self _)) hc.le)
        _ ≤ w022940 := by
          rw [w489504, add_assoc]
          exact le_add_of_nonneg_left w539986
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨key, w036682⟩ := Finite.exists_infinite_fiber fun n => (w342320 n).w925134
  have hinf : {n | (w342320 n).w925134 = key}.Infinite := Set.infinite_coe_iff.1 w036682
  obtain ⟨φ₁, hφ₁, w619440⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  have w789555 : ∀ k, (w342320 (φ₁ k)).w925134 = (w342320 (φ₁ 0)).w925134 := fun k => (w619440 k).trans (w619440 0).symm
  have w000881 : ∀ᶠ n in atTop, y n ∈ Metric.closedBall 0 w022940 := (hθ.and w452441).mono fun n hn => hyb n hn.1 hn.2
  obtain ⟨y₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded (x := fun k => y (φ₁ k))
    Metric.isBounded_closedBall (hφ₁.tendsto_atTop.eventually w000881).frequently
  have hyS : ∀ n, y n ∈ w139042 c := by
    intro n
    have hS := hSn n
    have w588651 : (w144437 (y n)).map Complex.im = (w144437 ((w342320 n).map (x n).1)).map Complex.im :=
      w304940 fun p => by rw [hy n, w540506]
    refine ⟨fun v => ?_, fun j => ?_⟩ <;> rw [w588651]
    · exact hS.2.1 v
    · exact hS.2.2.1 j
  have hy₀ : y₀ ∈ w144373 g := w285288 hc
    ((w307964 c).mem_of_tendsto hlim (Eventually.of_forall fun k => hyS _))
  obtain ⟨x₀, hx₀, w428092⟩ := (w342320 (φ₁ 0)).surjOn hy₀
  refine ⟨⟨x₀, hx₀⟩, φ₁ ∘ ψ, hφ₁.comp hψ, fun F hF => ?_⟩
  obtain ⟨F', w343902, hF'⟩ := (w342320 (φ₁ 0)).w488194 hF
  have w104640 := w678875 w646646 w343902
  have w107972 : ∀ k, F.1 (x ((φ₁ ∘ ψ) k)) = F'.1 ⟨y (φ₁ (ψ k)), w441031 _⟩ := by
    intro k
    rw [← hF', w398124.w430899 w646646 (w789555 (ψ k)).symm w343902]
    change F'.1 ⟨(w342320 (φ₁ (ψ k))).map (x (φ₁ (ψ k))).1, (w342320 (φ₁ (ψ k))).mapsTo (x (φ₁ (ψ k))).2⟩ = _
    refine (w104640.w229993 w646646.ne' ?_ fun p => ?_).symm
    · change y (φ₁ (ψ k)) none = _
      rw [hy]
      rfl
    · change ∃ n : ℤ, y (φ₁ (ψ k)) (some p) = _
      rw [hy]
      exact w564805 M _ p
  have w121385 : F.1 ⟨x₀, hx₀⟩ = F'.1 ⟨y₀, hy₀⟩ := by
    rw [← hF']
    change F'.1 ⟨(w342320 (φ₁ 0)).map x₀, (w342320 (φ₁ 0)).mapsTo hx₀⟩ = _
    exact congrArg F'.1 (Subtype.ext w428092)
  rw [w121385]
  refine (tendsto_congr w107972).2 ?_
  exact ((w999892.v887515 F').tendsto _).comp
    ((tendsto_subtype_rng (f := fun k => (⟨y (φ₁ (ψ k)), w441031 _⟩ : w144373 g)) (x := ⟨y₀, hy₀⟩)).2 hlim)


theorem w841679.w513249 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ N : w841679 g M, ∃ δ₀ : MvPolynomial (w594081 g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : w594081 g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → w144373 g,
        Filter.Tendsto (fun k i => (N.v489398 i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : w144373 g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ w544918 g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 =>
    w841679.w279797 (w140021 M hM w646646 h4)⟩

end w439130.w611278
