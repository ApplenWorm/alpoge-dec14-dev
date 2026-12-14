import P.M98322
import P.M19806
import P.M63188

noncomputable section

open Metric Set Filter Topology Module

namespace w439130.w772194.v795747

variable {N n : ℕ}

private def w970206 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    v506607 R →ₗ[ℂ] v506607 P where
  toFun := v279246 σ y
  map_add' c d := by
    funext l
    simp [v279246, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext l
    simp [v279246, Finset.mul_sum, mul_assoc]

private lemma w345534 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N) (c : v506607 R) :
    w970206 σ y c = v279246 σ y c := rfl

private def w173459 (C : Cone N n) (y : v506607 N) : Submodule ℂ (v506607 N) where
  carrier := {V | C.v864413 y V}
  add_mem' {V W} hV hW j := by
    have h1 : w466165 (C.eqn j) y ⬝ᵥ V = 0 := hV j
    have h2 : w466165 (C.eqn j) y ⬝ᵥ W = 0 := hW j
    show w466165 (C.eqn j) y ⬝ᵥ (V + W) = 0
    rw [dotProduct_add, h1, h2, add_zero]
  zero_mem' j := dotProduct_zero _
  smul_mem' a V hV j := by
    have h1 : w466165 (C.eqn j) y ⬝ᵥ V = 0 := hV j
    show w466165 (C.eqn j) y ⬝ᵥ (a • V) = 0
    rw [dotProduct_smul, h1, smul_zero]

private lemma w928520 {V W₁ W₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] (f : V →ₗ[ℂ] W₁) (g : V →ₗ[ℂ] W₂)
    (h : LinearMap.ker f ≤ LinearMap.ker g) {ι : Type} [Fintype ι] (d : ι → V)
    (hg : LinearIndependent ℂ fun i => g (d i)) : LinearIndependent ℂ fun i => f (d i) := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro w hw
  refine hg w ?_
  have h1 : f (∑ i, w i • d i) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hw
  have h2 := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr h1))
  rw [map_sum] at h2
  simp_rw [map_smul] at h2
  exact h2

namespace Pair
variable (C : Pair N n)

private lemma w608988 {y : v506607 N} (hy : y ∈ C.w715738) :
    LinearMap.ker (w970206 C.value y) ≤ LinearMap.ker (w970206 C.field y) := by
  intro c hc
  rw [LinearMap.mem_ker, w345534] at hc ⊢
  exact (C.fibre y hy).2.2.1 c hc

private lemma w402858 {y : v506607 N} (hy : y ∈ C.w715738) :
    finrank ℂ (LinearMap.range (w970206 C.value y)) = n + 1 := by
  have h : w970206 C.value y =
      Fintype.linearCombination ℂ (Matrix.of fun i a => MvPolynomial.eval y (C.value i a)).row := by
    refine LinearMap.ext fun c => funext fun l => ?_
    rw [Fintype.linearCombination_apply, w345534, Finset.sum_apply]
    simp [v279246, Matrix.row]
  rw [h, Fintype.range_linearCombination, ← Matrix.rank_eq_finrank_span_row]
  exact (C.fibre y hy).2.1

private lemma w802263 {y : v506607 N} (hy : y ∈ C.w715738) :
    LinearMap.range (w970206 C.field y) ≤ w173459 C.toCone y := by
  rintro V ⟨c, rfl⟩
  exact (C.fibre y hy).1 c

private lemma w329820 (hC : w889430) {y : v506607 N} (hy : y ∈ C.w715738) :
    finrank ℂ (w173459 C.toCone y) = n + 1 := by
  obtain ⟨-, ⟨V, hV⟩, w477261, -⟩ := ((hC N n C.toCone).2.2 y hy)
  have h : w173459 C.toCone y = Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → v506607 N)) :=
    le_antisymm (fun W hW => w477261 _ hV W hW)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hV.2.1 a))
  rw [h, finrank_span_eq_card hV.2.2, Fintype.card_fin]

private lemma w567291 {y : v506607 N} (hy : y ∈ C.v668078) :
    LinearMap.range (w970206 C.field y) = w173459 C.toCone y := by
  refine le_antisymm (C.w802263 hy.1) fun V hV => ?_
  obtain ⟨c, hc⟩ := (C.fibre y hy.1).2.2.2.2.mpr hy.2 V hV
  exact ⟨c, hc⟩

private lemma w707791 {y : v506607 N} (hy : y ∈ C.w715738)
    (h : w173459 C.toCone y ≤ LinearMap.range (w970206 C.field y)) : y ∈ C.v668078 := by
  refine ⟨hy, (C.fibre y hy).2.2.2.2.mp fun V hV => ?_⟩
  obtain ⟨c, hc⟩ := h hV
  exact ⟨c, hc⟩

private lemma w865375 (hC : w889430) {y : v506607 N} (hy : y ∈ C.v668078) :
    LinearMap.ker (w970206 C.field y) ≤ LinearMap.ker (w970206 C.value y) := by
  have hf := LinearMap.finrank_range_add_finrank_ker (w970206 C.field y)
  have w573381 := LinearMap.finrank_range_add_finrank_ker (w970206 C.value y)
  rw [C.w567291 hy, C.w329820 hC hy.1] at hf
  rw [C.w402858 hy.1] at w573381
  exact (Submodule.eq_of_le_of_finrank_eq (C.w608988 hy.1) (by omega)).symm.le

private lemma w695985 {y : v506607 N} (hy : y ∈ C.w715738) : ∃ d : v506607 C.R,
    v279246 C.field y d = y ∧ v279246 C.value y d = fun a => MvPolynomial.eval y (C.euler a) :=
  (C.fibre y hy).2.2.2.1

private lemma v258802 {y : v506607 N} {d : v506607 C.R}
    (hd : v279246 C.value y d = fun a => MvPolynomial.eval y (C.euler a)) (c : Fin n → v506607 C.R) :
    C.v157218 y c = fun a => v279246 C.value y ((Fin.cons d c : Fin (n + 1) → v506607 C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [Pair.v157218, hd]

private lemma w740955 {y : v506607 N} {d : v506607 C.R} (hd : v279246 C.field y d = y)
    (c : Fin n → v506607 C.R) : (Fin.cons y fun j => v279246 C.field y (c j) : Fin (n + 1) → v506607 N) =
      fun a => v279246 C.field y ((Fin.cons d c : Fin (n + 1) → v506607 C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [hd]

private lemma w079623 {y : v506607 N} (hy : y ∈ C.w715738) {m : ℕ} (d d' : Fin m → v506607 C.R)
    (M : Matrix (Fin m) (Fin m) ℂ) (h : ∀ a, v279246 C.value y (d a) = ∑ b, M a b • v279246 C.value y (d' b)) (a : Fin m) :
    v279246 C.field y (d a) = ∑ b, M a b • v279246 C.field y (d' b) := by
  have h1 : w970206 C.value y (d a - ∑ b, M a b • d' b) = 0 := by
    rw [map_sub, map_sum]
    simp_rw [map_smul, w345534]
    rw [h a, sub_self]
  have h2 := LinearMap.mem_ker.mp (C.w608988 hy (LinearMap.mem_ker.mpr h1))
  rw [map_sub, map_sum] at h2
  simp_rw [map_smul, w345534] at h2
  exact sub_eq_zero.mp h2

private lemma w139321 {y : v506607 N} {c : Fin n → v506607 C.R} (hc : C.v359387 y c) :
    Submodule.span ℂ (Set.range (C.v157218 y c)) = LinearMap.range (w970206 C.value y) := by
  obtain ⟨d, -, hd⟩ := C.w695985 hc.1
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => ?_)) ?_
  · rw [C.v258802 hd]
    exact ⟨_, rfl⟩
  · rw [finrank_span_eq_card hc.2, Fintype.card_fin, C.w402858 hc.1]

private lemma v110123 {y : v506607 N} (hy : y ∈ C.w715738) : ∃ c, C.v359387 y c := by
  obtain ⟨d₀, hf, w573381⟩ := C.w695985 hy
  have he : v279246 C.value y d₀ ≠ 0 := by
    intro h0
    have hk : d₀ ∈ LinearMap.ker (w970206 C.value y) := h0
    have := C.w608988 hy hk
    rw [LinearMap.mem_ker, w345534, hf] at this
    exact hy.1 this
  have key : ∀ m ≤ n, ∃ c : Fin m → v506607 C.R,
      LinearIndependent ℂ fun a => v279246 C.value y ((Fin.cons d₀ c : Fin (m + 1) → v506607 C.R) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.mpr ?_
      have h0 : ∀ i : Fin (0 + 1), (Fin.cons d₀ Fin.elim0 : Fin (0 + 1) → v506607 C.R) i = d₀ := fun i => by
        rw [Subsingleton.elim i 0, Fin.cons_zero]
      rw [h0]
      exact he
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      set W := LinearMap.range (w970206 C.value y)
      let v : Fin (m + 1) → W := fun a => ⟨v279246 C.value y ((Fin.cons d₀ c : Fin (m + 1) → v506607 C.R) a),
        LinearMap.mem_range_self (w970206 C.value y) _⟩
      have hv' : LinearIndependent ℂ v := LinearIndependent.of_comp W.subtype hc
      have hlt : m + 1 < finrank ℂ W := by rw [C.w402858 hy]; omega
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv' hlt
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp x.2
      refine ⟨Fin.snoc c d, ?_⟩
      have w428092 := hx.map' W.subtype (Submodule.ker_subtype W)
      convert w428092 using 1
      funext a
      rw [Fin.cons_snoc_eq_snoc_cons]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [Fin.snoc_last, ← hd, w345534]
      · simp [Fin.snoc_castSucc, v]
  obtain ⟨c, hc⟩ := key n le_rfl
  exact ⟨c, hy, by rw [C.v258802 w573381 c]; exact hc⟩

private lemma w030700 {y : v506607 N} {c : Fin n → v506607 C.R} (hc : C.v359387 y c) (b : v506607 C.R) :
    ∃ (a₀ : ℂ) (a : Fin n → ℂ), v279246 C.value y b = a₀ • C.v157218 y c 0 + ∑ j, a j • v279246 C.value y (c j) ∧
      v279246 C.field y b = a₀ • y + ∑ j, a j • v279246 C.field y (c j) := by
  obtain ⟨d₀, hf, w573381⟩ := C.w695985 hc.1
  have hb : v279246 C.value y b ∈ Submodule.span ℂ (Set.range (C.v157218 y c)) := by
    rw [C.w139321 hc]
    exact LinearMap.mem_range_self (w970206 C.value y) b
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hb
  have w107972 : ∀ a : Fin (n + 1), v279246 C.value y ((fun _ => b) a) =
      ∑ b', (Matrix.of fun (_ : Fin (n + 1)) b' => l b') a b' •
        v279246 C.value y ((Fin.cons d₀ c : Fin (n + 1) → v506607 C.R) b') := by
    intro a
    simp only [Matrix.of_apply]
    rw [← hl, C.v258802 w573381 c]
  have w291879 := C.w079623 hc.1 (fun _ => b) (Fin.cons d₀ c) _ w107972 0
  refine ⟨l 0, fun j => l j.succ, ?_, ?_⟩
  · rw [← hl, Fin.sum_univ_succ]
    simp [Pair.v157218]
  · rw [w291879, Fin.sum_univ_succ]
    simp [hf]

private lemma w887161 (hC : w889430) {y : v506607 N} {c : Fin n → v506607 C.R} (hc : C.v359387 y c) :
    y ∈ C.v668078 ↔ C.w012146 y (Fin.cons y fun j => v279246 C.field y (c j)) := by
  obtain ⟨d₀, hf, w573381⟩ := C.w695985 hc.1
  rw [C.w740955 hf c]
  constructor
  · intro hi
    refine ⟨hc.1, fun a => C.w802263 hc.1 (LinearMap.mem_range_self _ _), ?_⟩
    have hli := hc.2
    rw [C.v258802 w573381 c] at hli
    exact w928520 (w970206 C.field y) (w970206 C.value y) (C.w865375 hC hi)
      (Fin.cons d₀ c) hli
  · intro hF
    apply C.w707791 hc.1
    have hle : Submodule.span ℂ (Set.range fun a => v279246 C.field y ((Fin.cons d₀ c : Fin (n + 1) → v506607 C.R) a))
        ≤ w173459 C.toCone y := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hF.2.1 a)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hF.2.2, Fintype.card_fin, C.w329820 hC hc.1])
    rw [← heq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => LinearMap.mem_range_self (w970206 C.field y) _)

private lemma w975485 (hC : w889430) {y : v506607 N} (hy : y ∈ C.v668078) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.v668078 := by
  have hs := ((hC N n C.toCone).2.2 y hy.1).1
  have hay : a • y ∈ C.w715738 := (hs a ha).1
  apply C.w707791 hay
  intro V hV
  have w463475 : C.v864413 y V := by
    have := ((hC N n C.toCone).2.2 (a • y) hay).1 a⁻¹ (inv_ne_zero ha)
    have h2 := this.2 V hV
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
  have hmem : V ∈ LinearMap.range (w970206 C.field y) := by
    rw [C.w567291 hy]
    exact w463475
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hmem
  refine ⟨(a ^ C.e)⁻¹ • c, ?_⟩
  funext l
  have w462571 : a ^ C.e ≠ 0 := pow_ne_zero _ ha
  simp only [w345534, v279246, Pi.smul_apply, smul_eq_mul,
    w439130.w772194.w503190.v565175 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private lemma w135473 {k M : ℕ} : Continuous (v376252 : (Fin k → v506607 M) → ℝ) := by
  unfold v376252
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun B : Fin k → v506607 M => star (B a) ⬝ᵥ B b
  exact (continuous_apply a).star.dotProduct (continuous_apply b)

private lemma w086785 {M : ℕ} : Continuous (w142498 : v506607 M → ℝ) := by
  unfold w142498
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma w584023 {M : ℕ} {y : v506607 M} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold w142498
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma w541529 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (c : v506607 R) :
    Continuous fun y : v506607 N => v279246 σ y c := by
  unfold v279246
  exact continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval _)

private lemma w569921 (c : Fin n → v506607 C.R) : Continuous fun x => C.v157218 x c := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Pair.v157218, Fin.cons_zero]
    exact continuous_pi fun l => MvPolynomial.continuous_eval _
  · simp only [Pair.v157218, Fin.cons_succ]
    exact w541529 _ _

private lemma w144949 (c : Fin n → v506607 C.R) :
    Continuous fun x => (Fin.cons x fun j => v279246 C.field x (c j) : Fin (n + 1) → v506607 N) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact continuous_id'
  · simpa using w541529 C.field (c j)

private lemma w582460 (hG : w915377) (hC : w889430) {y : v506607 N} (hy : y ∈ C.v668078) :
    ∃ A, ∀ᶠ x in 𝓝[C.w715738] y, C.w538283 x A := by
  obtain ⟨c, hc⟩ := C.v110123 hy.1
  set F : v506607 N → Fin (n + 1) → v506607 N := fun x => Fin.cons x fun j => v279246 C.field x (c j)
  have hFc : Continuous F := C.w144949 c
  have hVc : Continuous fun x => C.v157218 x c := C.w569921 c
  have hq : Continuous fun x => w142498 x ^ ((n + 1) * C.k) * v376252 (F x) :=
    (w086785.pow _).mul (w135473.comp hFc)
  have w298432 : 0 < v376252 (F y) := ((hG N (n + 1)).1 (F y)).2.1.mpr ((C.w887161 hC hc).mp hy).2.2
  have w463475 : 0 < v376252 (C.v157218 y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  have hny : 0 < w142498 y := w584023 hy.1.1
  set g := v376252 (C.v157218 y c)
  set q := w142498 y ^ ((n + 1) * C.k) * v376252 (F y)
  have w480655 : 0 < q := mul_pos (pow_pos hny _) w298432
  refine ⟨Real.log (2 * (|g| + 1) / q), ?_⟩
  have w354342 : Real.exp (Real.log (2 * (|g| + 1) / q)) = 2 * (|g| + 1) / q := Real.exp_log (by positivity)
  have h1 : ∀ᶠ x in 𝓝 y, 0 < v376252 (C.v157218 x c) :=
    continuousAt_const.eventually_lt (w135473.comp hVc).continuousAt w463475
  have h2 : ∀ᶠ x in 𝓝 y, v376252 (C.v157218 x c) <
      Real.exp (Real.log (2 * (|g| + 1) / q)) * (w142498 x ^ ((n + 1) * C.k) * v376252 (F x)) := by
    refine (w135473.comp hVc).continuousAt.eventually_lt (continuousAt_const.mul hq.continuousAt) ?_
    show g < Real.exp (Real.log (2 * (|g| + 1) / q)) * q
    rw [w354342, div_mul_cancel₀ _ w480655.ne']
    linarith [le_abs_self g]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx h1x w951793
  intro b
  obtain ⟨d, w641150, w672845⟩ := C.w695985 hx
  have hbx : C.v359387 x c := ⟨hx, ((hG C.P (n + 1)).1 _).2.1.mp h1x⟩
  have hmem : ∀ a, C.v157218 x b a ∈ Submodule.span ℂ (Set.range (C.v157218 x c)) := by
    intro a
    rw [C.w139321 hbx, C.v258802 w672845 b]
    exact LinearMap.mem_range_self _ _
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem a)
  have w107972 : C.v157218 x b = fun a => ∑ e, M a e • C.v157218 x c e := funext fun a => (hM a).symm
  have w291879 : (Fin.cons x fun j => v279246 C.field x (b j) : Fin (n + 1) → v506607 N) =
      fun a => ∑ e, M a e • F x e := by
    have hF' : F x = fun a => v279246 C.field x ((Fin.cons d c : Fin (n + 1) → v506607 C.R) a) :=
      C.w740955 w641150 c
    rw [C.w740955 w641150 b, hF']
    funext a
    refine C.w079623 hx _ _ M (fun a' => ?_) a
    have h := hM a'
    rw [C.v258802 w672845 b, C.v258802 w672845 c] at h
    exact h.symm
  rw [w107972, w291879, ((hG C.P (n + 1)).1 _).2.2 M, ((hG N (n + 1)).1 _).2.2 M]
  calc ‖Matrix.det M‖ ^ 2 * v376252 (C.v157218 x c)
      ≤ ‖Matrix.det M‖ ^ 2 * (Real.exp (Real.log (2 * (|g| + 1) / q)) * (w142498 x ^ ((n + 1) * C.k) * v376252 (F x))) :=
        mul_le_mul_of_nonneg_left w951793.le (by positivity)
    _ = _ := by ring

private lemma w620861 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀) :
    AnalyticAt ℂ (fun t => (M t).det) t₀ := by
  simp only [Matrix.det_apply']
  exact Finset.univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ => hM _ _)

private lemma w435613 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀)
    (h₀ : (M t₀).det ≠ 0) (a b : Fin k) : AnalyticAt ℂ (fun t => (M t)⁻¹ a b) t₀ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((w620861 hM).inv h₀).mul (w620861 fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hM i j

private lemma w451388 (hC : w889430) (χ : v506607 n → v506607 N) (t₀ : v506607 n)
    (hχ : AnalyticAt ℂ χ t₀) (hy : χ t₀ ∈ C.v668078) (hF : ∀ᶠ t in 𝓝 t₀, C.w012146 (χ t) (w926074 χ t)) :
    ∃ c : v506607 n → Fin n → v506607 C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.v359387 (χ t) (c t) ∧ ∀ j, v279246 C.field (χ t) (c t j) = fderiv ℂ χ t (w984732 j) := by
  have hF₀ : C.w012146 (χ t₀) (w926074 χ t₀) := hF.self_of_nhds
  have w000881 : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (χ t) p) t₀ :=
    fun p => (w503190.w274650 p (χ t₀)).comp hχ
  have hcs : ∀ a, ∃ d : v506607 C.R, v279246 C.field (χ t₀) d = w926074 χ t₀ a := by
    intro a
    have hmem : w926074 χ t₀ a ∈ w173459 C.toCone (χ t₀) := hF₀.2.1 a
    rw [← C.w567291 hy] at hmem
    obtain ⟨d, hd⟩ := LinearMap.mem_range.1 hmem
    exact ⟨d, hd⟩
  choose cs hcs using hcs
  set B : v506607 n → Fin (n + 1) → v506607 N := fun t a => v279246 C.field (χ t) (cs a) with hB
  have hB₀ : B t₀ = w926074 χ t₀ := funext hcs
  obtain ⟨β, hβ⟩ := v385816.w486278 (B t₀) (hB₀ ▸ hF₀.2.2)
  set M : v506607 n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t => Matrix.of fun a b => B t a (β b) with hM
  have w515705 : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀ := by
    intro a b
    simp only [hM, hB, Matrix.of_apply, v279246]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (w000881 _)
  have w557112 : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := (w620861 w515705).continuousAt.eventually_ne hβ
  set w : Fin n → v506607 n → Fin (n + 1) → ℂ := fun j t b => fderiv ℂ χ t (w984732 j) (β b) with hw
  have hwa : ∀ j b, AnalyticAt ℂ (fun t => w j t b) t₀ := by
    intro j b
    have h1 : AnalyticAt ℂ (fun t => fderiv ℂ χ t (w984732 j)) t₀ :=
      ((ContinuousLinearMap.apply ℂ (v506607 N) (w984732 j)).analyticAt _).comp hχ.fderiv
    exact analyticAt_pi_iff.1 h1 (β b)
  set m : Fin n → v506607 n → Fin (n + 1) → ℂ := fun j t => Matrix.vecMul (w j t) (M t)⁻¹ with hm
  refine ⟨fun t j => ∑ a, m j t a • cs a, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun i => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Matrix.vecMul, dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun a _ => (Finset.univ.analyticAt_fun_sum fun b _ =>
      (hwa j b).mul (w435613 w515705 hβ b a)).mul analyticAt_const
  · filter_upwards [hF, w557112] with t w261015 hdt
    have w167635 : χ t ∈ C.w715738 := w261015.1
    have hli : LinearIndependent ℂ (B t) := v385816.w650131 (B t) β hdt
    have w477261 : Submodule.span ℂ (Set.range (B t)) = w173459 C.toCone (χ t) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact C.w802263 w167635 (LinearMap.mem_range_self _ _)
      · rw [finrank_span_eq_card hli, Fintype.card_fin, C.w329820 hC w167635]
    have w291879 : ∀ j, v279246 C.field (χ t) (∑ a, m j t a • cs a) = fderiv ℂ χ t (w984732 j) := by
      intro j
      have hmem : fderiv ℂ χ t (w984732 j) ∈ Submodule.span ℂ (Set.range (B t)) := by
        rw [w477261]
        have h1 := w261015.2.1 j.succ
        simp only [w926074, Fin.cons_succ] at h1
        exact h1
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
      have w998494 : Matrix.vecMul g (M t) = w j t := by
        funext b
        have h1 := congrFun hg (β b)
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, hM, hw] using h1
      have hgm : m j t = g := by
        simp only [hm]
        rw [← w998494, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdt), Matrix.vecMul_one]
      rw [← w345534, map_sum]
      simp only [map_smul, w345534]
      rw [hgm]
      exact hg
    refine ⟨⟨w167635, ?_⟩, w291879⟩
    obtain ⟨d, hd₁, hd₂⟩ := C.w695985 w167635
    rw [C.v258802 hd₂]
    have h2 := C.w740955 hd₁ (fun j => ∑ a, m j t a • cs a)
    have h3 : (Fin.cons (χ t) fun j => v279246 C.field (χ t) (∑ a, m j t a • cs a) : Fin (n + 1) → v506607 N) =
        w926074 χ t := by
      simp only [w291879]
      rfl
    rw [h3] at h2
    exact w928520 (w970206 C.value (χ t)) (w970206 C.field (χ t)) (C.w608988 w167635)
      (Fin.cons d (fun j => ∑ a, m j t a • cs a) : Fin (n + 1) → v506607 C.R) (h2 ▸ w261015.2.2)

end Pair

theorem w345481 : w359844 := by
  intro hG hC N n C y hy
  refine ⟨C.v110123 hy, fun c hc => ⟨C.w030700 hc, C.w887161 hC hc⟩,
    fun hi => ⟨fun a ha => C.w975485 hC hi ha, C.w582460 hG hC hi⟩, ?_⟩
  intro χ t₀ hχ h0 hi hF
  exact C.w451388 hC χ t₀ hχ (h0 ▸ hi) hF

end w439130.w772194.v795747
