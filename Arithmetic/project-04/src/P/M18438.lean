import P.M98322
import P.M76982
import P.M34299
import P.M25346

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

open w438592.w246810.w496654 w438592.w246810.w281657
  w438592.w246810.w939364 MvPolynomial

variable {N n R M : ℕ}

private def w717410 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : v506607 N) : v506607 M :=
  fun l => eval y (σ i l)

private def w078823 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin M)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin M)).symm m b)).det

private lemma w011575 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : v506607 N) : (fun m => eval y (w078823 σ μ m)) = w349835 (fun a => w717410 σ (μ a) y) := by
  funext m
  simp only [w078823, w349835, v015178, w717410]
  rw [RingHom.map_det]
  rfl

private lemma w949829 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => w349835 fun a => w717410 σ (μ a) y := by
  have : (fun y => w349835 fun a => w717410 σ (μ a) y) = fun y m => eval y (w078823 σ μ m) :=
    funext fun y => (w011575 σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma w904344 (hG : w915377) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {y : v506607 N} (hμ : LinearIndependent ℂ fun a => w717410 σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => w717410 σ (μ a) x :=
  ((w949829 σ μ).continuousAt.eventually_ne ((w220201 hG _).2 hμ)).mono
    fun _ hx => (w220201 hG _).1 hx

private lemma w310208 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ)
    (y : v506607 N) : eval (c • y) p = c ^ d * eval y p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hs]
  ring

private lemma w158703 {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ} {d : ℕ} (hσ : ∀ i l, (σ i l).IsHomogeneous d)
    (c : ℂ) (y : v506607 N) (i : Fin R) : w717410 σ i (c • y) = c ^ d • w717410 σ i y := by
  funext l
  simp [w717410, w310208 (hσ i l)]

private def w049127 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : v506607 N) : ℝ :=
  w189011 (w349835 fun a => w717410 σ (μ a) y) (v882934 (w078823 σ μ) y *ᵥ W)

private def w102408 (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) {S : ℕ}
    (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y : v506607 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (v882934 (w078823 ρ μ) y * w152693 (fun a => w717410 σ (ν a) y))ᴴ *
    w903633 (w349835 fun a => w717410 ρ (μ a) y) *
      (v882934 (w078823 ρ μ) y * w152693 (fun a => w717410 σ (ν a) y))

private lemma w780798 (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    {S : ℕ} (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y V : v506607 N) :
    star V ⬝ᵥ w102408 ρ μ σ ν y *ᵥ V = (w049127 ρ μ y (w152693 (fun a => w717410 σ (ν a) y) *ᵥ V) : ℂ) := by
  rw [w102408, w581469, w510392, w049127,
    ← mulVec_mulVec]

private lemma w304483 (y V : v506607 N) (a : ℂ) : w189011 y (a • V) = ‖a‖ ^ 2 * w189011 y V := by
  simp only [w189011, w142498, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma w201065 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : v506607 N) (a : ℂ) : w049127 σ μ y (a • W) = ‖a‖ ^ 2 * w049127 σ μ y W := by
  rw [w049127, mulVec_smul, w304483, w049127]

private lemma w892806 (hL : w566298) (hG : w915377) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {X : ℂ → v506607 N} {B : ℂ → Fin (n + 1) → v506607 M} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hli : LinearIndependent ℂ (B z))
    (hμ : LinearIndependent ℂ fun a => w717410 σ (μ a) (X z))
    (w477261 : ∀ᶠ t in 𝓝 z, ∀ a, w717410 σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t))) :
    w292380 (fun t => Real.log (v376252 (B t))) z 1 = w049127 σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => w717410 σ (μ a) (X t)) z :=
    w144652 (fun a l => σ (μ a) l) hX
  rw [w049222 hL hG hB hli, w467608 hG hB hB' hli hμ w477261]
  have : (fun t => w349835 fun a => w717410 σ (μ a) (X t)) = fun t m => eval (X t) (w078823 σ μ m) :=
    funext fun t => (w011575 σ μ (X t)).symm
  rw [this, (w035232 (w078823 σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma w189053 {C : Cone N n} {y V : v506607 N} (h : C.v864413 y V) (a : ℂ) :
    C.v864413 y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {ν : Fin (n + 1) → Fin R}

private lemma w349966
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => w717410 σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (i : Fin R) : C.v864413 y (w717410 σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma w440858 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => w717410 σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (hν : LinearIndependent ℂ fun a => w717410 σ (ν a) y) (W : v506607 N) :
    W ∈ Submodule.span ℂ (Set.range fun a => w717410 σ (ν a) y) ↔ C.v864413 y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => w349966 hs hy _, hν⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨ν a, rfl⟩

private lemma w735571 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => w717410 σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) : ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => w717410 σ (ν a) y := by
  obtain ⟨-, ⟨V, hV⟩, w853819, -⟩ := (hC N n C).2.2 y hy
  have w217862 : Submodule.span ℂ (Set.range fun i => w717410 σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → v506607 N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact w853819 _ hV _ (w349966 hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, w172302, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => w717410 σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [w172302, w217862, h2] at h1
    simpa using h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma w453083 {X : ℂ → v506607 N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (w557215 : ∀ᶠ t in 𝓝 z, X t ∈ C.w715738) : C.v864413 (X z) (deriv X z) := by
  intro j
  have h1 := w079593 (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := w557215.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma w973904 (hC : w889430) {y W : v506607 N} (hy : y ∈ C.w715738) (hW : C.v864413 y W) :
    ∃ X : ℂ → v506607 N, AnalyticAt ℂ X 0 ∧ X 0 = y ∧ deriv X 0 = W ∧ ∀ᶠ t in 𝓝 0, X t ∈ C.w715738 := by
  obtain ⟨-, ⟨V, hV⟩, w853819, w613870, -⟩ := (hC N n C).2.2 y hy
  obtain ⟨χ, w859501, w560890, w404210⟩ := w613870 V hV
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (w853819 _ hV W hW)
  set b : v506607 n := fun j => c j.succ
  have w549795 : χ 0 = y := by simpa [w926074] using congrFun w560890 0
  have hb : b = ∑ j, b j • w984732 j := by
    ext i
    simp [w984732, Pi.single_apply]
  have w197245 : fderiv ℂ χ 0 b = ∑ j, c j.succ • V j := by
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simpa [w926074] using congrFun w560890 j.succ
  have h1 : HasDerivAt (fun t : ℂ => 1 + t * c 0) (c 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (c 0)).const_add 1
  have h2 : HasDerivAt (fun t : ℂ => t • b) ((1 : ℂ) • b) 0 := (hasDerivAt_id (0 : ℂ)).smul_const b
  have h3 : HasDerivAt (fun t : ℂ => χ (t • b)) (fderiv ℂ χ 0 ((1 : ℂ) • b)) 0 :=
    w859501.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℂ => t • b := by fun_prop
    simpa using hcont.tendsto 0
  have w713276 : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c 0 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine ⟨fun t => (1 + t * c 0) • χ (t • b), ?_, by simp [w549795], ?_, ?_⟩
  · exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).smul
      (w859501.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))
  · have h4 : HasDerivAt (fun t : ℂ => (1 + t * c 0) • χ (t • b)) _ 0 := h1.smul h3
    rw [h4.deriv, ← hc, Fin.sum_univ_succ]
    simp [w549795, w197245, b, add_comm]
  · filter_upwards [ht.eventually w404210, w713276] with t h1 h2
    exact (((hC N n C).2.2 _ h1.1).1 _ h2).1

private lemma w109352 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => w717410 σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (hν : LinearIndependent ℂ fun a => w717410 σ (ν a) y) (V : v506607 N) :
    C.v864413 y (w152693 (fun a => w717410 σ (ν a) y) *ᵥ V) :=
  (w440858 hC hs hy hν _).1 (w517573 _ V)

private lemma w230770 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => w717410 σ i y))
    {y W : v506607 N} (hy : y ∈ C.w715738) (hν : LinearIndependent ℂ fun a => w717410 σ (ν a) y) (hW : C.v864413 y W) :
    w152693 (fun a => w717410 σ (ν a) y) *ᵥ W = W :=
  w019005 hν ((w440858 hC hs hy hν W).2 hW)

private lemma w192616 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => w717410 σ i y))
    {ν' : Fin (n + 1) → Fin R} {y y' : v506607 N} (hy : y ∈ C.w715738) (hy' : y' ∈ C.w715738)
    (hν : LinearIndependent ℂ fun a => w717410 σ (ν a) y) (hν' : LinearIndependent ℂ fun a => w717410 σ (ν' a) y')
    (h : ∀ W, C.v864413 y W ↔ C.v864413 y' W) :
    w152693 (fun a => w717410 σ (ν a) y) = w152693 (fun a => w717410 σ (ν' a) y') :=
  w898089 hν hν' (Submodule.ext fun W => by rw [w440858 hC hs hy hν, w440858 hC hs hy' hν', h])

end Cone

section Pair

variable {C : Pair N n}

private lemma w323579 {y : v506607 N} (hy : y ∈ C.w715738) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => w717410 C.value i y)) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma w576562 {y : v506607 N} (hy : y ∈ C.w715738) :
    ∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => w717410 C.value (μ a) y := by
  obtain ⟨κ, a, ha, w172302, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => w717410 C.value i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    rw [w172302, w323579 hy] at h1
    exact h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma w121541 {y : v506607 N} {μ : Fin (n + 1) → Fin C.R} (hy : y ∈ C.w715738)
    (hμ : LinearIndependent ℂ fun a => w717410 C.value (μ a) y) (i : Fin C.R) :
    w717410 C.value i y ∈ Submodule.span ℂ (Set.range fun a => w717410 C.value (μ a) y) := by
  have hle : Submodule.span ℂ (Set.range fun a => w717410 C.value (μ a) y) ≤
      Submodule.span ℂ (Set.range fun i => w717410 C.value i y) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨μ a, rfl⟩)
  rw [Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hμ, w323579 hy, Fintype.card_fin])]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma w918461 (hP : w245994) {y : v506607 N} {c : Fin n → v506607 C.R}
    (hc : C.v359387 y c) (i : Fin C.R) : w717410 C.value i y ∈ Submodule.span ℂ (Set.range (C.v157218 y c)) := by
  obtain ⟨a₀, a, h, -⟩ := ((hP N n C y hc.1).2.1 c hc).1 (Pi.single i 1)
  have w908846 : v279246 C.value y (Pi.single i 1) = w717410 C.value i y := by
    funext l
    simp [v279246, w717410, Pi.single_apply]
  rw [← w908846, h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
  simp [Pair.v157218]

private lemma w175947 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → v506607 N} {z : ℂ}
    (hX : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun t => eval (X t) p) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hX.eventually_analyticAt] with s hs
  exact (w079593 p hs.differentiableAt.hasDerivAt).differentiableAt

private lemma w404297 {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.v157218 (X t) (c t)) z := by
  rw [analyticAt_pi_iff]
  intro a
  rw [analyticAt_pi_iff]
  intro l
  cases a using Fin.cases with
  | zero => simpa [Pair.v157218] using w175947 (C.euler l) hX
  | succ j =>
    simp only [Pair.v157218, Fin.cons_succ, v279246]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (w175947 _ hX)

private lemma w360534 (hL : w566298) (hG : w915377) (hC : w889430) {μ μ' : Fin (n + 1) → Fin C.R}
    {y W : v506607 N} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => w717410 C.value (μ a) y)
    (hμ' : LinearIndependent ℂ fun a => w717410 C.value (μ' a) y) (hW : C.v864413 y W) :
    w049127 C.value μ y W = w049127 C.value μ' y W := by
  obtain ⟨X, hX, w966046, w660390, w982313⟩ := w973904 hC hy hW
  subst w966046 w660390
  have hB : AnalyticAt ℂ (fun t a => w717410 C.value (μ a) (X t)) 0 :=
    w144652 (fun a l => C.value (μ a) l) hX
  have w000881 : ∀ᶠ t in 𝓝 0, X t ∈ C.w715738 ∧ LinearIndependent ℂ fun a => w717410 C.value (μ a) (X t) :=
    w982313.and (hX.continuousAt.tendsto.eventually (w904344 hG hμ))
  rw [← w892806 hL hG hX hB hμ hμ (w000881.mono fun t ht a => w121541 ht.1 ht.2 _),
    ← w892806 hL hG hX hB hμ hμ' (w000881.mono fun t ht a => w121541 ht.1 ht.2 _)]

private lemma w742360 (hL : w566298) (hG : w915377) (hC : w889430) {μ ν : Fin (n + 1) → Fin C.R}
    {y W : v506607 N} {c : ℂ} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => w717410 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => w717410 C.value (ν a) (c • y)) (hW : C.v864413 y W) :
    w049127 C.value μ y W = w049127 C.value ν (c • y) (c • W) := by
  obtain ⟨X, hX, w966046, w660390, w982313⟩ := w973904 hC hy hW
  subst w966046 w660390
  have hB : AnalyticAt ℂ (fun t a => w717410 C.value (μ a) (X t)) 0 :=
    w144652 (fun a l => C.value (μ a) l) hX
  have w000881 : ∀ᶠ t in 𝓝 0, X t ∈ C.w715738 ∧ LinearIndependent ℂ fun a => w717410 C.value (μ a) (X t) :=
    w982313.and (hX.continuousAt.tendsto.eventually (w904344 hG hμ))
  have e1 := w892806 hL hG hX hB hμ hμ (w000881.mono fun t ht a => w121541 ht.1 ht.2 _)
  have e2 := w892806 (X := fun t => c • X t) (μ := ν) hL hG (hX.const_smul (c := c)) hB hμ hν
    (w000881.mono fun t ht a => by
      rw [w158703 C.degrees.2.1]
      exact Submodule.smul_mem _ _ (w121541 ht.1 ht.2 _))
  rw [← deriv_const_smul c hX.differentiableAt]
  exact e1.symm.trans e2

private lemma w743920 (hL : w566298) (hG : w915377) {μ : Fin (n + 1) → Fin C.R} {y : v506607 N}
    (hμ : LinearIndependent ℂ fun a => w717410 C.value (μ a) y) : w049127 C.value μ y y = 0 := by
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have hX : AnalyticAt ℂ (fun t : ℂ => (1 + t) • y) 0 := (analyticAt_const.add analyticAt_id).smul analyticAt_const
  have hB : AnalyticAt ℂ (fun (_ : ℂ) a => w717410 C.value (μ a) y) 0 := analyticAt_const
  have hμ0 : LinearIndependent ℂ fun a => w717410 C.value (μ a) ((1 + (0 : ℂ)) • y) := by
    rw [add_zero, one_smul]
    exact hμ
  have w477261 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, w717410 C.value (μ a) ((1 + t) • y) ∈
      Submodule.span ℂ (Set.range fun a => w717410 C.value (μ a) y) := Eventually.of_forall fun t a => by
    rw [w158703 C.degrees.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have e := w892806 hL hG hX hB hμ hμ0 w477261
  rw [hd.deriv] at e
  simpa [w292380] using e.symm

end Pair

open Classical in
private def w290733 (C : Pair N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.w715738 ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => w717410 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => w717410 σ (ν a) y then
    w102408 C.value h.2.1.choose σ h.2.2.choose y else 0

private lemma w977438 {C : Pair N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin C.R}
    {ν : Fin (n + 1) → Fin R} (hL : w566298) (hG : w915377) (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => w717410 σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => w717410 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => w717410 σ (ν a) y) : w290733 C σ y = w102408 C.value μ σ ν y := by
  have h : y ∈ C.w715738 ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => w717410 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => w717410 σ (ν a) y := ⟨hy, ⟨μ, hμ⟩, ν, hν⟩
  rw [w290733, dite_eq_left h]
  apply w193874
  intro V
  rw [w780798, w780798,
    w192616 hC hs hy hy h.2.2.choose_spec hν fun _ => Iff.rfl,
    w360534 hL hG hC hy h.2.1.choose_spec hμ (w109352 hC hs hy hν V)]

theorem w369762 : w246810 := by
  intro hL hG hC hP N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C.toCone
  have w392376 : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨w290733 C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := w576562 hy₀
    obtain ⟨ν, hν⟩ := w735571 hC hs hy₀
    have heq : w290733 C σ =ᶠ[𝓝[C.w715738] y₀] w102408 C.value μ σ ν := by
      filter_upwards [self_mem_nhdsWithin, (w904344 hG hμ).filter_mono nhdsWithin_le_nhds,
        (w904344 hG hν).filter_mono nhdsWithin_le_nhds] with y hy h1 h2
      exact w977438 hL hG hC hs hy h1 h2
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (w977438 hL hG hC hs hy₀ hμ hν)
    have hF : Continuous fun y => fun a => w717410 σ (ν a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := w242621 hF.continuousAt hν
    have w513829 := (w364937 (w078823 C.value μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => w903633 (w349835 fun a => w717410 C.value (μ a) y)) y₀ :=
      (w447891 ((w220201 hG _).2 hμ)).comp
        (f := fun y => w349835 fun a => w717410 C.value (μ a) y) (w949829 C.value μ).continuousAt
    unfold w102408
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := w576562 hy
    obtain ⟨ν, hν⟩ := w735571 hC hs hy
    have hK := w977438 hL hG hC hs hy hμ hν
    have w426379 : (w102408 C.value μ σ ν y).PosSemidef :=
      (w515565 hG ((w220201 hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨w903114, ⟨V, hV⟩, -⟩ := (hC N n C.toCone).2.2 y hy
    refine ⟨by rw [hK]; exact w426379, ?_, fun c hc => ?_⟩
    · have hyT : C.v864413 y y := by simpa using hV.2.1 0
      rw [hK, w392376, ← w426379.dotProduct_mulVec_zero_iff, w780798,
        w230770 hC hs hy              hν hyT]
      simpa using w743920 hL hG hμ
    · obtain ⟨w924030, htan⟩ := w903114 c hc
      obtain ⟨μ', hμ'⟩ := w576562 w924030
      obtain ⟨ν', hν'⟩ := w735571 hC hs w924030
      have hiff : ∀ W, C.v864413 (c • y) W ↔ C.v864413 y W := by
        intro W
        refine ⟨fun h => ?_, htan W⟩
        have h' := (((hC N n C.toCone).2.2 _ w924030).1 c⁻¹ (inv_ne_zero hc)).2 W h
        simpa [smul_smul, inv_mul_cancel₀ hc] using h'
      rw [hK, w977438 hL hG hC hs w924030 hμ' hν']
      have hm : w102408 C.value μ σ ν y = (‖c‖ ^ 2 : ℝ) • w102408 C.value μ' σ ν' (c • y) := by
        apply w193874
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, w780798, w780798,
          w192616 hC hs w924030 hy hν' hν hiff]
        have hT := w109352 hC hs hy hν W
        have key := w742360 hL hG hC hy hμ hμ' (w189053 hT c⁻¹)
        rw [smul_inv_smul₀ hc, w201065] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X c z hX hc hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := w576562 hy
    obtain ⟨ν, hν⟩ := w735571 hC hs hy
    rw [w098123, w977438 hL hG hC hs hy hμ hν, w392376, w780798, Complex.ofReal_re,
      w230770 hC hs hy hν (w453083 hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact w892806 hL hG hX (w404297 hX hc) hF.self_of_nhds.2 hμ
      (hF.mono fun t ht _ => w918461 hP ht _)

end w439130.w772194.v795747
