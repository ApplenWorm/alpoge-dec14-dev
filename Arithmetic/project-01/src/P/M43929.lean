import P.M61363
import P.M76982
import P.M34299
import P.M25346

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w439130.w772194

open w438592.w246810.w496654 w438592.w246810.w281657
  w438592.w246810.w939364 MvPolynomial

variable {N n R : ℕ}

private def field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : v506607 N) : v506607 N :=
  fun l => eval y (σ i l)

private def w078823 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin N)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin N)).symm m b)).det

private lemma w011575 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : v506607 N) : (fun m => eval y (w078823 σ μ m)) = w349835 (fun a => field σ (μ a) y) := by
  funext m
  simp only [w078823, w349835, v015178, field]
  rw [RingHom.map_det]
  rfl

private def w049127 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : v506607 N) : ℝ :=
  w189011 (w349835 fun a => field σ (μ a) y) (v882934 (w078823 σ μ) y *ᵥ W)

private def w102408 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y : v506607 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (v882934 (w078823 σ μ) y * w152693 (fun a => field σ (μ a) y))ᴴ *
    w903633 (w349835 fun a => field σ (μ a) y) *
      (v882934 (w078823 σ μ) y * w152693 (fun a => field σ (μ a) y))

private lemma w780798 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y V : v506607 N) : star V ⬝ᵥ w102408 σ μ y *ᵥ V =
      (w049127 σ μ y (w152693 (fun a => field σ (μ a) y) *ᵥ V) : ℂ) := by
  rw [w102408, w581469, w510392, w049127,
    ← mulVec_mulVec]

private lemma w304483 (y V : v506607 N) (a : ℂ) : w189011 y (a • V) = ‖a‖ ^ 2 * w189011 y V := by
  simp only [w189011, w142498, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma w201065 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : v506607 N) (a : ℂ) : w049127 σ μ y (a • W) = ‖a‖ ^ 2 * w049127 σ μ y W := by
  rw [w049127, mulVec_smul, w304483, w049127]

private lemma w189053 {C : Cone N n} {y V : v506607 N} (h : C.v864413 y V) (a : ℂ) :
    C.v864413 y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ ν : Fin (n + 1) → Fin R}

private lemma w843258 (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (i : Fin R) : C.v864413 y (field σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma w440858 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (W : v506607 N) :
    W ∈ Submodule.span ℂ (Set.range fun a => field σ (μ a) y) ↔ C.v864413 y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => w843258 hs hy _, hμ⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨μ a, rfl⟩

private lemma w007582 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) : ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := by
  obtain ⟨-, ⟨V, hV⟩, w853819, -⟩ := (hC N n C).2.2 y hy
  have w217862 : Submodule.span ℂ (Set.range fun i => field σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → v506607 N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact w853819 _ hV _ (w843258 hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, w172302, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => field σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [w172302, w217862, h2] at h1
    simpa using h1.symm
  refine ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  exact hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective

private lemma w219491 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => w349835 fun a => field σ (μ a) y := by
  have : (fun y => w349835 fun a => field σ (μ a) y) = fun y m => eval y (w078823 σ μ m) :=
    funext fun y => (w011575 σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma w306931 (hG : w915377) {y : v506607 N} (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => field σ (μ a) x :=
  ((w219491 σ μ).continuousAt.eventually_ne ((w220201 hG _).2 hμ)).mono
    fun _ hx => (w220201 hG _).1 hx

private lemma w453083 {X : ℂ → v506607 N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (w557215 : ∀ᶠ t in 𝓝 z, X t ∈ C.w715738) : C.v864413 (X z) (deriv X z) := by
  intro j
  have h1 := w079593 (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := w557215.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma w230520 (hG : w915377)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → v506607 N} {z : ℂ} (hX : ContinuousAt X z) (w557215 : ∀ᶠ t in 𝓝 z, X t ∈ C.w715738)
    (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    ∀ᶠ t in 𝓝 z, C.w012146 (X t) (fun a => field σ (μ a) (X t)) := by
  filter_upwards [w557215, hX.tendsto.eventually (w306931 hG hμ)] with t ht w573381
  exact ⟨ht, fun a => w843258 hs ht _, w573381⟩

private lemma w892806 (hL : w566298) (hG : w915377) (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → v506607 N} {B : ℂ → Fin (n + 1) → v506607 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z)
    (hF : ∀ᶠ t in 𝓝 z, C.w012146 (X t) (B t)) (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    w292380 (fun t => Real.log (v376252 (B t))) z 1 = w049127 σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => field σ (μ a) (X t)) z :=
    w144652 (fun a l => σ (μ a) l) hX
  have w477261 : ∀ᶠ t in 𝓝 z, ∀ a, field σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t)) :=
    hF.mono fun t ht a => ((hC N n C).2.2 (X t) ht.1).2.2.1 (B t) ht _ (w843258 hs ht.1 _)
  rw [w049222 hL hG hB hF.self_of_nhds.2.2,
    w467608 hG hB hB' hF.self_of_nhds.2.2 hμ w477261]
  have : (fun t => w349835 fun a => field σ (μ a) (X t)) = fun t m => eval (X t) (w078823 σ μ m) :=
    funext fun t => (w011575 σ μ (X t)).symm
  rw [this, (w035232 (w078823 σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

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

private lemma w360534 (hL : w566298) (hG : w915377) (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : v506607 N} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y) (hW : C.v864413 y W) :
    w049127 σ μ y W = w049127 σ ν y W := by
  obtain ⟨X, hX, w966046, w660390, w982313⟩ := w973904 hC hy hW
  subst w966046 w660390
  have hF := w230520 hG hs hX.continuousAt w982313 hμ
  rw [← w892806 hL hG hC hs hX (w144652 (fun a l => σ (μ a) l) hX) hF hμ,
    ← w892806 hL hG hC hs hX (w144652 (fun a l => σ (μ a) l) hX) hF hν]

private lemma w742360 (hL : w566298) (hG : w915377) (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : v506607 N} {c : ℂ} (hc : c ≠ 0) (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) (c • y)) (hW : C.v864413 y W) :
    w049127 σ μ y W = w049127 σ ν (c • y) (c • W) := by
  obtain ⟨X, hX, w966046, w660390, w982313⟩ := w973904 hC hy hW
  subst w966046 w660390
  have hF := w230520 hG hs hX.continuousAt w982313 hμ
  have hB := w144652 (fun a l => σ (μ a) l) hX
  have hF' : ∀ᶠ t in 𝓝 0, C.w012146 (c • X t) (fun a => field σ (μ a) (X t)) := by
    filter_upwards [hF] with t ht
    have h := ((hC N n C).2.2 (X t) ht.1).1 c hc
    exact ⟨h.1, fun a => h.2 _ (ht.2.1 a), ht.2.2⟩
  have w562137 : AnalyticAt ℂ (fun t => c • X t) 0 := hX.const_smul (c := c)
  have e := w892806 (X := fun t => c • X t) (B := fun t a => field σ (μ a) (X t)) (μ := ν) hL hG hC hs
    w562137 hB hF' hν
  rw [← deriv_const_smul c hX.differentiableAt]
  exact (w892806 (B := fun t a => field σ (μ a) (X t)) hL hG hC hs hX hB hF hμ).symm.trans e

private lemma w743920 (hL : w566298) (hG : w915377) (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    w049127 σ μ y y = 0 := by
  have w713276 : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have hF : ∀ᶠ t in 𝓝 (0 : ℂ), C.w012146 ((1 + t) • y) (fun a => field σ (μ a) y) := by
    filter_upwards [w713276] with t ht
    have h := ((hC N n C).2.2 y hy).1 _ ht
    exact ⟨h.1, fun a => h.2 _ (w843258 hs hy _), hμ⟩
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have e := w892806 hL hG hC hs (X := fun t : ℂ => (1 + t) • y) (by fun_prop) analyticAt_const hF
    (by simpa using hμ)
  rw [hd.deriv] at e
  simpa [w292380] using e.symm

private lemma w109352 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (V : v506607 N) :
    C.v864413 y (w152693 (fun a => field σ (μ a) y) *ᵥ V) :=
  (w440858 hC hs hy hμ _).1 (w517573 _ V)

private lemma w230770 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : v506607 N} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (hW : C.v864413 y W) :
    w152693 (fun a => field σ (μ a) y) *ᵥ W = W :=
  w019005 hμ ((w440858 hC hs hy hμ W).2 hW)

private lemma w865200 (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y y' : v506607 N} (hy : y ∈ C.w715738) (hy' : y' ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y') (h : ∀ W, C.v864413 y W ↔ C.v864413 y' W) :
    w152693 (fun a => field σ (μ a) y) = w152693 (fun a => field σ (ν a) y') :=
  w898089 hμ hν (Submodule.ext fun W => by rw [w440858 hC hs hy hμ, w440858 hC hs hy' hν, h])

end Cone

open Classical in
private def w290733 (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.w715738 ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y then
    w102408 σ h.2.choose y else 0

private lemma w977438 {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin R}
    (hL : w566298) (hG : w915377) (hC : w889430)
    (hs : ∀ y ∈ C.w715738, ∀ V, C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : v506607 N} (hy : y ∈ C.w715738) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    w290733 C σ y = w102408 σ μ y := by
  have h : y ∈ C.w715738 ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := ⟨hy, μ, hμ⟩
  unfold w290733
  split_ifs
  have hν := h.2.choose_spec
  apply w193874
  intro V
  rw [w780798, w780798, w865200 hC hs hy hy hν hμ fun _ => Iff.rfl,
    w360534 hL hG hC hs hy hν hμ (w109352 hC hs hy hμ V)]

theorem w369762 : w246810 := by
  intro hL hG hC N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C
  have w392376 : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨w290733 C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := w007582 hC hs hy₀
    have heq : w290733 C σ =ᶠ[𝓝[C.w715738] y₀] w102408 σ μ := by
      filter_upwards [self_mem_nhdsWithin, (w306931 hG hμ).filter_mono nhdsWithin_le_nhds] with y hy w573381
      exact w977438 hL hG hC hs hy w573381
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (w977438 hL hG hC hs hy₀ hμ)
    have hF : Continuous fun y => fun a => field σ (μ a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := w242621 hF.continuousAt hμ
    have w513829 := (w364937 (w078823 σ μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => w903633 (w349835 fun a => field σ (μ a) y)) y₀ :=
      (w447891 ((w220201 hG _).2 hμ)).comp
        (f := fun y => w349835 fun a => field σ (μ a) y) (w219491 σ μ).continuousAt
    unfold w102408
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := w007582 hC hs hy
    have hK := w977438 hL hG hC hs hy hμ
    have w426379 : (w102408 σ μ y).PosSemidef :=
      (w515565 hG ((w220201 hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨w903114, ⟨V, hV⟩, -⟩ := (hC N n C).2.2 y hy
    refine ⟨by rw [hK]; exact w426379, ?_, fun c hc => ?_⟩
    · have hyT : C.v864413 y y := by simpa using hV.2.1 0
      rw [hK, w392376, ← w426379.dotProduct_mulVec_zero_iff, w780798,
        w230770 hC hs hy              hμ hyT]
      simpa using w743920 hL hG hC    hs hy hμ
    · obtain ⟨w924030, htan⟩ := w903114 c hc
      obtain ⟨ν, hν⟩ := w007582 hC hs w924030
      have hiff : ∀ W, C.v864413 (c • y) W ↔ C.v864413 y W := fun W =>
        ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using ((hC N n C).2.2 _ w924030).1 c⁻¹ (inv_ne_zero hc) |>.2 W h,
          htan W⟩
      rw [hK, w977438 hL hG hC hs w924030 hν]
      have hm : w102408 σ μ y = (‖c‖ ^ 2 : ℝ) • w102408 σ ν (c • y) := by
        apply w193874
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, w780798, w780798,
          w865200 hC hs w924030 hy hν hμ hiff]
        have hT := w109352 hC hs hy hμ W
        have key := w742360 hL hG hC hs hc hy hμ hν (w189053 hT c⁻¹)
        rw [smul_inv_smul₀ hc, w201065] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X B z hX hB hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := w007582 hC hs hy
    rw [w098123, w977438 hL hG hC hs hy hμ, w392376, w780798, Complex.ofReal_re,
      w230770 hC hs hy hμ (w453083 hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact w892806 hL hG hC hs hX hB hF hμ

end w439130.w772194
