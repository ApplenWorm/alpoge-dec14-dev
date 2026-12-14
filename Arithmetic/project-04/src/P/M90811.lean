import P.M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.Core
open w772194 (v506607 w142498)

variable {X X' : Type} {n : ℕ}

private lemma w599539 (U : w166840 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.v296260 g ≤ U.v296260 g' := by
  unfold w166840.v296260
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma w063352 {U : w166840 X n} {f : X → ℂ} (hf : U.w418478 f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.w026923 fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : w439130.w705092.v728589 (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [w439130.w705092.v728589, w142498]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma w000170 (l : v602443) {U : w166840 X n} (hU : U.w169128) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.w026923 (B i)) : U.w026923 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, w081924, -⟩ := l.w998366 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w081924 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma w266343 (l : v602443) {U : w166840 X n} (hU : U.w169128) {B : X → ℝ} (h : U.w026923 B)
    (k : ℕ) : U.w026923 ((k : ℝ) • B) := by
  have := w000170 l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma w537973 (l : v602443) {U : w166840 X n} (hU : U.w169128) {B : X → ℝ} (h : U.w026923 B) :
    U.v414791 B :=
  ⟨B, 0, h, (l.w998366 n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma w549491 (l : v602443) {U : w166840 X n} (hU : U.w169128) {φ ψ : X → ℝ} (hφ : U.v414791 φ)
    (hψ : U.v414791 ψ) : U.v414791 (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, w081924, -⟩ := l.w998366 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', w081924 _ _ hB hC, w081924 _ _ hB' hC', by abel⟩

private lemma w001677 (l : v602443) {U : w166840 X n} (hU : U.w169128) {φ ψ : X → ℝ} (hφ : U.v414791 φ)
    (hψ : U.v414791 ψ) : U.v414791 (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, w081924, -⟩ := l.w998366 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, w081924 _ _ hB hC', w081924 _ _ hB' hC, by abel⟩

private lemma w693908 {U : w166840 X n} {φ : X → ℝ} (h : U.v414791 φ) : U.w021741 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma w680201 {n' : ℕ} {U : w166840 X n} {U' : w166840 X n'} (w559697 : ∀ B, U.w026923 B → U'.w026923 B) {φ : X → ℝ}
    (h : U.v414791 φ) : U'.v414791 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', w559697 B hB, w559697 B' hB', rfl⟩

private lemma w707797 {U U' : w166840 X n} (w976298 : U'.Ω ⊆ U.Ω) (w245098 : ∀ f, U.w418478 f → U'.w418478 f)
    {B : X → ℝ} (h : U.w026923 B) : U'.w026923 B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => w245098 _ (hW i), fun x hx => hpos x (w976298 hx)⟩


private lemma w044856 (l : v602443) {e : ℕ} {U V : w166840 X n} {J : X → ℂ} {π : X' → X}
    (hU : U.w712291) (hUV : U.w575226 V J) (hπ : U.v372544 π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (w749115 : U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (w425588 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).v296260 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, w690432, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, w383421, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [w690432 _ hg]
  calc (U.pull π).v296260 (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).v296260 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine w599539 _ fun z hz => ?_
        by_cases w513829 : J (π z) = 0
        · simp [w513829]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 w513829) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [w425588 z hz])
    _ = U.v296260 (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := w383421 _
    _ ≤ U.v296260 (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine w599539 _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold w166840.v296260
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) w749115


private lemma w067503 {D : MvPolynomial (Fin 1) ℂ} (hD : D ≠ 0) :
    {t : ℂ | MvPolynomial.eval (fun _ => t) D = 0}.Finite := by
  set D' : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) D with hD'
  have hcomp : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Subsingleton.elim i 0]
  have hinv : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) D' = D := by
    rw [hD', ← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
  have w008639 : D' ≠ 0 := by
    intro h0
    apply hD
    rw [← hinv, h0, map_zero]
  refine (Polynomial.finite_setOfPred_isRoot w008639).subset fun t ht => ?_
  have heval : Polynomial.eval t D' = MvPolynomial.eval (fun _ => t) D := by
    rw [hD', ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      ← MvPolynomial.coe_aeval_eq_eval]
    simp
  show Polynomial.IsRoot D' t
  rw [Polynomial.IsRoot.def, heval]
  exact ht

private lemma w301956 (l : v602443) {U : w166840 X n} (hU : U.w712291) {h : X → ℂ}
    (hh : U.w418478 h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ x ∈ U.Ω, h x = 0 → MvPolynomial.eval (U.p x) Q = 0 := by
  obtain ⟨-, -, -, hnorm, -⟩ := l.w998366 n X U hU.1
  obtain ⟨a, P, hP⟩ := hnorm h hh
  have hQ : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → MvPolynomial.eval ξ (P.coeff 0) =
      ∏ i ∈ (hU.1.2.2.2 ξ).toFinset, (0 - MvPolynomial.eval ξ U.Δ ^ a * h i) := by
    intro ξ hξ
    rw [← Polynomial.eval₂_at_zero, hP ξ hξ 0, finprod_mem_eq_finite_toFinset_prod _ (hU.1.2.2.2 ξ)]
  refine ⟨P.coeff 0, fun w307765 => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨-, -, -, -, -, -, w759487, -⟩ := l.w793227 n X U hU.1
    have w532567 := (w759487 hU.2.isPreconnected h hh.1 h0).2
    obtain ⟨x₀, hx₀, -⟩ := h0
    have hopen : IsOpen {ξ : v506607 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
    have hpos := hopen.measure_pos volume ⟨U.p x₀, hU.1.2.1 x₀ hx₀⟩
    obtain ⟨ξ, hξ, w348388⟩ : ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ξ ∉ U.p '' {x ∈ U.Ω | h x = 0} := by
      by_contra hc
      refine hpos.ne' (measure_mono_null (fun ξ hξ => ?_) w532567)
      by_contra w348388
      exact hc ⟨ξ, hξ, w348388⟩
    have h1 := hQ ξ hξ
    rw [w307765, map_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨x, hx, hx0⟩ := h1
    rw [Set.Finite.mem_toFinset] at hx
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at hx0
    rcases hx0 with hx0 | hx0
    · exact pow_ne_zero a hξ hx0
    · exact w348388 ⟨x, ⟨hx.1, hx0⟩, hx.2⟩
  · have hξ := hU.1.2.1 x hx
    rw [hQ _ hξ]
    refine Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hx, rfl⟩) ?_
    rw [hx0, mul_zero, sub_zero]

private lemma w691961 (l : v602443) {U V : w166840 X n} {J : X → ℂ} (hU : U.w712291)
    (hUV : U.w575226 V J) {h : X → ℂ} (hh : U.w418478 h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ V.Ω, h x ≠ 0 := by
  obtain ⟨-, ⟨v, w573381⟩, ⟨g, hg, w691811, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, w759487, -⟩ := l.w793227 n X U hU.1
  have w005232 := (w759487 hU.2.isPreconnected h hh.1 h0).1
  rw [w691811] at w573381 ⊢
  obtain ⟨W, w909655, w608196⟩ := continuousOn_iff'.1 (hcont g hg.1) {0}ᶜ isOpen_compl_singleton
  have w002246 : v ∈ W ∩ U.Ω := by
    rw [← w608196]
    exact ⟨w573381.2, w573381.1⟩
  obtain ⟨x, hxW, hxU, hx⟩ := mem_closure_iff.1 (w005232 w573381.1) W w909655 w002246.1
  have hxg : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := by
    rw [w608196]
    exact ⟨hxW, hxU⟩
  exact ⟨x, ⟨hxU, hxg.1⟩, hx⟩

private lemma w508845 (l : v602443) {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ L in v094498 n, {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}.Finite := by
  let E : w166840 (v506607 (n + 1)) (n + 1) := ⟨∅, id, Q⟩
  have hE : E.w169128 := ⟨hQ, fun x hx => hx.elim, IsCoveringMapOn.of_isEmpty _ _,
    fun ξ => Set.finite_empty.subset inter_subset_left⟩
  filter_upwards [(l.line n).2.2.2.2.2 _ E hE] with L hL
  refine (w067503 hL.1.1).subset fun t ht => ?_
  show MvPolynomial.eval (fun _ => t) (MvPolynomial.aeval
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q) = 0
  have key := MvPolynomial.aeval_bind₁ (fun _ : Fin 1 => t)
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q
  rw [← MvPolynomial.aeval_eq_bind₁] at key
  erw [key]
  show MvPolynomial.eval (fun i => (MvPolynomial.aeval (fun _ : Fin 1 => t))
    (MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0)) Q = 0
  have ht' : MvPolynomial.eval (L.1 + t • L.2) Q = 0 := ht
  convert ht' using 3
  funext i
  simp [mul_comm]

theorem w834035 : w316606 := by
  intro l c E w446746 al w015032 n X _ A U V J κ θ hU hκ hθ w092302 w749115 hUV η hη
  have hUs : U.w169128 := hU.1
  have hVs : V.w169128 := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, w976298, -⟩ := hUV.2.2.1
    rw [w976298]
    exact fun x hx => hx.1
  have w884478 : V.w418478 J := hUV.2.2.2.2.1
  have w632629 : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨hV, -, w121407, hcov⟩ := l.change (n + 1) X U V J hU hUV
  have hUp : ∀ i, U.w418478 fun x => U.p x i := fun i => by
    simpa using (l.w998366 (n + 1) X U hUs).1 (MvPolynomial.X i)
  obtain ⟨m, hm, w212918⟩ : ∃ m : ℝ, 0 < m ∧ 2 * V.w789529 θ / m ≤ η := by
    refine ⟨2 * |V.w789529 θ| / η + 1, add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos, ?_⟩
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos)]
    have h1 : 2 * |V.w789529 θ| / η * η = 2 * |V.w789529 θ| := div_mul_cancel₀ _ hη.ne'
    nlinarith [le_abs_self (V.w789529 θ)]
  obtain ⟨h, w146983, w767044, w000881⟩ := w092302
  obtain ⟨Q, w307765, hQ⟩ := w301956 l hV (hUV.2.2.2.1 h w146983)
    (w691961 l hU hUV w146983 w767044)
  filter_upwards [w000881 m] with j hj
  obtain ⟨-, w527049, -⟩ := w446746 X A j
  set π := A.proj j
  set e := (A.N j).index
  have hπ : U.v372544 π e := w527049 (n + 1) U
  obtain ⟨w636878, -, w372215, -, -⟩ := hcov (A.v752461 j) π e hπ
  obtain ⟨w546025, -, -, w756054, w444882, -, -, -, -, -⟩ := l.cover (n + 1) X (A.v752461 j) U π e hUs hπ
  obtain ⟨hWs, -, -, w414979, -, -, -, -, -, -⟩ := l.cover (n + 1) X (A.v752461 j) V π e hVs w636878
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  have w087005 : ∀ φ, U.v414791 φ → (V.pull π).v414791 (φ ∘ π) := by
    intro φ hφ
    obtain ⟨B, B', hB, hB', w012223⟩ := hφ
    refine ⟨B ∘ π, B' ∘ π, w707797 hWU w372215 (w444882 B hB),
      w707797 hWU w372215 (w444882 B' hB'), ?_⟩
    rw [w012223]
    rfl
  have w965219 : (V.pull π).v414791 (κ ∘ π) := w087005 κ hκ
  have w812566 : (V.pull π).v414791 (θ ∘ π) := w087005 θ hθ
  have w929143 : (V.pull π).w026923 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    w063352 (w414979 J w884478) fun z hz => w632629 _ hz
  have w413467 : (V.pull π).w021741 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m := by
    have h1 := w693908 (w001677 l hWs w965219 (w537973 l hWs w929143))
    have h2 := Submodule.smul_mem _ (1 / m) (w693908 w812566)
    have heq : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) =
        (κ ∘ π - fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) - (1 / m) • (θ ∘ π) := by
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  have w525378 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) (V.pull π).Ω :=
    ((l.w998366 (n + 1) _ (V.pull π) hWs).2.2.2.2.2.2.2.2 _ w413467).1
  have w179239 := w044856 l hU hUV hπ (w749115 (1 / m) (one_div_pos.2 hm))
    (θ' := fun z => θ (π z) / m) (fun z _ => (one_div_mul_eq_div m (θ (π z))).le) w525378
  have w213021 : V.w021741 κ := w121407 κ (w693908 hκ)
  have w636478 : V.w021741 θ := w121407 θ (w693908 hθ)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 _ (V.pull π) hWs,
    ((E.w772576 n X V hVs).1 κ w213021).1, ((E.w772576 n X V hVs).1 θ w636478).1,
    c.w437038 n _ (V.pull π) _ hWs w525378 w179239, w508845 l w307765]
    with L w833823 w676101 w826431 w644369 w944725 w862032
  obtain ⟨w965886, w757970, -, -, -, w720437, -, -⟩ := w833823
  obtain ⟨hCs, -, -, w002338, w868348, -, -, -⟩ := w676101
  have hC : (V.pull π).v532100 L = (V.v532100 L).pull π := rfl
  have w205402 : (V.v532100 L).v372544 π e := ⟨fun x hx => w636878.1 x hx.1, fun x hx => w636878.2 x hx.1⟩
  obtain ⟨-, w713593, -, -, -, w232035, -, -, -, -⟩ := l.cover 1 X _ (V.v532100 L) π e w965886 w205402
  obtain ⟨-, -, -, -, w317246⟩ := l.degree X (V.v532100 L) w965886
  obtain ⟨-, w106962, w201533, -, w764252⟩ := l.degree _ ((V.pull π).v532100 L) hCs
  obtain ⟨-, -, -, -, -, -, w248438, -, -⟩ := l.w998366 1 _ ((V.pull π).v532100 L) hCs
  set C := (V.pull π).v532100 L
  have w131130 : C.w021741 (κ ∘ π) := by rw [hC]; exact w232035 κ (w720437 κ w213021)
  have w703761 : C.w021741 (θ ∘ π) := by rw [hC]; exact w232035 θ (w720437 θ w636478)
  have hJC : C.w026923 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := w868348 _ w929143
  have w018992 : C.v414791 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    w549491 l hCs (w001677 l hCs (w680201 w868348 w965219)
      (w537973 l hCs hJC)) (w537973 l hCs (w266343 l hCs w248438 n))
  have w246619 : C.v838020 (κ ∘ π) = e * V.w789529 κ := by
    rw [hC, (w317246 κ (w720437 κ w213021)).2.2.2 _ π e w205402, w826431]
  have w638554 : C.v838020 (θ ∘ π) = e * V.w789529 θ := by
    rw [hC, (w317246 θ (w720437 θ w636478)).2.2.2 _ π e w205402, w644369]
  have w950156 : C.v838020 (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    w201533 (J ∘ π) (w002338 _ (w414979 J w884478)) fun z hz => w632629 _ hz.1
  have w139507 : C.v838020 C.α = e * V.v957260 := by
    rw [w106962, hC, w713593, w757970]
    push_cast
    ring
  have hJt : C.w021741 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := w693908 (w537973 l hCs hJC)
  have hαt : C.w021741 ((n : ℝ) • C.α) :=
    w693908 (w537973 l hCs (w266343 l hCs w248438 n))
  have w134998 : C.v838020 (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.w789529 κ + e * n * V.v957260 := by
    have h1 := ((w764252 _ (Submodule.sub_mem _ w131130 hJt)).2.2.1 _ hJt).1
    have h2 := ((w764252 _ (Submodule.sub_mem _ w131130 hJt)).2.2.1 _ hαt).1
    have h3 := (w764252 _ (w693908 (w537973 l hCs w248438))).2.1 n
    rw [sub_add_cancel, w246619, w950156] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, w139507]
    linarith
  have w691869 : ∀ σ a, C.w650034 σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) → w253765 σ (θ ∘ π) a →
      a = 0 ∨ a ≤ -m := by
    intro σ a hσ w786965 w634888
    have w372342 : (U.pull π).w650034 σ := by
      refine ⟨hσ.1.mono fun s hs => ⟨hs.1, hWU hs.2.1⟩, fun i => ?_⟩
      have w707104 : C.w418478 fun z => U.p (π z) i := w002338 _ (w372215 _ (w756054 _ (hUp i)))
      exact ((al 1 _ C hCs).1 σ hσ).1 _ w707104
    refine hj σ a w372342 ?_ w634888
    by_contra hc
    rw [Filter.not_frequently] at hc
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        C.p (σ s) 0 ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0} := by
      filter_upwards [hc, hσ.1] with s hs hs'
      have hz := hs'.2
      have h0 := hQ (π (σ s)) hz.1 (not_not.1 hs)
      have hp : V.p (π (σ s)) = L.1 + C.p (σ s) 0 • L.2 := hz.2
      rw [hp] at h0
      exact h0
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        ∀ t ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}, C.p (σ s) 0 ≠ t :=
      (Filter.eventually_all_finite w862032).2 fun t _ =>
        (w786965 fun _ => t).mono fun s hs ht => hs (funext fun _ => ht)
    obtain ⟨s, hs1, w344415⟩ := (h1.and h2).exists
    exact w344415 _ hs1 rfl
  have w685733 : C.v296260 (fun x => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) x - (θ ∘ π) x / m))) < ⊤ := by
    convert w944725 using 4 with z
    simp only [Function.comp_apply]
    ring_nf
  have hadj := w015032 _ C _ (θ ∘ π) m hCs w018992 w703761 hm w691869 w685733
  rw [w134998, w638554] at hadj
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have w036682 : (e : ℝ) * (2 * V.w789529 θ / m) ≤ e * η := mul_le_mul_of_nonneg_left w212918 he
  have hsplit : 2 * (e * V.w789529 θ) / m = (e : ℝ) * (2 * V.w789529 θ / m) := by ring
  rw [hsplit] at hadj
  nlinarith

end w439130.w705092.Core
