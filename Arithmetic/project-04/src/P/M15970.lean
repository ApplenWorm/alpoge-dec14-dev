import P.M91589

noncomputable section

open Set Filter Topology

namespace w439130.w705092.v746865
open w772194

section Lemmas

variable {n : ℕ}

private lemma w560389 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w005556 {ι : Type} [Fintype ι] (d : ℂ) (v : ι → ℂ) :
    w142498 (fun i => d * v i) = ‖d‖ ^ 2 * w142498 v := by
  simp only [w142498, norm_mul, mul_pow, Finset.mul_sum]

private lemma w247572 (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : v506607 n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (v506607 n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma w088307 (k : Type) [Field k] [Algebra k ℂ]
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (F : Fin N → Polynomial (MvPolynomial (Fin n) k)), LinearIndependent k c ∧
      S = ∑ i, Polynomial.C (MvPolynomial.C (c i)) * w379750 (F i) := by
  classical
  set T : Finset ℂ := S.support.biUnion fun r => (S.coeff r).support.image fun m => (S.coeff r).coeff m
  set V : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  set b := Module.finBasis k V
  set co : ℂ → Fin (Module.finrank k V) → k := fun z i => if hz : z ∈ V then b.repr ⟨z, hz⟩ i else 0
  have w734129 : ∀ z ∈ V, ∑ i, (b i : ℂ) * algebraMap k ℂ (co z i) = z := by
    intro z hz
    have h2 := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_rhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [co, hz, ↓reduceDIte]
    rw [Algebra.smul_def, mul_comm]
  let W : AddSubmonoid (Polynomial (MvPolynomial (Fin n) ℂ)) :=
    { carrier := {P | ∃ F : Fin (Module.finrank k V) → Polynomial (MvPolynomial (Fin n) k),
        P = ∑ i, Polynomial.C (MvPolynomial.C (b i : ℂ)) * w379750 (F i)}
      add_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨F + G, by simp [w379750, Polynomial.map_add, mul_add, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp [w379750]⟩ }
  have hmono : ∀ (r : ℕ) (v : Fin n →₀ ℕ) (z : ℂ), z ∈ V →
      Polynomial.monomial r (MvPolynomial.monomial v z) ∈ W := by
    intro r v z hz
    refine ⟨fun i => Polynomial.monomial r (MvPolynomial.monomial v (co z i)), ?_⟩
    simp only [w379750, Polynomial.map_monomial, MvPolynomial.map_monomial, Polynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial]
    rw [← map_sum, ← map_sum, w734129 z hz]
  have hS : S ∈ W := by
    rw [S.as_sum_support]
    refine AddSubmonoid.sum_mem _ fun r hr => ?_
    rw [(S.coeff r).as_sum, map_sum]
    refine AddSubmonoid.sum_mem _ fun v w573381 => hmono r v _ (Submodule.subset_span ?_)
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨v, w573381, rfl⟩⟩
  obtain ⟨F, hF⟩ := hS
  exact ⟨Module.finrank k V, fun i => (b i : ℂ), F, b.linearIndependent.map' V.subtype V.ker_subtype, hF⟩

private lemma w103303 {X : Type} [TopologicalSpace X] [Nonempty X] (Z : v748001 n)
    (e : X → v506607 n × ℂ) (he : Topology.IsEmbedding e) (hrange : range e = Z.w715738) {Ω : Set X}
    (w976298 : IsClopen Ω) (H : X → ℂ)
    (hH : ∀ (O : Set (v506607 n)) (σ : v506607 n → X), IsOpen O → ContinuousOn σ O →
      (∀ ζ ∈ O, σ ζ ∈ Ω ∧ (e (σ ζ)).1 = ζ) → DifferentiableOn ℂ (H ∘ σ) O) :
    Z.w149247 fun p => Ω.indicator H (Function.invFun e p) := by
  intro U' t' ⟨hU', ht', w356937⟩
  set σ : v506607 n → X := fun ζ => Function.invFun e (ζ, t' ζ) with hσ
  have w065725 : ∀ ζ ∈ U', e (σ ζ) = (ζ, t' ζ) := fun ζ hζ =>
    Function.invFun_eq (show (ζ, t' ζ) ∈ range e from hrange ▸ w356937 ζ hζ)
  have w617200 : ContinuousOn σ U' :=
    he.isInducing.continuousOn_iff.2 ((continuousOn_id.prodMk ht'.continuousOn).congr fun ζ hζ => w065725 ζ hζ)
  intro ζ hζ
  by_cases w198071 : σ ζ ∈ Ω
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ω) := w617200.isOpen_inter_preimage hU' w976298.isOpen
    have hd := hH _ σ hO (w617200.mono inter_subset_left) fun ζ' h' => ⟨h'.2, by rw [w065725 ζ' h'.1]⟩
    refine ((hd.differentiableAt (hO.mem_nhds ⟨hζ, w198071⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, w198071⟩) fun ζ' h' => Set.indicator_of_mem (show σ ζ' ∈ Ω from h'.2) H
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ωᶜ) := w617200.isOpen_inter_preimage hU' w976298.isClosed.isOpen_compl
    refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, w198071⟩) fun ζ' h' => Set.indicator_of_notMem (show σ ζ' ∉ Ω from h'.2) H

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma w595895 (ξ : Fin n → K) (t : K) (A B : Polynomial (MvPolynomial (Fin n) k)) :
    w492717 ξ t (A * B) = w492717 ξ t A * w492717 ξ t B := by
  simp only [w492717, Polynomial.eval₂_mul]

private lemma w293528 (ξ : Fin n → K) (t : K) (q : MvPolynomial (Fin n) k) :
    w492717 ξ t (Polynomial.C q) = MvPolynomial.aeval ξ q := by
  simp only [w492717, Polynomial.eval₂_C]; rfl

variable [Algebra k ℂ]

private lemma w986085 {R : Subalgebra k K} (φ : w703009 R) : φ.val (0 : K) = 0 := by
  unfold w703009.val
  simp only [R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma w106800 {R : Subalgebra k K} (φ : w703009 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  unfold w703009.val
  simp only [R.mul_mem hx hy, hx, hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private lemma w326573 {R : Subalgebra k K} (φ : w703009 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (m : ℕ) :
    φ.val (x ^ m * y) = φ.val x ^ m * φ.val y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, w106800 φ hx (R.mul_mem (R.pow_mem hx m) hy), ih, pow_succ', mul_assoc]

end Lemmas

theorem w032621 : w924663 := by
  intro w127987 w635197 points k K _ _ _ _ n ξ t Δ Z w512847 Ω w976298 h w245098 w713276
  obtain ⟨w246726, hrange, hΔ, w107972, w000881⟩ := points k K n ξ t Δ Z w512847
  obtain ⟨φ₀, w350048, hφ₀⟩ := w713276
  have : Nonempty (w703009 (w894713 ξ t Δ)) := ⟨φ₀⟩
  set e : w703009 (w894713 ξ t Δ) → v506607 n × ℂ := fun φ => (φ.v821038 ξ, φ.val t) with w878028
  have hinj : Function.Injective e := w246726.injective
  have hdisc : Z.w739387 = MvPolynomial.map (algebraMap k ℂ) Δ := w512847.1
  have w557215 : ∀ φ, e φ ∈ Z.w715738 := fun φ => hrange ▸ mem_range_self φ
  have w190414 : ∀ φ, MvPolynomial.eval (e φ).1 Z.w739387 ≠ 0 := fun φ => (w557215 φ).2
  have w844863 : MvPolynomial.aeval ξ Δ ∈ w894713 ξ t Δ := by
    simpa [w293528] using (w107972 (Polynomial.C Δ)).1
  have hδ : ∀ φ : w703009 (w894713 ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (e φ).1 Z.w739387 := by
    intro φ
    have h1 := (w107972 (Polynomial.C Δ)).2 φ
    rw [w293528] at h1
    rw [h1, hdisc]
    simp [w021680, w379750, e]
  obtain ⟨e₀, he₀⟩ := w127987 n Z
  obtain ⟨w938110, a, C, hC⟩ := w245098
  set H₀ : w703009 (w894713 ξ t Δ) → ℂ := fun φ => MvPolynomial.eval (e φ).1 Z.w739387 ^ a * h φ with w004413
  set H : v506607 n × ℂ → ℂ := fun p => Ω.indicator H₀ (Function.invFun e p) with hH
  have w528251 : ∀ φ, H (e φ) = Ω.indicator H₀ φ := fun φ => by
    simp only [H, Function.leftInverse_invFun hinj φ]
  have w429629 : Z.w149247 H := by
    refine w103303 Z e w246726 hrange w976298 H₀ fun O σ hO hσ w201214 => ?_
    have hs : DifferentiableOn ℂ (h ∘ σ) O :=
      w938110 O σ ⟨hO, hσ, fun ζ hζ => ⟨(w201214 ζ hζ).1, (w201214 ζ hζ).2⟩⟩
    refine (((w247572 Z.w739387).pow a).differentiableOn.mul hs).congr fun ζ hζ => ?_
    simp only [Function.comp_apply, H₀, (w201214 ζ hζ).2]
    rfl
  have w427657 : ∃ (B : ℝ) (b : ℕ), ∀ p ∈ Z.w715738, ‖H p‖ ≤ B * (1 + w142498 p.1) ^ b := by
    refine ⟨max C 0, a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1), ?_⟩
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hpos : 0 ≤ (1 + w142498 (e φ).1) ^ (a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1)) := by
      have := w560389 (e φ).1
      positivity
    rw [w528251]
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ]
      have h1 := hC φ hφ
      simp only [H₀, norm_mul, norm_pow, hdisc]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact mul_nonneg (le_max_right _ _) hpos
  obtain ⟨S, -, hS⟩ := he₀ H w429629 w427657
  obtain ⟨N, c, F, hc, w045178⟩ := w088307 k S
  have hsum : ∀ φ : w703009 (w894713 ξ t Δ), ∑ i, c i * φ.val (w492717 ξ t (F i)) =
      MvPolynomial.eval (e φ).1 Z.w739387 ^ e₀ * Ω.indicator H₀ φ := by
    intro φ
    have h1 := hS (e φ) (w557215 φ)
    rw [w528251] at h1
    rw [← h1, w045178]
    simp only [w021680, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(w107972 (F i)).2 φ]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, w492717 ξ t (F i) ≠ 0 := by
    by_contra! w264725
    have h1 := hsum φ₀
    have w359702 : φ₀ ∈ Ω := w350048
    rw [Set.indicator_of_mem w359702, show H₀ φ₀ = MvPolynomial.eval (e φ₀).1 Z.w739387 ^ a * h φ₀ from rfl] at h1
    simp only [w264725, w986085, mul_zero, Finset.sum_const_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (w190414 φ₀)) (mul_ne_zero (pow_ne_zero _ (w190414 φ₀)) hφ₀) h1.symm
  refine ⟨w492717 ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a), div_ne_zero hi₀ (pow_ne_zero _ hΔ), ?_⟩
  intro ι _ _ g s B hg hs hB
  obtain ⟨m, ⟨w496833, w961691⟩, hG⟩ := ((w000881 s hs).and (eventually_all.2 fun j => w000881 (g j) (hg j))).exists
  choose G hG using hG
  have w498977 : ∀ i, w492717 ξ t (F i * w496833) = w492717 ξ t (F i) * (MvPolynomial.aeval ξ Δ ^ m * s) := fun i => by
    rw [w595895, w961691]
  have w111912 : ∀ j, w492717 ξ t (Polynomial.C (Δ ^ (e₀ + a)) * G j) =
      MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) * g j := fun j => by
    rw [w595895, w293528, hG j, map_pow, pow_add _ (e₀ + a) m, mul_assoc]
  have hbound : ∀ p ∈ Z.w715738, ‖∑ i, c i * w021680 (w379750 (F i * w496833)) p‖ ^ 2 ≤
      max B 0 * w142498 fun j => w021680 (w379750 (Polynomial.C (Δ ^ (e₀ + a)) * G j)) p := by
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hL : ∑ i, c i * w021680 (w379750 (F i * w496833)) (e φ) =
        MvPolynomial.eval (e φ).1 Z.w739387 ^ e₀ * Ω.indicator H₀ φ *
          (MvPolynomial.eval (e φ).1 Z.w739387 ^ m * φ.val s) := by
      rw [← hsum φ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (w107972 (F i * w496833)).2 φ, w498977, w106800 φ (w107972 (F i)).1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ w844863 m) hs),
        w326573 φ w844863 hs, hδ, mul_assoc]
    have hR : (fun j => w021680 (w379750 (Polynomial.C (Δ ^ (e₀ + a)) * G j)) (e φ)) =
        fun j => MvPolynomial.eval (e φ).1 Z.w739387 ^ (e₀ + a + m) * φ.val (g j) := by
      funext j
      rw [← (w107972 _).2 φ, w111912, w326573 φ w844863 (hg j), hδ]
    rw [hL, hR, w005556]
    have hpos : 0 ≤ ‖MvPolynomial.eval (e φ).1 Z.w739387 ^ (e₀ + a + m)‖ ^ 2 := by positivity
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ, show H₀ φ = MvPolynomial.eval (e φ).1 Z.w739387 ^ a * h φ from rfl]
      have h1 : ∀ δ : ℂ, δ ^ e₀ * (δ ^ a * h φ) * (δ ^ m * φ.val s) = δ ^ (e₀ + a + m) * (h φ * φ.val s) :=
        fun δ => by ring
      rw [h1, norm_mul, mul_pow]
      calc ‖MvPolynomial.eval (e φ).1 Z.w739387 ^ (e₀ + a + m)‖ ^ 2 * ‖h φ * φ.val s‖ ^ 2
          ≤ ‖MvPolynomial.eval (e φ).1 Z.w739387 ^ (e₀ + a + m)‖ ^ 2 * (max B 0 * w142498 (φ.v821038 g)) :=
            mul_le_mul_of_nonneg_left ((hB φ hφ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (w560389 _))) hpos
        _ = _ := by rw [show w142498 (φ.v821038 g) = w142498 fun j => φ.val (g j) from rfl]; ring
    · rw [Set.indicator_of_notMem hφ, mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hpos (w560389 _))
  have hD := w635197 k K ι (Fin N) n ξ t Δ Z c (fun i => F i * w496833)
    (fun j => Polynomial.C (Δ ^ (e₀ + a)) * G j) (max B 0) w512847 hc hbound i₀
  intro O hO
  obtain ⟨j, hj⟩ := hD O hO
  refine ⟨j, ?_⟩
  simp only [w498977, w111912] at hj
  have hx : O.valuation (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) ≠ 0 := by
    exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hΔ)
  have e1 : w492717 ξ t (F i₀) * (MvPolynomial.aeval ξ Δ ^ m * s) =
      w492717 ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a) * s * MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) := by
    field_simp
    ring
  rw [e1, mul_comm (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) (g j), map_mul, map_mul] at hj
  exact le_of_mul_le_mul_right hj (zero_lt_iff.2 hx)

end w439130.w705092.v746865
