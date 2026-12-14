module
public import P.M38405
public import P.M56050
public import P.M04514

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w597018
open MvPolynomial Filter Topology

theorem w186938 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {f : X → ℂ}
    (hf : Differentiable ℂ f) {V : Set X} (hV : IsOpen V) (w713276 : V.Nonempty) (h0 : ∀ z ∈ V, f z = 0)
    (z : X) : f z = 0 := by
  obtain ⟨z₀, hz₀⟩ := w713276
  set φ : ℂ → ℂ := fun t => f (z₀ + t • (z - z₀)) with hφ
  have hd : Differentiable ℂ φ := hf.comp (by fun_prop)
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have w000881 : φ =ᶠ[𝓝 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) w000881
    (Set.mem_univ 1)
  simpa [hφ] using this

theorem w273753 {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Countable κ]
    (f : κ → X → ℂ) (hf : ∀ k, Differentiable ℂ (f k)) :
    ∀ᶠ z in residual X, ∀ k, (∀ w, f k w = 0) ∨ f k z ≠ 0 := by
  refine eventually_countable_forall.2 fun k => ?_
  by_cases h : ∀ w, f k w = 0
  · exact Eventually.of_forall fun _ => Or.inl h
  refine Filter.mem_of_superset (residual_of_dense_open (s := {z | f k z ≠ 0}) ?_ ?_) fun z hz => Or.inr hz
  · exact isOpen_ne_fun (hf k).continuous continuous_const
  · rw [dense_iff_inter_open]
    intro U hU w713276
    by_contra hc
    exact h (w186938 (hf k) hU w713276 fun z hz => by
      by_contra hz'
      exact hc ⟨z, hz, hz'⟩)

variable [Algebra w687479 ℂ]

theorem v845200 {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ι → X → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (Q : MvPolynomial ι w687479) :
    Differentiable ℂ fun w => aeval (fun i => f i w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hf i)

omit [Algebra w687479 ℂ]

theorem w638349 : Countable w687479 :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ w687479).trans (by simp))

theorem w203117 {σ : Type} [Countable σ] : Countable (MvPolynomial σ w687479) := by
  haveI := w638349
  exact Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem w763949 {E σ : Type} [Field E] [Algebra w687479 E] (x : σ → E)
    (hx : IntermediateField.adjoin w687479 (Set.range x) = ⊤) (y : E) :
    ∃ P Q : MvPolynomial σ w687479, y = aeval x P / aeval x Q := by
  have hy : y ∈ IntermediateField.adjoin w687479 (Set.range x) := hx ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  exact ⟨P, Q, rfl⟩

theorem w353960 {σ : Type} [Algebra w687479 ℂ] (φ : MvPolynomial σ w687479 →ₐ[w687479] ℂ) {b : ℂ}
    (hb : b ∈ IntermediateField.adjoin w687479 (Set.range φ)) : ∃ A B, b = φ A / φ B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hb
  rw [← AlgHom.coe_range, Algebra.adjoin_eq] at hr hs
  obtain ⟨A, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := hs
  exact ⟨A, B, rfl⟩

theorem w543819 {E σ : Type} [Field E] [Algebra w687479 E] [Finite σ] (x : σ → E)
    (hx : IntermediateField.adjoin w687479 (Set.range x) = ⊤) : Countable E := by
  haveI : Countable (MvPolynomial σ w687479) := w203117
  refine Function.Surjective.countable
    (f := fun w837989 : MvPolynomial σ w687479 × MvPolynomial σ w687479 => aeval x w837989.1 / aeval x w837989.2) fun y => ?_
  obtain ⟨P, Q, rfl⟩ := w763949 x hx y
  exact ⟨(P, Q), rfl⟩

theorem w118930 [Algebra w687479 ℂ] {E σ : Type} [Field E] [Algebra w687479 E] (x : σ → E)
    (hx : IntermediateField.adjoin w687479 (Set.range x) = ⊤) (φ : MvPolynomial σ w687479 →ₐ[w687479] ℂ)
    (h : ∀ P, aeval x P = 0 ↔ φ P = 0) : ∃ ev : E →ₐ[w687479] ℂ, ∀ P, ev (aeval x P) = φ P := by
  set I := RingHom.ker (aeval x : MvPolynomial σ w687479 →ₐ[w687479] E)
  let e : MvPolynomial σ w687479 ⧸ I →+* E := Ideal.Quotient.lift I (aeval x).toRingHom fun a ha => ha
  let f : MvPolynomial σ w687479 ⧸ I →+* ℂ := Ideal.Quotient.lift I φ.toRingHom fun a ha => (h a).1 ha
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ha)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h P).2 ha))
  letI : Algebra (MvPolynomial σ w687479 ⧸ I) E := e.toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ w687479 ⧸ I) E := (faithfulSMul_iff_algebraMap_injective _ _).2 he
  haveI : IsFractionRing (MvPolynomial σ w687479 ⧸ I) E := IsFractionRing.of_field (R := _) (K := E) fun y => by
    obtain ⟨P, Q, rfl⟩ := w763949 x hx y
    exact ⟨Ideal.Quotient.mk I P, Ideal.Quotient.mk I Q, rfl⟩
  let ev : E →+* ℂ := IsFractionRing.lift hf
  have w000881 : ∀ P, ev (aeval x P) = φ P := fun P =>
    IsFractionRing.lift_algebraMap (K := E) hf (Ideal.Quotient.mk I P)
  refine ⟨⟨ev, fun a => ?_⟩, w000881⟩
  have := w000881 (MvPolynomial.C a)
  rw [aeval_C, show φ (C a) = algebraMap w687479 ℂ a from φ.commutes a] at this
  exact this

theorem w148587 {ι B R : Type} [Fintype ι] [DecidableEq B] [CommSemiring R] (β : ι → B)
    (b : B) {P : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : m ∈ P.support) : w030420 β b m ≤ P.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

variable [Algebra w687479 ℂ] {g M : ℕ}

def w011707 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (w : J → Fin g → ℂ)
    (p : J × w935068 g M) : ℂ :=
  w304546 M τ (w p.1) p.2

def w598842 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (z : J → Fin g → ℂ) : Prop :=
  ∀ Q : MvPolynomial (J × w935068 g M) w687479, (∀ w, aeval (w011707 M τ w) Q = 0) ∨
    aeval (w011707 M τ z) Q ≠ 0

def w944897 (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : w935068 g M) : ℂ :=
  w304546 M τ w c / w304546 M τ w (w450659 hM)

theorem w153919 {J : Type} [Fintype J] (τ : Matrix (Fin g) (Fin g) ℂ)
    (hd : ∀ c : w935068 g M, Differentiable ℂ fun z => w304546 M τ z c) :
    ∀ᶠ z in residual (J → Fin g → ℂ), w598842 M τ z := by
  haveI : Countable (MvPolynomial (J × w935068 g M) w687479) := w203117
  have hp : ∀ p : J × w935068 g M, Differentiable ℂ fun w : J → Fin g → ℂ => w011707 M τ w p :=
    fun p => by
      have h1 : Differentiable ℂ fun w : J → Fin g → ℂ => w p.1 := differentiable_apply p.1
      exact (hd p.2).comp h1
  exact w273753 (fun Q w => aeval (w011707 M τ w) Q) fun Q =>
    v845200 (X := J → Fin g → ℂ) (fun p w => w011707 M τ w p) hp Q

theorem w598842.w627943 {τ : Matrix (Fin g) (Fin g) ℂ} {J : Type} {z : J → Fin g → ℂ}
    (hz : w598842 M τ z) {c : w935068 g M} (hc : ∃ w, w304546 M τ w c ≠ 0) (j : J) :
    w304546 M τ (z j) c ≠ 0 := by
  rcases hz (X (j, c)) with h | h
  · obtain ⟨w, hw⟩ := hc
    exact absurd (by simpa [w011707] using h fun _ => w) hw
  · simpa [w011707] using h

theorem w530351 {τ : Matrix (Fin g) (Fin g) ℂ} (P : MvPolynomial (w935068 g M) w687479) :
    P ∈ w798904 w687479 (algebraMap w687479 ℂ) τ M ↔ ∀ w, aeval (fun c => w304546 M τ w c) P = 0 := by
  rw [w619381]
  simp only [eval_map, aeval_def]

end w439130.w611278.Dual.w597018
