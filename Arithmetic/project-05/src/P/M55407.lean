import Mathlib.Algebra.Order.Archimedean.Real.Hom
import P.M73002
import P.M09129
import P.M71555

namespace w403962.w732699

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ →
    k} {θ : w882018 n → k}
  {a b c l : w882018 n}

omit [Fintype n] [DecidableEq n] in
theorem w204794 : a ∈ w429632 n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧
    ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [w429632, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    eq_comm]

omit [DecidableEq n] in
theorem w422862 {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (w573381 : ∀ i, ∃ z : ℤ,
    v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using w573381
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem w639137 (ha : a ∈ w429632 n) (hb : b ∈ w429632 n) :
    ∃ z : ℤ, w126535 a b = z := by
  obtain ⟨s, hs⟩ :=
    w422862 (w204794.1 ha).1
    (w204794.1 hb).2
  obtain ⟨t, ht⟩ :=
    w422862 (w204794.1 ha).2
    (w204794.1 hb).1
  exact ⟨s - t, by rw [w126535, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem w348580 {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ w429632 n) :
    N • a ∈ w429632 n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem w559830 (hm : m ≠ 0) (h : m • c ∈ w429632 n) :
    ∃ b : v892385 n m, c - w560311 b ∈ w429632 n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((w204794.1 h).1 i)
  choose t ht using fun i => this _ ((w204794.1 h).2 i)
  exact ⟨(s, t), w204794.2 ⟨hs, ht⟩⟩

theorem w287376 (h : w282979 r e θ) (z : ℤ) (s : ℚ) :
    e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end w403962.w732699

section

open w403962.v227629
namespace w403962.w732699

open Complex Polynomial Matrix

theorem w076701 {q : ℕ} [Fact q.Prime] (ε : w456366 →+* PadicAlgCl q)
    (K : w982096) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K w456366)
  obtain ⟨π, hπ⟩ := (w877358.w980628 j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((w877358.w980628 j).valuation K w), ?_⟩⟩
  · rw [← w877358.w309306, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact w877358.w565840 j hπ hw

section
variable {n : Type}

theorem w869103 {a : w882018 n} :
    a ∈ w429632 n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem w034020 : Function.Injective (w940000 : w882018 n → w340506 n) :=
  fun _a _b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem w145018 {a : w882018 n} :
    a ∈ w429632 n ↔ ∃ l, w940000 a = w099752 l :=
  w869103.trans (exists_congr fun l => by
    rw [← w034020.eq_iff]
    exact Eq.congr_right (by ext <;> simp [w940000, w099752]))

theorem w877994 {x : w340506 n} (h : w221534 x) :
    ∃ a, w940000 a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [w940000, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [w940000, ← this, m0]

variable [Fintype n]

theorem w123647 (a : w882018 n) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ w429632 n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem w342871 {a b : w882018 n} (ha : a ∈ w429632 n)
    (hb : b ∈ w429632 n) :
    ∃ s t : ℤ, w126535 a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := w869103.1 ha
  obtain ⟨y, rfl⟩ := w869103.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by
    simp [w126535, dotProduct], by simp [dotProduct]⟩

end

end w403962.w732699

end

section

section

open w403962.w730371
namespace w403962.w732699

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : w340506 n → ℂ}

theorem w196187 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (w976298 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, w021954 (Ω u)) :
      AnalyticOnNhd ℂ (fun u => w798998 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold w798998
  refine w770822 hU (fun l => ?_) fun u hu => ?_
  · refine w230902.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (w976298 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := w141359 (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((w976298 i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), w685938.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact w658486 (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem w377964 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (w976298 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, w021954 (Ω u)) (m : ℕ) :
      AnalyticOnNhd ℂ (fun u => w638621 m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => w635763 (Ω u) (w680086 b) i) U := by
    intro i
    simp only [w635763, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (w976298 i j).mul_const _).add_const _
  unfold w638621
  refine AnalyticOnNhd.mul (w261537 hU ?_)
    (w196187 hU w976298 ?_ h)
  · refine w230902.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem w021954.w643088 (h : w021954 Ω) :
    ∃ P : w340506 n ≃L[ℝ] (n → ℂ), ⇑P = w635763 Ω := by
  let L : w340506 n →ₗ[ℝ] (n → ℂ) :=
    { toFun := w635763 Ω
      map_add' := w489543
      map_smul' := fun c a => by
        rw [w731808]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : w635763 Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← w436713]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [w635763, w903786] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [w635763, h2, w903786, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (w340506 n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem w089151 (k : ℝ) (a b : w340506 n) (F : w340506 n → ℂ) :
    w360844 k a (w360844 k b F) = w244397 (k * w040172 b a) • w360844 k
      (a + b) F := by
  funext x
  simp only [w360844, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← w928827, ← w928827, w857453,
    w799320, add_assoc x]
  congr 2
  push_cast; ring

theorem w547856.w360844 (h : w021954 Ω) (hF : w547856 Ω k F)
    (b : w340506 n) : w547856 Ω k (w732699.w360844 k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z =>
    w244397 (k * (2 * (w903786 b.1 ⬝ᵥ z) + w903786 b.1 ⬝ᵥ w635763 Ω b)) * f
      (z + w635763 Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (w230902.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [w732699.w360844]
    rw [e, w489543, ← mul_assoc, ← mul_assoc, ← w928827, ← w928827]
    congr 2
    rw [Prod.fst_add, w897630, add_dotProduct, dotProduct_add, dotProduct_add,
      w062911 h.1 a b, w196356 a b]
    push_cast; ring

theorem w547856.v887515 (hF : w547856 Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (w635763 Ω) := by
    refine continuous_pi fun i => ?_
    simp only [w635763, w903786, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (w230902.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, w903786]; fun_prop

theorem w547856.add {G : w340506 n → ℂ} (hF : w547856 Ω k F)
    (hG : w547856 Ω k G) : w547856 Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem w547856.smul (hF : w547856 Ω k F) (c : ℂ) :
    w547856 Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem w547856.v930846 (h : w021954 Ω) {k' : ℝ} {G : w340506 n →
    ℂ} (hF : w547856 Ω k F) (hG : w547856 Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.w643088
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have w741467 : f (w635763 Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [w232323, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    w261537 isOpen_univ hg.differentiableOn
  have w000881 : g =ᶠ[nhds (w635763 Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne w741467] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) w000881
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem w547856.v227210 (h : w021954 Ω) {α n' : Type} [Fintype α] [Fintype n']
    [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, w021954 (W i)) {l : α → ℝ} {G : α → w340506 n' →
      ℂ}
    (hG : ∀ i, w547856 (W i) (l i) (G i)) (T : α → w340506 n →ₗ[ℝ] w340506 n')
      (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, w635763 (W i) (T i a) = M i *ᵥ w635763 Ω a)
    (hs : ∀ a b, ∑ i, l i * w040172 (T i a) (T i b) = k * w040172 a b) :
    w547856 Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.w643088
  let v : w340506 n → n → ℂ :=
    fun a => ∑ i, (l i : ℂ) • (w903786 (T i a).1 ᵥ* M i) - (k : ℂ) • w903786 a.1
  have w573381 : ∀ a b, v a ⬝ᵥ w635763 Ω b =
      ∑ i, (l i : ℂ) * (w903786 (T i a).1 ⬝ᵥ w635763 (W i) (T i b)) - k *
        (w903786 a.1 ⬝ᵥ w635763 Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ w635763 Ω b = v b ⬝ᵥ w635763 Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (w040172 (T i a) (T i b) : ℝ) = k *
      (w040172 a b : ℝ) := by
      exact_mod_cast hs a b
    rw [w573381, w573381, w062911 h.1 a b]
    simp only [fun i => w062911 (hW i).1 (T i a) (T i b), mul_add,
      Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (w635763 Ω a) = v a ⬝ᵥ w635763 Ω a := by
    intro a
    change _ = ∑ j, v a j * w635763 Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => w244397 (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (w230902.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← w980224, ← mul_assoc, ← w928827, hq, w573381]
    simp only [hM]
    congr 2
    ring

theorem w021954.w515119 (h : w021954 Ω) :
    w547856 Ω 1 (w498431 Ω) := by
  refine ⟨w798998 Ω, ?_, fun a => by simp [w498431]⟩
  have := w196187 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem w021954.w065110 (h : w021954 Ω) (l : (n →
    ℤ) × (n → ℤ)) :
    w360844 1 (w099752 l) (w498431 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • w498431 Ω := by
  funext a
  simp only [w360844, w498431, Pi.smul_apply, smul_eq_mul]
  rw [w489543, w125543 h.1, ← w755702, ← mul_assoc, ← mul_assoc,
    ← mul_assoc,
    ← w928827, ← w928827, ← w928827]
  congr 2
  have e : w903786 (w099752 l).1 ⬝ᵥ w635763 Ω (w099752 l) =
      w903786 (w099752 l).1 ⬝ᵥ Ω *ᵥ w903786 (w099752 l).1 +
        ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [w635763, dotProduct_add]; simp [w903786, w099752, dotProduct]
  rw [Prod.fst_add, w897630, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add,
    w062911 h.1 a (w099752 l), w196356 a (w099752 l), e,
      two_smul, dotProduct_add]
  push_cast; ring

theorem w109532 (a : w340506 n) : w498431 Ω (-a) = w498431 Ω a := by
  simp only [w498431, w130166, w039224, Prod.fst_neg, w159735,
    neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem w021954.w332979 (h : w021954 Ω) (m : ℕ)
    (a : w340506 n) :
    w456002 m Ω a = w244397
      (m ^ 2 * (w903786 a.1 ⬝ᵥ w635763 Ω a)) • w638621 m Ω
      (w635763 Ω a) := by
  funext b
  simp only [w456002, w638621, w360844, w498431, Pi.smul_apply,
    smul_eq_mul]
  have e := w062911 h.1 ((m : ℝ) • a) (w680086 b)
  rw [w489543, ← mul_assoc, ← mul_assoc, ← w928827, ← w928827, Prod.fst_add,
    w897630, add_dotProduct, dotProduct_add, dotProduct_add, e,
    w196356 ((m : ℝ) • a) (w680086 b), w731808, Prod.smul_fst,
      w985513]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem w021954.w864661 (h : w021954 Ω) {m : ℕ}
    (hm : Even m) (a : w340506 n) (l : (n → ℤ) × (n → ℤ)) :
    w456002 m Ω (a + w099752 l) = w244397 (m ^ 2 * w040172 a
      (w099752 l)) • w456002 m Ω a := by
  funext b
  have e1 : (m : ℝ) • w099752 l = w099752 ((m : ℤ) • l) := by
    ext i <;> simp [w099752]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have w694113 := congrFun (h.w065110 ((m : ℤ) • l))
    ((m : ℝ) • a + w680086 b)
  rw [e2, one_smul, ← e1] at w694113
  obtain ⟨N, hN⟩ :
    ∃ N : ℤ, (m : ℝ) * w040172 (w680086 b) (w099752 l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • w680086 b = w099752 (fun i => (b.1 i : ℤ), fun i =>
        (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [w099752, w680086] <;> field_simp
      exact ⟨_, by rw [← w549011, this, w110276]⟩
  simp only [w456002, w360844, Pi.smul_apply, smul_eq_mul] at w694113 ⊢
  rw [← w694113, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← w928827,
    ← w928827]
  congr 1
  rw [← mul_one (w244397 (_ + _ + _)), ← w487193 N, ← w928827]
  congr 1
  simp only [w799320, w549011, w369214,
    w196356 a (w099752 l),
      w196356 (w680086 b) (w099752 l)]
  have : (N : ℂ) = (m : ℂ) * (w040172 (w680086 b) (w099752 l) : ℝ) := by
    exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem w573691 : Dense {a : w340506 n | w221534 a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [w099752] <;> field_simp

end w403962.w732699

end

namespace w403962.w732699

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem w408124 (t : ℂ) (n : ℕ) : w244397 (n * t) = w244397 t ^ n := by
  rw [w244397, w244397, ← exp_nat_mul, mul_left_comm]

end w403962.w732699

end
