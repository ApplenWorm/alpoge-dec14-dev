module
public import P.M28044
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

noncomputable section
namespace w387988.w875162.w395737
open PeriodPair Filter Topology

variable {Λ : PeriodPair} {p : ℕ}

theorem w144425 (hp : p ≠ 0) (x y : ℤ) :
    ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p ∈ Λ.lattice ↔ (x : ZMod p) = 0 ∧ (y : ZMod p) = 0 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have key : ∀ z : ℤ, ((z : ℚ) / p).den = 1 ↔ (z : ZMod p) = 0 := by
    intro z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Rat.den_eq_one_iff]
    constructor
    · intro h
      refine ⟨((z : ℚ) / p).num, ?_⟩
      have h2 : (z : ℚ) = p * ((z : ℚ) / p).num := by rw [h]; field_simp
      exact_mod_cast h2
    · rintro ⟨k, rfl⟩
      have : ((((p : ℤ) * k : ℤ) : ℚ) / p) = (k : ℚ) := by push_cast; field_simp
      rw [this, Rat.num_intCast]
  have e : ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p = (((x : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ + (((y : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
    push_cast; ring
  rw [e, mul_ω₁_add_mul_ω₂_mem_lattice, key, key]

theorem w101958 (a : Fin 2 → ZMod p) :
    w030968 Λ a = ((((a 0).val : ℤ) : ℂ) * Λ.ω₁ + (((a 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
  simp [w030968]

theorem w322139 (hp : p ≠ 0) (a : Fin 2 → ZMod p) :
    (p : ℂ) * w030968 Λ a ∈ Λ.lattice := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [w030968, mul_div_cancel₀ _ hp']
  have h := add_mem (Submodule.smul_mem Λ.lattice ((a 0).val : ℤ) Λ.ω₁_mem_lattice)
    (Submodule.smul_mem Λ.lattice ((a 1).val : ℤ) Λ.ω₂_mem_lattice)
  simpa [zsmul_eq_mul] using h

theorem w791080 [NeZero p] {a b : Fin 2 → ZMod p}
    (h : w030968 Λ a - w030968 Λ b ∈ Λ.lattice) : a = b := by
  have e : w030968 Λ a - w030968 Λ b = ((((a 0).val - (b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val - (b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    rw [w101958, w101958]; push_cast; ring
  rw [e, w144425 (NeZero.ne p)] at h
  obtain ⟨h0, h1⟩ := h
  push_cast [ZMod.natCast_val, ZMod.cast_id', id] at h0 h1
  funext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

theorem w315000 [NeZero p] (a b : Fin 2 → ZMod p) :
    w030968 Λ a + w030968 Λ b - w030968 Λ (a + b) ∈ Λ.lattice := by
  have e : w030968 Λ a + w030968 Λ b - w030968 Λ (a + b) =
      ((((a 0).val + (b 0).val - (a 0 + b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val + (b 1).val - (a 1 + b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    simp only [w101958, Pi.add_apply]; push_cast; ring
  rw [e, w144425 (NeZero.ne p)]
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  constructor <;> ring

theorem w886269 (hodd : p % 2 = 1) (g : Fin 2 → ZMod p) (i : Fin 2) :
    ![Λ.ω₁ / 2, Λ.ω₂ / 2] i + w030968 Λ g ∉ Λ.lattice := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have odd : ∀ n : ℕ, ((1 / 2 + (n : ℚ) / p : ℚ)).den ≠ 1 := by
    intro n h
    rw [Rat.den_eq_one_iff] at h
    have h2 : ((((1 / 2 + (n : ℚ) / p : ℚ)).num : ℚ)) * (2 * p) = p + 2 * n := by
      rw [h]; field_simp
    have h3 : 2 * ((((1 / 2 + (n : ℚ) / p : ℚ)).num) * p) = (p : ℤ) + 2 * n := by
      have : ((((1 / 2 + (n : ℚ) / p : ℚ)).num * (2 * p) : ℤ) : ℚ) = ((p + 2 * n : ℤ) : ℚ) := by
        push_cast; exact h2
      have := Int.cast_injective this
      linarith
    generalize (((1 / 2 + (n : ℚ) / p : ℚ)).num) * p = m at h3
    omega
  fin_cases i
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 0 + w030968 Λ g = ((1 / 2 + ((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [w030968]; ring
    simp only [Fin.zero_eta] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.1
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 1 + w030968 Λ g = ((((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((1 / 2 + ((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [w030968]; ring
    simp only [Fin.mk_one] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.2

theorem w433757 {u v : ℂ → ℂ} (hu : Continuous u) (w573381 : Continuous v) (t : ℂ)
    (h : ∀ w, w + t ∉ Λ.lattice → u w = v w) : u = v := by
  have : Countable Λ.lattice := Countable.of_equiv _ Λ.latticeEquivProd.toEquiv.symm
  have hc : ((· + t) ⁻¹' (Λ.lattice : Set ℂ)).Countable :=
    (Set.countable_coe_iff.mp this).preimage (add_left_injective t)
  exact Continuous.ext_on (hc.dense_compl ℝ) hu w573381 fun w hw => h w hw

def w585832 (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t w : ℂ) : ℂ :=
  Λ.weierstrassP (w + t) * θ (p * w) ^ 2

def term (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t : ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (w585832 Λ θ p t) Set.univ

variable {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem w934615 (hθ : v907411 Λ η θ) (x : ℂ) : AnalyticAt ℂ (fun w => θ (p * w)) x :=
  (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul analyticAt_id)

theorem w865367 (hθ : v907411 Λ η θ) (t : ℂ) : MeromorphicOn (w585832 Λ θ p t) Set.univ := by
  intro x _
  have h1 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  exact h1.mul ((w934615 hθ x).pow 2).meromorphicAt

theorem w609221 {t x : ℂ} (hθ : v907411 Λ η θ) (h : x + t ∉ Λ.lattice) :
    AnalyticAt ℂ (w585832 Λ θ p t) x := by
  have h1 : AnalyticAt ℂ (fun w => Λ.weierstrassP (w + t)) x :=
    (Λ.analyticOnNhd_weierstrassP (x + t) h).comp (f := fun w => w + t) (analyticAt_id.add analyticAt_const)
  exact h1.mul ((w934615 hθ x).pow 2)

theorem w538565 {t x : ℂ} (hθ : v907411 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : meromorphicOrderAt (w585832 Λ θ p t) x = 0 := by
  have hpx : (p : ℂ) * x ∈ Λ.lattice := by
    have := sub_mem (Submodule.smul_mem Λ.lattice (p : ℤ) h) ht
    simpa [zsmul_eq_mul, mul_add] using this
  have h1 : meromorphicOrderAt (fun w => Λ.weierstrassP (w + t)) x = -2 :=
    (meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := Λ.weierstrassP) (c := t)).trans
      (Λ.order_weierstrassP _ h)
  have hA := w934615 (p := p) hθ x
  have hd : deriv (fun w => θ (p * w)) x ≠ 0 := by
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (by exact_mod_cast hp) (hθ.simple _ hpx)
  have h2 : analyticOrderAt (fun w => θ (p * w)) x = 1 :=
    hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((hθ.zero_iff _).2 hpx) hd
  have w400513 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  rw [show w585832 Λ θ p t =
    (fun w => Λ.weierstrassP (w + t)) * (fun w => θ (p * w)) ^ 2 from rfl,
    meromorphicOrderAt_mul w400513 (hA.meromorphicAt.pow 2), meromorphicOrderAt_pow hA.meromorphicAt,
    hA.meromorphicOrderAt_eq, h2, h1]
  rfl

theorem w451637 {t : ℂ} (hθ : v907411 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : 0 ≤ meromorphicOrderAt (w585832 Λ θ p t) x := by
  by_cases h : x + t ∈ Λ.lattice
  · rw [w538565 hθ hp ht h]
  · rw [(w609221 hθ h).meromorphicOrderAt_eq]
    cases analyticOrderAt (w585832 Λ θ p t) x <;> simp

theorem w224193 {t : ℂ} (hθ : v907411 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : AnalyticAt ℂ (term Λ θ p t) x := by
  have N := meromorphicNFOn_toMeromorphicNFOn (w585832 Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (w865367 hθ t) (Set.mem_univ x)]
  exact w451637 hθ hp ht x

theorem w264070 {t : ℂ} (hθ : v907411 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    Differentiable ℂ (term Λ θ p t) := fun x => (w224193 hθ hp ht x).differentiableAt

theorem w510315 {t x : ℂ} (hθ : v907411 Λ η θ) (h : x + t ∉ Λ.lattice) :
    term Λ θ p t x = Λ.weierstrassP (x + t) * θ (p * x) ^ 2 := by
  change toMeromorphicNFOn (w585832 Λ θ p t) Set.univ x = _
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (w865367 hθ t) (Set.mem_univ x),
    toMeromorphicNFAt_eq_self.2 (w609221 hθ h).meromorphicNFAt]
  rfl

theorem w883215 {t x : ℂ} (hθ : v907411 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : term Λ θ p t x ≠ 0 := by
  have N := meromorphicNFOn_toMeromorphicNFOn (w585832 Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_eq_zero_iff.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (w865367 hθ t) (Set.mem_univ x)]
  exact w538565 hθ hp ht h

theorem w557576 {t x : ℂ} (hθ : v907411 Λ η θ) (hx : (p : ℂ) * x ∈ Λ.lattice)
    (h : x + t ∉ Λ.lattice) : term Λ θ p t x = 0 := by
  rw [w510315 hθ h, (hθ.zero_iff _).2 hx]
  ring

theorem w891065 {t t' δ : ℂ} (hθ : v907411 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (ht' : (p : ℂ) * t' ∈ Λ.lattice) (hδ : (p : ℂ) * δ ∈ Λ.lattice) (w654578 : t + δ - t' ∈ Λ.lattice)
    (w : ℂ) : term Λ θ p t (w + δ) =
      Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w := by
  have hc := (w264070 hθ hp ht).continuous
  have hc' := (w264070 hθ hp ht').continuous
  refine congrFun (w433757 (Λ := Λ) (u := fun w => term Λ θ p t (w + δ))
    (v := fun w => Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w)
    (hc.comp (continuous_id.add continuous_const)) (by fun_prop) t' fun w hw => ?_) w
  have hw' : w + δ + t ∉ Λ.lattice := by
    intro hm
    apply hw
    have := sub_mem hm w654578
    rwa [show w + δ + t - (t + δ - t') = w + t' by ring] at this
  rw [w510315 hθ hw', w510315 hθ hw]
  obtain ⟨s, hs⟩ := hθ.period _ hδ
  have hP : Λ.weierstrassP (w + δ + t) = Λ.weierstrassP (w + t') := by
    rw [show w + δ + t = w + t' + ((⟨t + δ - t', w654578⟩ : Λ.lattice) : ℂ) by simp; ring,
      Λ.weierstrassP_add_coe]
  have w344415 : ((s : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  rw [hP, show (p : ℂ) * (w + δ) = p * w + p * δ by ring, hs, mul_pow, mul_pow, w344415,
    ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem w901379 {t : ℂ} (hθ : v907411 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    w884518 Λ η (p ^ 2) (term Λ θ p t) := by
  refine ⟨w264070 hθ hp ht, fun ω hω z => ?_⟩
  have w974538 : (p : ℂ) * ω ∈ Λ.lattice := by
    simpa [zsmul_eq_mul] using Submodule.smul_mem Λ.lattice (p : ℤ) hω
  rw [w891065 hθ hp ht ht w974538 (by simpa using hω) z]
  have hη : η (p * ω) = p * η ω := by
    rw [show (p : ℂ) * ω = (p : ℝ) • ω by simp [Complex.real_smul], map_smul, Complex.real_smul]
    simp
  rw [hη]
  push_cast
  ring_nf

def w905217 (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) [NeZero p] (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * (term Λ θ p (w030968 Λ (m 0)) (z 0) * term Λ θ p (w030968 Λ (m 1)) (z 1))

variable [NeZero p]

theorem w778174 (hθ : v907411 Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    w905217 Λ θ p c ∈ v124024 Λ η (p ^ 2) := by
  have e : w905217 Λ θ p c = ∑ m, c m • fun z : Fin 2 → ℂ =>
      term Λ θ p (w030968 Λ (m 0)) (z 0) * term Λ θ p (w030968 Λ (m 1)) (z 1) := by
    funext z; simp [w905217, Finset.sum_apply]
  have hp := NeZero.ne p
  rw [e]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, _, w901379 hθ hp (w322139 hp _),
      w901379 hθ hp (w322139 hp _), rfl⟩)

theorem w506508 (hθ : v907411 Λ η θ) {g g' : Fin 2 → ZMod p} (h : g ≠ g') :
    term Λ θ p (w030968 Λ g) (-w030968 Λ g') = 0 := by
  refine w557576 hθ ?_ fun hm => h (w791080 (Λ := Λ) ?_)
  · simpa [mul_neg] using neg_mem (w322139 (Λ := Λ) (NeZero.ne p) g')
  · rwa [neg_add_eq_sub] at hm

theorem w602925 (hθ : v907411 Λ η θ) (g : Fin 2 → ZMod p) :
    term Λ θ p (w030968 Λ g) (-w030968 Λ g) ≠ 0 :=
  w883215 hθ (NeZero.ne p) (w322139 (NeZero.ne p) g)
    (by rw [neg_add_cancel]; exact zero_mem _)

theorem w008203 (hθ : v907411 Λ η θ) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : c ≠ 0) :
    w905217 Λ θ p c ≠ 0 := by
  obtain ⟨m', hm'⟩ := Function.ne_iff.1 hc
  intro hf
  have w107972 : w905217 Λ θ p c ![-w030968 Λ (m' 0), -w030968 Λ (m' 1)] =
      c m' * (term Λ θ p (w030968 Λ (m' 0)) (-w030968 Λ (m' 0)) *
        term Λ θ p (w030968 Λ (m' 1)) (-w030968 Λ (m' 1))) := by
    rw [w905217, Finset.sum_eq_single m']
    · rfl
    · intro m _ hm
      have : m 0 ≠ m' 0 ∨ m 1 ≠ m' 1 := by
        by_contra hcon
        push Not at hcon
        apply hm
        funext i
        fin_cases i
        exacts [hcon.1, hcon.2]
      rcases this with h | h
      · simp [w506508 hθ h]
      · simp [w506508 hθ h]
    · simp
  rw [hf] at w107972
  exact mul_ne_zero hm' (mul_ne_zero (w602925 hθ _) (w602925 hθ _)) w107972.symm

theorem w190545 (hθ : v907411 Λ η θ) {A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))}
    {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hA : ∀ a ∈ A, ∀ m, c (m + a) = c m) :
    w111129 (v610481 Λ A) (w905217 Λ θ p c) := by
  rintro γ ⟨a, ha, hγ⟩
  have hp := NeZero.ne p
  have w216931 : ∀ i, (p : ℂ) * γ i ∈ Λ.lattice := fun i => by
    have := add_mem (Submodule.smul_mem Λ.lattice (p : ℤ) (hγ i)) (w322139 hp (a i))
    simpa [zsmul_eq_mul, mul_sub] using this
  have hshift : ∀ i g w, term Λ θ p (w030968 Λ g) (w + γ i) =
      Complex.exp (η (p * γ i) * (2 * (p * w) + p * γ i)) * term Λ θ p (w030968 Λ (g + a i)) w := by
    intro i g w
    refine w891065 hθ hp (w322139 hp _) (w322139 hp _) (w216931 i) ?_ w
    have := add_mem (hγ i) (w315000 (Λ := Λ) g (a i))
    convert this using 1
    ring
  refine ⟨fun z => Complex.exp (η (p * γ 0) * (2 * (p * z 0) + p * γ 0)) *
    Complex.exp (η (p * γ 1) * (2 * (p * z 1) + p * γ 1)), ?_, fun z => ⟨mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _), ?_⟩⟩
  · show AnalyticOnNhd ℂ _ Set.univ
    intro x _
    have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun z : Fin 2 → ℂ => z i) x := fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt x
    have he : ∀ i : Fin 2, AnalyticAt ℂ
        (fun z : Fin 2 → ℂ => Complex.exp (η (p * γ i) * (2 * (p * z i) + p * γ i))) x := fun i =>
      (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.mul (hc i))).add analyticAt_const)).cexp
    exact (he 0).mul (he 1)
  · set φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun m =>
      term Λ θ p (w030968 Λ (m 0)) (z 0) * term Λ θ p (w030968 Λ (m 1)) (z 1) with hφ
    have hsum : ∑ m, c m * φ (m + a) = ∑ m, c m * φ m := by
      calc _ = ∑ m, c (m + a) * φ (m + a) := Finset.sum_congr rfl fun m _ => by rw [hA a ha m]
        _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun m => c m * φ m)
    have e : w905217 Λ θ p c z = ∑ m, c m * φ m := rfl
    rw [e, ← hsum, Finset.mul_sum, w905217]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Pi.add_apply, Pi.add_apply, hshift 0 (m 0), hshift 1 (m 1), hφ]
    show _ = _ * (c m * (term Λ θ p (w030968 Λ (m 0 + a 0)) (z 0) *
      term Λ θ p (w030968 Λ (m 1 + a 1)) (z 1)))
    ring

theorem w486205 (hθ : v907411 Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) {z : Fin 2 → ℂ}
    (hz : ∀ i (g : Fin 2 → ZMod p), z i + w030968 Λ g ∉ Λ.lattice) :
    w905217 Λ θ p c z = w233411 Λ c z * (θ (p * z 0) ^ 2 * θ (p * z 1) ^ 2) := by
  rw [w905217, w233411, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w510315 hθ (hz 0 _), w510315 hθ (hz 1 _), Fin.prod_univ_two]
  ring

theorem w368550 (hθ : v907411 Λ η θ) (hodd : p % 2 = 1) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {T : ℕ} (w560890 : ∀ v, ∀ k < T, w919860 Λ c v k = 0) (v : Fin 2 → ℂ) (k : ℕ) (hk : k < T) :
    iteratedDeriv k (fun t : ℂ => w905217 Λ θ p c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0 := by
  set h₀ : Fin 2 → ℂ := ![Λ.ω₁ / 2, Λ.ω₂ / 2] with hh₀
  have w586325 : ∀ i, AnalyticAt ℂ (fun t : ℂ => (h₀ + t • v) i) 0 := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hnot : ∀ i (g : Fin 2 → ZMod p), (h₀ + (0 : ℂ) • v) i + w030968 Λ g ∉ Λ.lattice := by
    intro i g
    simpa [hh₀] using w886269 (Λ := Λ) hodd g i
  have w752278 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i (g : Fin 2 → ZMod p),
      (h₀ + t • v) i + w030968 Λ g ∉ Λ.lattice := by
    simp only [eventually_all]
    intro i g
    have hc : Continuous fun t : ℂ => (h₀ + t • v) i + w030968 Λ g := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact hc.continuousAt.preimage_mem_nhds (Λ.isClosed_lattice.isOpen_compl.mem_nhds (hnot i g))
  set S : ℂ → ℂ := fun t => w233411 Λ c (h₀ + t • v) with w457018
  set Θ : ℂ → ℂ := fun t => θ (p * (h₀ + t • v) 0) ^ 2 * θ (p * (h₀ + t • v) 1) ^ 2 with w407176
  have heq : (fun t : ℂ => w905217 Λ θ p c (h₀ + t • v)) =ᶠ[𝓝 0] S * Θ := by
    filter_upwards [w752278] with t ht
    exact w486205 hθ c ht
  have hP : ∀ i (g : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun t : ℂ => Λ.weierstrassP ((h₀ + t • v) i + w030968 Λ g)) 0 := fun i g =>
    (Λ.analyticOnNhd_weierstrassP _ (hnot i g)).comp (f := fun t : ℂ => (h₀ + t • v) i + w030968 Λ g)
      ((w586325 i).add analyticAt_const)
  have hS : AnalyticAt ℂ S 0 :=
    Finset.analyticAt_fun_sum _ fun m _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hP i (m i))
  have hT : ∀ i, AnalyticAt ℂ (fun t : ℂ => θ (p * (h₀ + t • v) i)) 0 := fun i =>
    (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul (w586325 i))
  have hΘ : AnalyticAt ℂ Θ 0 := ((hT 0).pow 2).mul ((hT 1).pow 2)
  have w472461 : (T : ℕ∞) ≤ analyticOrderAt S 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hS).2 fun i hi => w560890 v i hi
  have w955860 : (T : ℕ∞) ≤ analyticOrderAt (S * Θ) 0 := by
    rw [analyticOrderAt_mul hS hΘ]
    exact w472461.trans le_self_add
  rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hS.mul hΘ)).1 w955860 k hk

end w387988.w875162.w395737

namespace w387988.w875162
open w395737

theorem w301278 : w395737 := by
  intro Λ η θ hθ p _ A c T hp hc hA w560890
  have hodd : p % 2 = 1 := Nat.odd_iff.1 ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  exact ⟨w905217 Λ θ p c, w778174 hθ c, w008203 hθ hc, w190545 hθ hA,
    fun v k hk => w368550 hθ hodd w560890 v k hk⟩

end w387988.w875162
