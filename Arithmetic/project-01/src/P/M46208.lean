import P.M13943

set_option autoImplicit false
noncomputable section
namespace w957154.w634563.v659306
open MvPolynomial MeasureTheory Filter Topology Set w957154.A
variable {ι : Type}

theorem w569478 {p : Ideal (v921748 ι)} {x : ι → ℂ} : x ∈ w142202 p ↔ ∀ g ∈ p, eval x g = 0 := Iff.rfl

theorem w131407 [Finite ι] {p : Ideal (v921748 ι)} (hp : p.IsPrime) (g : v921748 ι) (h : ∀ x ∈ w142202 p, eval x g = 0) : g ∈ p := by
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) p]
  exact h

theorem v469795 {p : Ideal (v921748 ι)} (hp : p.IsPrime) : (gen p).HasBasis (· ∉ p) fun g => {x ∈ w142202 p | eval x g ≠ 0} :=
  hasBasis_biInf_principal' (fun a ha b hb => ⟨a * b, fun h => (hp.mem_or_mem h).elim ha hb,
    fun _ h => ⟨h.1, fun e => h.2 (by rw [map_mul, e, zero_mul])⟩, fun _ h => ⟨h.1, fun e => h.2 (by rw [map_mul, e, mul_zero])⟩⟩)
    ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top⟩

theorem w581994 {κ : Type} [Fintype κ] [DecidableEq κ] {T : Set (κ → ℂ)} (h : ∀ v : κ → ℂ, (∀ y ∈ T, ∑ i, v i * y i = 0) → v = 0) :
    ∃ y : κ → κ → ℂ, (∀ i, y i ∈ T) ∧ (Matrix.of y).det ≠ 0 := by
  have sp : Submodule.span ℂ T = ⊤ := by
    by_contra n
    obtain ⟨φ, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e : ∀ x, φ x = ∑ i, (φ fun j => if i = j then 1 else 0) * x i := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have := h _ fun y hy => (e y).symm.trans (k (Submodule.subset_span hy))
    exact n (LinearMap.ext fun x => (e x).trans (Finset.sum_eq_zero fun i _ => by rw [congrFun this i, Pi.zero_apply, zero_mul]))
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ T
  let B : Module.Basis b ℂ (κ → ℂ) := Module.Basis.mk li (by rw [Subtype.range_coe, e, sp])
  let σ := (Pi.basisFun ℂ κ).indexEquiv B
  exact ⟨fun i => σ i, fun i => hb (σ i).2,
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp σ σ.injective))).ne_zero⟩

theorem w201548 (τ : v298013) (x : ι → ℂ) (g : v921748 ι) : eval (τ ∘ x) (map (τ : ℂ →+* ℂ) g) = τ (eval x g) :=
  (MvPolynomial.map_eval (τ : ℂ →+* ℂ) x g).symm

theorem w199232 {κ : Type} (s : κ → v921748 ι) (τ : v298013) (x : ι → ℂ) : ev (w731930 τ s) (τ ∘ x) = τ ∘ ev s x := by
  funext k
  simp only [ev, w731930, Function.comp_apply, w201548]

theorem w773677 (τ : v298013) (p : Ideal (v921748 ι)) : w142202 (w317241 τ p) = (τ ∘ ·) '' w142202 p := by
  have k : ∀ x, τ ∘ x ∈ w142202 (w317241 τ p) ↔ x ∈ w142202 p := fun x => by
    refine Ideal.map_le_iff_le_comap.trans (forall₂_congr fun g _ => ?_)
    change eval (τ ∘ x) (map (τ : ℂ →+* ℂ) g) = 0 ↔ eval x g = 0
    rw [w201548, map_eq_zero]
  ext x
  refine ⟨fun h => ?_, fun ⟨y, hy, e⟩ => e ▸ (k y).2 hy⟩
  have e : τ ∘ τ.symm ∘ x = x := funext fun i => τ.apply_symm_apply _
  exact ⟨τ.symm ∘ x, (k _).1 (e.symm ▸ h), e⟩

theorem w351629 {κ : Type} (s : κ → v921748 ι) : Continuous (ev s) := continuous_pi fun k => MvPolynomial.continuous_eval (s k)

theorem low {a b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) : Real.exp (-t) * max a b ≤ max (Real.exp (-t) * a) b := by
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le_max le_rfl (mul_le_of_le_one_left hb (Real.exp_le_one_iff.2 (by linarith)))

theorem v036057 {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : Real.log (max a b) - Real.log (max (Real.exp (-t) * a) b) ∈ Icc 0 t := by
  rcases (le_max_of_le_left ha : 0 ≤ max a b).eq_or_lt with e | e
  · have a0 : a = 0 := le_antisymm ((le_max_left a b).trans e.ge) ha
    simp [a0, ht]
  · have p := mul_pos (Real.exp_pos (-t)) e
    have l := Real.log_le_log p (low hb ht)
    have u := Real.log_le_log (p.trans_le (low hb ht))
      (max_le_max (mul_le_of_le_one_left ha (Real.exp_le_one_iff.2 (by linarith : -t ≤ 0))) (le_refl b))
    rw [Real.log_mul (Real.exp_pos _).ne' e.ne', Real.log_exp] at l
    constructor <;> linarith

theorem w725250 {Y : Type} [MeasurableSpace Y] {n : ℕ} {a b : Y → Fin n → ℂ} (w845128 : Measurable a) (w841755 : Measurable b) (c : ℝ) :
    Measurable fun y => Real.log (max ‖a y‖ ‖b y‖) - Real.log (max (c * ‖a y‖) ‖b y‖) :=
  (w845128.norm.max w841755.norm).log.sub ((w845128.norm.const_mul c).max w841755.norm).log

theorem w171872 {κ : Type} (v : κ → ℂ) : Measurable fun τ : v298013 => τ ∘ v :=
  Measurable.of_eval fun k => (measurable_pi_apply (v k)).comp (comap_measurable fun (τ : v298013) a => τ a)

theorem w835748 : w261321 := by
  intro ι _ p
  refine ⟨fun hp => ⟨(v469795 hp).neBot_iff.2 fun {g} hg => ?_, w131407 hp, fun S => ⟨(v469795 hp).mem_iff.trans ?_, (v469795 hp).frequently_iff.trans ?_⟩⟩,
    fun ρ β S h => ?_, fun _ => w199232, ⟨?_, fun τ => w773677 τ p⟩, fun ψ => ⟨fun τ z => v036057 (norm_nonneg _) (norm_nonneg _) ψ.t.2,
      fun τ => w725250 (w351629 _).measurable (w351629 _).measurable _, fun x => ?_, fun τ z h => ?_⟩⟩
  · by_contra n
    exact hg (w131407 hp g fun x hx => by_contra fun e => n ⟨x, hx, e⟩)
  · exact exists_congr fun g => and_congr_right fun _ => ⟨fun h x a b => h ⟨a, b⟩, fun h x a => h x a.1 a.2⟩
  · exact forall₂_congr fun g _ => exists_congr fun x => and_comm
  · obtain ⟨y, hy, d⟩ := w581994 (T := ev β '' S) fun v w573381 => h v fun x hx => by
      simpa [ev] using w573381 _ ⟨x, hx, rfl⟩
    choose x hx e using hy
    exact ⟨x, hx, by rwa [funext e]⟩
  · have : w142202 p = ⋂ g ∈ p, {x | eval x g = 0} := Set.ext fun x => by rw [mem_iInter₂]; exact w569478
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (MvPolynomial.continuous_eval g) continuous_const
  · simp only [w043594.at, w199232]
    exact w725250 (w171872 _) (w171872 _) _
  · have e : 0 < max ‖ev (w731930 τ ψ.a) z‖ ‖ev (w731930 τ ψ.b) z‖ := by
      by_contra n
      obtain ⟨a, b⟩ := max_le_iff.1 (not_lt.1 n)
      refine h (funext fun k => ?_)
      cases k with
      | inl k => exact congrFun (norm_le_zero_iff.1 a) k
      | inr k => exact congrFun (norm_le_zero_iff.1 b) k
    have w032096 := (w351629 (w731930 τ ψ.a)).norm
    have w246440 := (w351629 (w731930 τ ψ.b)).norm
    exact ((w032096.max w246440).continuousAt.log e.ne').sub (((continuous_const.mul w032096).max w246440).continuousAt.log
      ((mul_pos (Real.exp_pos _) e).trans_le (low (norm_nonneg _) ψ.t.2)).ne')

end w957154.w634563.v659306
