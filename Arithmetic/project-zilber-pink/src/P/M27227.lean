import P.M35759
import P.M19784
import P.M21610

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.v715206
open Filter Topology MvPolynomial
open Polynomial (monomial)
variable {Y κ : Type} {N : ℕ}

theorem v434556 (A : w287287 Y N) {a p} (hp : p ∈ A.O a) {u v : (Fin N → ℂ) → ℝ} (hu : ContinuousAt u p) (w573381 : ContinuousAt v p)
    (h : ∀ q ∈ A.O a ∩ A.G a, u q ≤ v q) : u p ≤ v p := ContinuousWithinAt.closure_le
  ((A.top a).2.1.inter_closure ⟨hp, (A.top a).2.2.2.1 hp⟩) hu.continuousWithinAt w573381.continuousWithinAt h

theorem v081207 (A : w287287 Y N) {l f : ℂ} {t : Fin A.r → ℂ} {s : ℝ} {j : ℕ} (w702372 : l ≠ 0) :
    ‖l ^ j * f‖ ≤ s * ‖fun i => l ^ 1 * t i‖ ^ j ↔ ‖f‖ ≤ s * ‖t‖ ^ j := by
  rw [pow_one, show (fun i => l * t i) = l • t from rfl, norm_smul, mul_pow, mul_left_comm, norm_mul, norm_pow,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 w702372) j)]

theorem w930614 (w142267 : w810138.w456837) : w801769 := fun Y N A => by
  have := A.fin
  have := Fintype.ofFinite A.ι
  choose! F f1 f2 _ using A.ext
  obtain ⟨ε, ε0, lo⟩ := A.low
  obtain ⟨w, hw⟩ : ∃ w : A.ι → (Fin N → ℂ) → ℝ, ∀ a p, w a p = ‖fun i => F a 1 (A.t i) p‖ := ⟨_, fun _ _ => rfl⟩
  have w127315 : ∀ a, ∀ p ∈ A.O a, ContinuousAt (w a) p := fun a p hp => funext (hw a) ▸
    (continuousAt_pi.2 fun i => (f1 a 1 _ (A.one.2 i) p hp).continuousAt).norm
  have w168957 := fun a => continuousOn_of_forall_continuousAt (w127315 a)
  have w814908 : ∀ a, ∀ p ∈ A.O a ∩ A.G a, w a p = ‖fun i => A.l a p ^ 1 * A.t i (A.π a p)‖ := fun a p hp =>
    (hw a p).trans (congrArg _ (funext fun i => f2 a 1 _ (A.one.2 i) p hp))
  have w484959 : ∀ a, IsCompact (A.K a ∩ w a ⁻¹' Set.Ici ε) := fun a => (A.top a).1.of_isClosed_subset
    (((w168957 a).mono (A.top a).2.2.1).preimage_isClosed_of_isClosed (A.top a).1.isClosed isClosed_Ici) Set.inter_subset_left
  have w807418 : ∀ j, ∀ f ∈ A.R j, ∀ s, (∀ a, ∀ p ∈ A.K a ∩ w a ⁻¹' Set.Ici ε, ‖F a j f p‖ ≤ s * w a p ^ j) →
      ∀ x, ‖f x‖ ≤ s * ‖fun i => A.t i x‖ ^ j := fun j f hf s h x => by
    obtain ⟨a, p, hp, μ, w310890, e⟩ := A.w511153 x
    have m : p ∈ A.O a ∩ A.G a := ⟨(A.top a).2.2.1 hp.1, hp.2⟩
    have := h a p ⟨hp.1, (lo a p hp).trans_eq (by rw [w814908 a p m, pow_one, ← norm_smul]; rfl)⟩
    rw [f2 a j f hf p m, w814908 a p m, v081207 A ((A.top a).2.2.2.2 p hp.2)] at this
    rwa [e j f hf, funext fun i => e 1 _ (A.one.2 i), v081207 A w310890]
  have w236842 : ∀ j, ∀ f ∈ A.R j, ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * ‖fun i => A.t i x‖ ^ j := fun j f hf => by
    choose B hB using fun a => (A.top a).1.exists_bound_of_continuousOn ((f1 a j f hf).continuousOn.mono (A.top a).2.2.1)
    refine ⟨‖B‖ / ε ^ j, w807418 j f hf _ fun a p hp => ((hB a p hp.1).trans ((le_abs_self _).trans
      (norm_le_pi_norm B a))).trans ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ε0 j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ε0.le hp.2 j) (norm_nonneg _)
  choose C E e1 e2 w694113 using fun a => w142267 N (A.O a ∩ w a ⁻¹' Set.Ioi 0) _ (w a)
    ((w168957 a).isOpen_inter_preimage (A.top a).2.1 isOpen_Ioi) (w484959 a)
    (fun p hp => ⟨(A.top a).2.2.1 hp.1, ε0.trans_le hp.2⟩) ((w168957 a).mono Set.inter_subset_left) fun _ h => h.2
  refine ⟨∑ a, C a, fun j => ?_⟩
  have un : ∀ a, ∀ p ∈ A.O a, ∀ f ∈ A.R j, ∀ G : (Fin N → ℂ) → ℂ, ContinuousAt G p →
      (∀ q ∈ A.O a ∩ A.G a, A.l a q ^ j * f (A.π a q) = G q) → F a j f p = G p := fun a p hp f hf G c h =>
    sub_eq_zero.1 (norm_le_zero_iff.1 (v434556 A hp ((f1 a j f hf p hp).continuousAt.sub c).norm continuousAt_const
      fun q hq => by rw [Pi.sub_apply, f2 a j f hf q hq, h q hq, sub_self, norm_zero]))
  let L : A.R j →ₗ[ℂ] (Σ a, E a j) → ℂ :=
    { toFun f p := F p.1 j f p.2
      map_add' f g := funext fun ⟨a, p, hp⟩ => un a p (e1 a j hp).1 _ (f + g).2 (F a j f + F a j g)
        ((f1 a j f f.2 p (e1 a j hp).1).add (f1 a j g g.2 p (e1 a j hp).1)).continuousAt fun q hq => by
          rw [Pi.add_apply, f2 a j f f.2 q hq, f2 a j g g.2 q hq, ← mul_add]; rfl
      map_smul' c f := funext fun ⟨a, p, hp⟩ => un a p (e1 a j hp).1 _ (c • f).2 (fun q => c * F a j f q)
        (continuousAt_const.mul (f1 a j f f.2 p (e1 a j hp).1).continuousAt) fun q hq => by
          rw [f2 a j f f.2 q hq, mul_left_comm]; rfl }
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun f h => Subtype.ext (funext fun x => by
    obtain ⟨B, hB⟩ := w236842 j f f.2
    have : ∀ (n : ℕ) x, ‖f.1 x‖ ≤ B * (1 / 2) ^ n * ‖fun i => A.t i x‖ ^ j := fun n => n.rec (by simpa using hB)
      fun n ih => w807418 j f f.2 _ fun a p hp => (w694113 a j _ _ ((f1 a j f f.2).differentiableOn.mono Set.inter_subset_left)
        (fun p hp => congrFun h ⟨a, p, hp⟩) (fun p hp => v434556 A hp.1 (f1 a j f f.2 p hp.1).continuousAt.norm
          (continuousAt_const.mul ((w127315 a p hp.1).pow j)) fun q hq => by
            rw [f2 a j f f.2 q hq, Pi.mul_apply, Pi.pow_apply, w814908 a q hq, v081207 A ((A.top a).2.2.2.2 q hq.2)]
            exact ih _) p hp).trans_eq (by rw [pow_succ]; ring)
    simpa using ge_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul
      B).mul_const _) (this · x))
  refine ⟨.of_injective L inj, (L.finrank_le_finrank_of_injective inj).trans ?_, w236842 j⟩
  rw [Module.finrank_pi, Fintype.card_sigma, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => (Fintype.card_coe _).trans_le (e2 a j)

variable (A : w013798 Y N)
def ring : Subalgebra ℂ (Polynomial (Y → ℂ)) where
  carrier := {p | ∀ j, p.coeff j ∈ A.R j}
  add_mem' {p q} a b j := p.coeff_add q j ▸ add_mem (a j) (b j)
  mul_mem' {p q} a b j := p.coeff_mul q j ▸ sum_mem fun c h =>
    Finset.HasAntidiagonal.mem_antidiagonal.1 h ▸ (((A.mul c.1 c.2).2 _ (a _)).1 _ (b _)).1
  algebraMap_mem' c j := by
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C, Algebra.algebraMap_eq_smul_one]
    split_ifs with h
    exacts [h ▸ Submodule.smul_mem _ _ A.one.1, zero_mem _]

instance : IsDomain (ring A) :=
  have := A.ne
  have : NoZeroDivisors (ring A) := ⟨fun {p q} h => ((((A.mul _ _).2 _ (p.2 _)).1 _ (q.2 _)).2
    ((p.1.coeff_mul_degree_add_degree q.1).symm.trans (by rw [show p.1 * q.1 = 0 from Subtype.ext_iff.1 h]; rfl))).imp
      (fun h => Subtype.ext (Polynomial.leadingCoeff_eq_zero.1 h)) fun h =>
        Subtype.ext (Polynomial.leadingCoeff_eq_zero.1 h)⟩
  NoZeroDivisors.to_isDomain _

variable {A}
def w097175 {j f} (h : f ∈ A.R j) : ring A := ⟨monomial j f, fun k => by
  rw [Polynomial.coeff_monomial]
  split_ifs with e
  exacts [e ▸ h, zero_mem _]⟩

theorem v027533 {j f} (h : f ∈ A.R j) (n : ℕ) : f ^ n ∈ A.R (j * n) :=
  n.rec A.one.1 fun n ih => pow_succ f n ▸ (((A.mul _ _).2 _ ih).1 _ h).1

theorem w108912 (x) : ∃ i, A.t i x ≠ 0 := by
  obtain ⟨ε, ε0, lo⟩ := A.low
  obtain ⟨a, p, hp, μ, w310890, e⟩ := A.w511153 x
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (right_ne_zero_of_mul (ε0.trans_le (lo a p hp)).ne'))
  exact ⟨i, (e 1 _ (A.one.2 i)).trans_ne (mul_ne_zero (pow_ne_zero _ w310890) hi)⟩

theorem v346388 {b : κ → ℕ} {u : κ → Y → ℂ} (h : ∀ k, u k ∈ A.R (b k)) (P : MvPolynomial κ ℂ) :
    aeval (fun k => w097175 (h k)) P = 0 ↔ ∀ (s : ℂ) x, aeval (fun k => s ^ b k * u k x) P = 0 := by
  have : ∀ (s : ℂ) x, aeval (fun k => s ^ b k * u k x) P =
      ((aeval (fun k => w097175 (h k)) P).1.map (Pi.evalRingHom _ x)).eval s := fun s x => by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, a, b, Subalgebra.coe_add, Polynomial.map_add, Polynomial.eval_add]
    | mul_X p k a =>
      simp only [map_mul, a, Subalgebra.coe_mul, Polynomial.map_mul, Polynomial.eval_mul, aeval_X]
      simp [w097175, mul_comm]
  simp only [this]
  exact ⟨fun e s x => by simp [e], fun e => Subtype.ext (Polynomial.ext fun j => funext fun x =>
    (Polynomial.coeff_map (Pi.evalRingHom (fun _ => ℂ) x) j).symm.trans
      (congrArg (Polynomial.coeff · j) (Polynomial.zero_of_eval_zero _ (e · x))))⟩

variable (A) in
theorem w361913 (d : w801769) : ∃ C : ℕ, ∀ (m e L : ℕ) (ι : Type) [Fintype ι] (q : Fin m → ring A) (g : ι → ring A),
    (∀ i, (q i).1.natDegree ≤ e) → (∀ i, (g i).1.natDegree ≤ L) →
    (∀ c : ι → MvPolynomial (Fin m) ℂ, ∑ i, aeval q (c i) * g i = 0 → ∀ i, c i = 0) →
      Fintype.card ι * (L + 1) ^ m ≤ C * (m * e + 1) ^ (N + 1) * (L + 1) ^ (N + 1) := by
  obtain ⟨C, H⟩ := d Y N A.tow287287
  refine ⟨C, fun m e L ι _ q g hq hg h => ?_⟩
  have := fun j => (H j).1
  obtain ⟨n, hn⟩ : ∃ n, n = (m * e + 1) * (L + 1) := ⟨_, rfl⟩
  let μ := fun α : Fin m → Fin (L + 1) => Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)
  let v := fun p : ι × (Fin m → Fin (L + 1)) => aeval q (MvPolynomial.monomial (μ p.2) (1 : ℂ)) * g p.1
  have w269440 : ∀ p, (v p).1.natDegree < n := fun p => by
    simp only [v, aeval_monomial, map_one, one_mul, Finsupp.prod_pow, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow]
    refine (Polynomial.natDegree_mul_le.trans (add_le_add ((Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (L * e) fun i _ => Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul (p.2 i).is_le (hq i)))) (hg p.1))).trans_lt ?_
    rw [hn, Finset.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le (m * e)]
  have := LinearIndependent.fintype_card_le_finrank (R := ℂ)
    (b := fun p (j : Fin n) => (⟨(v p).1.coeff j, (v p).2 j⟩ : A.R j)) (Fintype.linearIndependent_iff.2 fun c e p => by
      have := h (fun i => ∑ α, c (i, α) • MvPolynomial.monomial (μ α) 1) (by
        simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
        rw [← Fintype.sum_prod_type (f := fun p => c p • v p)]
        refine Subtype.ext (Polynomial.ext fun j => ?_)
        simp only [AddSubmonoidClass.coe_finsetSum, Polynomial.finsetSum_coeff, Subalgebra.coe_smul, Polynomial.coeff_smul]
        obtain l | l := lt_or_ge j n
        · simpa using congrArg Subtype.val (congrFun e ⟨j, l⟩)
        · simp [fun p => Polynomial.coeff_eq_zero_of_natDegree_lt ((w269440 p).trans_le l)]) p.1
      exact Fintype.linearIndependent_iff.1 ((basisMonomials _ ℂ).linearIndependent.comp μ fun α β e =>
        funext fun i => Fin.ext (DFunLike.congr_fun e i)) (fun α => c (p.1, α)) this p.2)
  rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Module.finrank_pi_fintype] at this
  rw [mul_assoc, ← mul_pow, ← hn, pow_succ', mul_left_comm]
  exact this.trans ((Finset.sum_le_card_nsmul _ _ _ fun (j : Fin n) _ => (H j).2.1.trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left j.2 N))).trans_eq (by simp))

theorem v460242 [Fintype κ] {g : κ → (Fin N → ℂ) → ℂ} (h : ∀ k, DifferentiableAt ℂ (g k) 0) (s : ℂ) (b : κ → ℕ) (v k) :
    fderiv ℂ (fun (w : Fin (N + 1) → ℂ) k => (s * (1 + w 0)) ^ b k * g k (Fin.tail w)) 0 v k =
      s ^ b k * (b k * v 0 * g k 0 + fderiv ℂ (g k) 0 (Fin.tail v)) := by
  rw [(hasFDerivAt_pi.2 fun k => ((((hasFDerivAt_apply 0 0).const_add 1).const_mul s).pow (b k)).fun_mul
    (HasFDerivAt.comp (f := Fin.tail) 0 (h k).hasFDerivAt (hasFDerivAt_pi.2 fun i => hasFDerivAt_apply i.succ 0)) :
      HasFDerivAt (fun (w : Fin (N + 1) → ℂ) k => (s * (1 + w 0)) ^ b k * g k (Fin.tail w)) _ 0).fderiv]
  change (s * (1 + 0)) ^ b k * fderiv ℂ (g k) 0 (Fin.tail v) + g k 0 * ((b k • (s * (1 + 0)) ^ (b k - 1)) * (s * v 0)) = _
  cases b k <;> simp [pow_succ] <;> ring

theorem w126790 [Fintype κ] {j x} {f : κ → Y → ℂ} (h : ∀ k, f k ∈ A.R j) : w566318 (A.φ x) f ↔
    ∀ a v, (∀ k, a * f k x + fderiv ℂ (fun v => f k (A.φ x v)) 0 v = 0) → a = 0 ∧ v = 0 := by
  have := v460242 (fun k => ((A.loc x).2 j _ (h k)).differentiableAt) 1 fun _ => 1
  simp only [one_mul, pow_one, Nat.cast_one, (A.loc x).1] at this
  simp only [w566318, injective_iff_map_eq_zero, funext_iff (g := (0 : κ → ℂ)), this, Pi.zero_apply]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

theorem v142819 [Fintype κ] {b : κ → ℕ} {u : κ → Y → ℂ} (h : ∀ k, u k ∈ A.R (b k)) (s : ℂ) (c : κ → ℕ) (x) : ∃ r > 0,
    DifferentiableOn ℂ (fun (w : Fin (N + 1) → ℂ) k => (s * (1 + w 0)) ^ c k * u k (A.φ x (Fin.tail w)))
      (Metric.ball 0 r) :=
  have p := analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Fin (N + 1) → ℂ)))
  (analyticAt_pi_iff.2 fun k => ((analyticAt_const.mul (analyticAt_const.add (p 0))).pow (c k)).mul
    (((A.loc x).2 _ _ (h k)).comp_of_eq (analyticAt_pi_iff.2 fun i : Fin N => p i.succ) rfl)
      ).exists_ball_analyticOnNhd.imp fun _ h => ⟨h.1, h.2.differentiableOn⟩

theorem w361761 (fl : w810138.w666576) (d : w801769) [Fintype κ] {b : κ → ℕ} {u : κ → Y → ℂ} {c : κ} {j : ℕ} {κ' : Type} [Fintype κ']
    {i : κ' → κ} (h : ∀ k, u k ∈ A.R (b k)) (hc : u c ∈ A.J (b c)) (c0 : 0 < b c) (w271445 : 0 < j) (hj : ∀ k, b (i k) = j)
    {C : ℝ} (hC : ∀ x, ‖fun k => A.t k x‖ ^ j ≤ C * ‖fun k => u (i k) x‖) (im : ∀ x, u c x ≠ 0 → w566318 (A.φ x) (u ∘ i))
    {z : κ → ℂ} (hz : ∀ P : MvPolynomial κ ℂ, aeval (fun k => w097175 (h k)) P = 0 → aeval z P = 0) (z0 : z c ≠ 0) :
    ∃ (s : ℂ) (x : Y), z = fun k => s ^ b k * u k x := by
  refine fl κ (RingHom.ker (aeval fun k => w097175 (h k) : _ →ₐ[ℂ] _)) (X c) (N + 1) {z | ∃ s x, z = fun k => s ^ b k * u k x}
    (RingHom.ker_isPrime _) (Ideal.ext fun P => ((v346388 h P).trans ⟨fun e _ ⟨s, x, a⟩ => a ▸ e s x,
      fun e s x => e _ ⟨s, x, rfl⟩⟩).symm) (fun q => ?_) (fun z m z0 => ?_) ?_ z hz (by rwa [eval_X])
  · obtain ⟨B, H⟩ := w361913 A d
    by_contra! n
    obtain ⟨e, he⟩ := (Set.finite_range fun k => (aeval (fun k => w097175 (h k)) (q k)).1.natDegree).bddAbove
    have := H _ e (B * ((N + 1 + 1) * e + 1) ^ (N + 1)) Unit _ (fun _ => 1) (fun k => he ⟨k, rfl⟩) (fun _ => by simp)
      fun c e _ => by_contra fun c0 => n _ c0 (by rw [RingHom.mem_ker, comp_aeval_apply]; simpa using e)
    rw [Fintype.card_unit, one_mul, pow_succ' _ (N + 1)] at this
    exact (Nat.le_of_mul_le_mul_right this (by positivity)).not_gt (Nat.lt_succ_self _)
  · have := A.fin
    choose U u1 w780697 w991243 using fun a k => A.ext a _ _ (h k)
    obtain ⟨ε, ε0, lo⟩ := A.low
    obtain ⟨ρ, w288486, hρ⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ |C| * (‖z‖ + 1) ≤ ρ * ε ^ j :=
      ⟨_, le_max_left _ _, (div_le_iff₀ (pow_pos ε0 j)).1 (le_max_right _ _)⟩
    obtain ⟨a, ⟨s, p⟩, hp, e⟩ := Set.mem_iUnion.1 (closure_minimal (t := ⋃ a, (fun q k => q.1 ^ b k * U a k q.2) ''
      (Metric.closedBall (0 : ℂ) ρ ×ˢ A.K a)) (by
        rintro _ ⟨w617143, s, x, rfl⟩
        obtain ⟨a, p, hp, μ, w310890, e⟩ := A.w511153 x
        have w702372 := (A.top a).2.2.2.2 p hp.2
        have k : ∀ k, s ^ b k * u k x = (s * μ) ^ b k * u k (A.π a p) := fun k => by rw [e _ _ (h k), mul_pow, mul_assoc]
        refine Set.mem_iUnion.2 ⟨a, (s * μ / A.l a p, p), ⟨mem_closedBall_zero_iff.2 (le_of_not_gt fun g => ?_), hp.1⟩,
          funext fun k' => by
            beta_reduce
            rw [k, w780697 a k' p ⟨(A.top a).2.2.1 hp.1, hp.2⟩, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ w702372]⟩
        refine (hρ.trans_lt ((mul_lt_mul_of_pos_right g (pow_pos ε0 j)).trans_le (mul_le_mul (le_self_pow₀
          (w288486.trans g.le) w271445.ne') (pow_le_pow_left₀ ε0.le (lo a p hp) j) (by positivity) (by positivity)))).not_ge ?_
        rw [← mul_pow, ← mul_assoc, ← norm_mul, div_mul_cancel₀ _ w702372, mul_pow]
        refine (mul_le_mul_of_nonneg_left (hC _) (by positivity)).trans ?_
        rw [mul_left_comm, ← norm_pow, ← norm_smul]
        exact mul_le_mul (le_abs_self C) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k' => le_trans (le_of_eq (by
          rw [k, hj]; rfl)) ((norm_le_pi_norm _ (i k')).trans (norm_lt_of_mem_ball w617143).le)) (norm_nonneg _) (abs_nonneg C))
      (isClosed_iUnion_of_finite fun a => (((isCompact_closedBall _ _).prod (A.top a).1).image_of_continuousOn
        (continuousOn_pi.2 fun k => (continuousOn_fst.pow _).mul ((u1 a k).continuousOn.comp continuousOn_snd
          fun _ h => (A.top a).2.2.1 h.2))).isClosed) (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, m⟩))
    have o := (A.top a).2.2.1 hp.2
    rw [eval_X, ← e] at z0
    exact ⟨s * A.l a p, A.π a p, e.symm.trans (funext fun k => by
      beta_reduce
      rw [w780697 a k p ⟨o, by_contra fun n => right_ne_zero_of_mul z0 (w991243 a c hc p ⟨o, n⟩)⟩, mul_pow, mul_assoc])⟩
  · rintro _ ⟨s, x, rfl⟩ z0
    rw [eval_X, mul_ne_zero_iff, pow_ne_zero_iff c0.ne'] at z0
    obtain ⟨r, w575353, hr⟩ := v142819 h s b x
    refine ⟨_, r, w575353, funext fun k => ?_, hr, (injective_iff_map_eq_zero _).2 fun v e => ?_, fun w _ => ⟨_, _, rfl⟩⟩
    · rw [Pi.zero_apply, add_zero, mul_one, show Fin.tail (0 : Fin (N + 1) → ℂ) = 0 from rfl, (A.loc x).1]
    obtain ⟨a1, a2⟩ := (w126790 fun k => hj k ▸ h (i k)).1 (im x z0.2) (j * v 0) (Fin.tail v) fun k => by
      have := (v460242 (fun k => ((A.loc x).2 _ _ (h k)).differentiableAt) s b v (i k)).symm.trans (congrFun e _)
      rw [hj, (A.loc x).1] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ z0.1)
    exact funext (Fin.cases ((mul_eq_zero.1 a1).resolve_left (Nat.cast_ne_zero.2 w271445.ne')) (congrFun a2))

end w581521.w964983.v715206
