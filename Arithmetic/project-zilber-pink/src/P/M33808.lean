import P.M36557
import P.M65089
import P.M26085
import P.M69060

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.K
open Matrix MvPolynomial W Filter Topology

section
variable {e : ℕ} {R : Type} [CommRing R]
def v489123 (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) : R := (of fun j => (Fin.cons (x j) (l j) : Fin (e + 1) → R)).det
theorem w026361 (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) (h : ∀ a, l 0 a = 0) :
    v489123 x l = x 0 * (of fun j => l j.succ).det := by
  rw [v489123, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ => by simp [h], add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl
theorem w722501 (g : R) (μ : Fin e → R) (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) :
    v489123 (fun j => g * x j) (fun j a => g * l j a + x j * μ a) = g ^ (e + 1) * v489123 x l := by
  have h : v489123 (Fin.cons g μ) (Fin.cons 0 (g • (1 : Matrix (Fin e) (Fin e) R))) = g * (g • (1 : Matrix (Fin e) (Fin e) R)).det :=
    w026361 _ _ fun _ => rfl
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_succ'] at h
  rw [← h, mul_comm]
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) ((det_mul _ _).trans (congrArg _ (det_transpose _)))
  rw [mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases with
  | zero => exact ((add_eq_left.2 (Finset.sum_eq_zero fun i _ => mul_zero _)).trans (mul_comm _ _)).symm
  | succ a =>
    show g * l j a + x j * μ a = x j * μ a + ∑ i, l j i * (g * (1 : Matrix (Fin e) (Fin e) R) a i)
    simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
theorem w645399 {κ : Type} [Fintype κ] (A : Fin (e + 1) → κ → R) (x : κ → R) (l : κ → Fin e → R) :
    v489123 (fun j => ∑ i, A j i * x i) (fun j a => ∑ i, A j i * l i a) = ∑ J : Fin (e + 1) → κ, (∏ j, A j (J j)) * v489123 (x ∘ J) (l ∘ J) := by
  classical
  have h := (detRowAlternating (n := Fin (e + 1)) (R := R)).toMultilinearMap.map_sum
    fun j i => A j i • (Fin.cons (x i) (l i) : Fin (e + 1) → R)
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at h
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) h
  cases a using Fin.cases <;> simp
theorem w112362 {σ : Type} [Fintype σ] {z : ℂ → σ → ℂ} {s : ℂ} {z' : σ → ℂ} (h : ∀ o, HasDerivAt (z · o) (z' o) s)
    (F : MvPolynomial σ ℂ) : HasDerivAt (fun s => eval (z s) F) (∑ o, eval (z s) (pderiv o F) * z' o) s := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const s r
  | add p q hp hq => simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p o hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h o)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) ?_
    rw [Finset.sum_eq_single o (fun i _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp)]
    simp
end

variable {D : w063846} {M M' k k' : ℕ} {f g : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ}
theorem w212795 (h : D.w387038 M k f) (e : ∀ y ∈ D.X, g y = f y) : D.w387038 M k g := by
  refine ⟨w964983.P.w887782 h.1 e, fun γ hγ y hy => ?_⟩
  rw [e y hy, e _ (w964983.P.w893910 (v783488.w851393.w206181 hγ) hy), h.2 γ hγ y hy]
theorem w513202 (c : ℂ) : D.w387038 M 0 fun _ => c := by
  exact ⟨(w964983.P.w902096 D).algebraMap_mem c, fun _ _ _ _ => by simp⟩
theorem w186267 (h : D.w387038 M k f) (h' : D.w387038 M k' g) : D.w387038 M (k + k') fun y => f y * g y := by
  exact ⟨(w964983.P.w902096 D).mul_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem w793679 (c : ℂ) (h : D.w387038 M k f) : D.w387038 M k fun y => c * f y := by
  simpa using w186267 (w513202 c) h
theorem w249380 {ι : Type} (s : Finset ι) {F : ι → w295602 D.n ℝ → ℂ} (h : ∀ i ∈ s, D.w387038 M k (F i)) : D.w387038 M k fun y => ∑ i ∈ s, F i y := by
  refine ⟨Finset.sum_fn s F ▸ (w964983.P.w902096 D).sum_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem w951748 {ι : Type} (s : Finset ι) {F : ι → w295602 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i ∈ s, D.w387038 M (a i) (F i)) :
    D.w387038 M (∑ i ∈ s, a i) fun y => ∏ i ∈ s, F i y := by
  refine ⟨Finset.prod_fn s F ▸ (w964983.P.w902096 D).prod_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem w638585 (h : D.w387038 M k f) (n : ℕ) : D.w387038 M (n * k) fun y => f y ^ n := by
  simpa using w951748 (Finset.range n) fun _ _ => h
theorem w001615 {σ : Type} {wt : σ → ℕ} {u : w295602 D.n ℝ → σ → ℂ} (h : ∀ o, D.w387038 M (k * wt o) (u · o)) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) : D.w387038 M (k * j) fun y => eval (u y) P := by
  simp only [eval_eq]
  refine w249380 _ fun μ hμ => w793679 _ ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact w951748 _ fun o _ => by rw [smul_eq_mul, mul_left_comm]; exact w638585 (h o) _
theorem w414554 (h : D.w387038 M k f) (d : M ∣ M') : D.w387038 M' k f := by
  refine ⟨h.1, fun γ hγ => h.2 γ (Subgroup.closure_mono ?_ hγ)⟩
  rintro _ ⟨a, b⟩
  exact ⟨a, fun i j => (Int.natCast_dvd_natCast.2 d).trans (b i j)⟩

variable (D) in
def v549765 : Subalgebra ℂ (w295602 D.n ℝ → ℂ) where
  carrier := {f | D.w750543 f}
  mul_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩
theorem w690205 {σ K : Type} [CommRing K] (φ : K →+* ℂ) {u : w295602 D.n ℝ → σ → ℂ} (h : ∀ o, D.w750543 (u · o)) (P : MvPolynomial σ K) :
    D.w750543 fun y => eval₂ φ (u y) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (show D.w750543 fun _ => φ r from (v549765 D).algebraMap_mem _)
  | add p q hp hq => simp only [eval₂_add]; exact (v549765 D).add_mem hp hq
  | mul_X p o hp => simp only [eval₂_mul, eval₂_X]; exact (v549765 D).mul_mem hp (h o)

variable (D) in
structure w688233 (β : Fin (v426578 D) → w295602 D.n ℂ) (cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ) : Prop where
  bs : w053045 D β
  op : IsOpen (w131897 D β)
  w321856 : Convex ℝ (w131897 D β)
  cp : ContinuousOn (v749107 D β) (w131897 D β)
  cc : ContinuousOn cd D.X
  co : ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
  mem : ∀ v ∈ w131897 D β, v749107 D β v ∈ D.X ∧ cd (v749107 D β v) = v
  inv : ∀ y ∈ D.X, cd y ∈ w131897 D β ∧ v749107 D β (cd y) = y
variable {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ}
theorem ex (h : w363655) (hβ : w053045 D β) : ∃ cd, w688233 D β cd := by
  obtain ⟨-, inj, h1⟩ := h D
  obtain ⟨a, b, -, c, cd, d, e⟩ := h1 β hβ
  refine ⟨cd, hβ, a, b, c, d, e, fun v w573381 => ?_, fun y hy => ⟨⟨y, hy, (e y hy).symm⟩, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) w573381
    exact ⟨h2, hβ.1.fintypeLinearCombination_injective ((e _ h2).trans h3)⟩
  · rw [v749107, e y hy]
    exact inj.leftInvOn_invFunOn hy
variable (c : w688233 D β cd)
include c
theorem w688233.w499379 : D.w750543 f ↔ DifferentiableOn ℂ (fun v => f (v749107 D β v)) (w131897 D β) := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · refine (a.comp (f := fun v : Fin (v426578 D) → ℂ => ∑ i, v i • β i) (by fun_prop) fun v w573381 => w573381).congr fun v w573381 => ?_
    rw [b _ (c.mem v w573381).1, ← c.co _ (c.mem v w573381).1, (c.mem v w573381).2]
    rfl
  · obtain ⟨l, e⟩ := (Fintype.linearCombination ℂ β).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 c.bs.1.fintypeLinearCombination_injective)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = cd y := fun y hy => by
      rw [← c.co y hy]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (v749107 D β (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.inv y hy).1), fun y hy => by simp only [e' y hy, (c.inv y hy).2]⟩
theorem w688233.w464246 (h : D.w750543 f) : AnalyticOnNhd ℂ (fun v => f (v749107 D β v)) (w131897 D β) := by
  exact fun v w573381 => w174642.w247140.w464246 (c.w499379.1 h) (c.op.mem_nhds w573381)
theorem w688233.v046139 (h : D.w750543 f) : ContinuousOn f D.X := by
  exact ((c.w499379.1 h).continuousOn.comp c.cc fun y hy => (c.inv y hy).1).congr fun y hy => congrArg f (c.inv y hy).2.symm
theorem w688233.w579281 (hy : y ∈ D.X) (i : Fin (v426578 D)) (f : w295602 D.n ℝ → ℂ) :
    v592540 D (β i) f y = deriv (fun s : ℂ => f (v749107 D β (cd y + s • Pi.single i 1))) 0 := by
  simp [v592540, v749107, add_smul, Finset.sum_add_distrib, c.co y hy, Pi.single_apply, ite_smul]
theorem w688233.w715274 (hy : y ∈ D.X) (i : Fin (v426578 D)) (h : DifferentiableAt ℂ (fun v => f (v749107 D β v)) (cd y)) :
    HasDerivAt (fun s : ℂ => f (v749107 D β (cd y + s • Pi.single i 1)))
      (fderiv ℂ (fun v => f (v749107 D β v)) (cd y) (Pi.single i 1)) 0 := by
  exact h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
theorem w688233.v460242 (h : D.w750543 f) (hy : y ∈ D.X) (i : Fin (v426578 D)) :
    v592540 D (β i) f y = fderiv ℂ (fun v => f (v749107 D β v)) (cd y) (Pi.single i 1) := by
  rw [c.w579281 hy, (c.w715274 hy i (c.w464246 h _ (c.inv y hy).1).differentiableAt).deriv]
theorem w688233.w994966 (h : D.w750543 f) (hy : y ∈ D.X) (i : Fin (v426578 D)) :
    HasDerivAt (fun s : ℂ => f (v749107 D β (cd y + s • Pi.single i 1))) (v592540 D (β i) f y) 0 := by
  exact c.v460242 h hy i ▸ c.w715274 hy i (c.w464246 h _ (c.inv y hy).1).differentiableAt
theorem w688233.w215410 (e : ∀ y ∈ D.X, f y = g y) (hy : y ∈ D.X) (i : Fin (v426578 D)) : v592540 D (β i) f y = v592540 D (β i) g y := by
  rw [c.w579281 hy, c.w579281 hy]
  refine EventuallyEq.deriv_eq ?_
  have : Tendsto (fun s : ℂ => cd y + s • (Pi.single i 1 : Fin (v426578 D) → ℂ)) (𝓝 0) (𝓝 (cd y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually (c.op.mem_nhds (c.inv y hy).1)] with s hs
  exact e _ (c.mem _ hs).1
theorem w688233.w650717 {σ : Type} [Fintype σ] {u : w295602 D.n ℝ → σ → ℂ} (h : ∀ o, D.w750543 (u · o)) (P : MvPolynomial σ ℂ) (hy : y ∈ D.X)
    (i : Fin (v426578 D)) : v592540 D (β i) (fun x => eval (u x) P) y = ∑ o, eval (u y) (pderiv o P) * v592540 D (β i) (u · o) y := by
  rw [c.w579281 hy, (w112362 (z := fun s => u (v749107 D β (cd y + s • Pi.single i 1))) (fun o => c.w994966 (h o) hy i) P).deriv,
    zero_smul, add_zero, (c.inv y hy).2]
theorem w688233.w739174 (h : D.w750543 f) (h' : D.w750543 g) (hy : y ∈ D.X) (i : Fin (v426578 D)) :
    v592540 D (β i) (fun x => f x * g x) y = f y * v592540 D (β i) g y + g y * v592540 D (β i) f y := by
  rw [c.w579281 hy, ((c.w994966 h hy i).fun_mul (c.w994966 h' hy i)).deriv, zero_smul, add_zero, (c.inv y hy).2]
  ring
theorem w688233.w675805 {σ : Type} [Fintype σ] {u : w295602 D.n ℝ → σ → ℂ} (h : ∀ o, D.w750543 (u · o)) (a : σ → ℂ) (hy : y ∈ D.X)
    (i : Fin (v426578 D)) : v592540 D (β i) (fun x => ∑ o, a o * u x o) y = ∑ o, a o * v592540 D (β i) (u · o) y := by
  rw [c.w579281 hy, (HasDerivAt.fun_sum fun o _ => (c.w994966 (h o) hy i).const_mul (a o)).deriv]
theorem w688233.w237910 (h : D.w750543 f) (i : Fin (v426578 D)) : D.w750543 (v592540 D (β i) f) := by
  refine c.w499379.2 ((((c.w464246 h).fderiv.differentiableOn).clm_apply (differentiableOn_const (Pi.single i 1))).congr fun v w573381 => ?_)
  rw [c.v460242 h (c.mem v w573381).1, (c.mem v w573381).2]
theorem w688233.w336737 {κ : Type} [Fintype κ] {z : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, D.w750543 (z · i)) (A : Fin (v426578 D + 1) → κ → ℂ)
    (hy : y ∈ D.X) : v778588 D β (fun x j => ∑ i, A j i * z x i) y =
      ∑ J : Fin (v426578 D + 1) → κ, (∏ j, A j (J j)) * v778588 D β (fun x => z x ∘ J) y := by
  refine Eq.trans ?_ (w645399 A (z y) fun i a => v592540 D (β a) (z · i) y)
  simp only [v778588, v489123, c.w675805 h _ hy]
theorem w688233.w367182 {s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ} (h : ∀ j, D.w750543 (s · j)) (hg : D.w750543 g) (hy : y ∈ D.X) :
    v778588 D β (fun x j => g x * s x j) y = g y ^ (v426578 D + 1) * v778588 D β s y := by
  refine Eq.trans ?_ (w722501 (g y) (fun a => v592540 D (β a) g y) (s y) fun j a => v592540 D (β a) (s · j) y)
  simp only [v778588, v489123, c.w739174 hg (h _) hy]
theorem w688233.w806244 {ι : Type} [Countable ι] (F : ι → w295602 D.n ℝ → ℂ) (h : ∀ i, D.w750543 (F i)) :
    ∃ y ∈ D.X, ∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0 := by
  have := c.op.locallyCompactSpace
  have : Nonempty (w131897 D β) := ⟨⟨_, (c.inv _ w964983.P.w350410).1⟩⟩
  obtain ⟨v, w573381⟩ := (dense_iInter_of_isOpen (f := fun i : {i // ¬∀ x ∈ D.X, F i x = 0} => {v : w131897 D β | F i (v749107 D β v) ≠ 0})
    (fun i => isOpen_ne_fun (c.w499379.1 (h i)).continuousOn.restrict continuous_const) fun i v => by_contra fun hn => i.2 fun x hx => by
      rw [mem_closure_iff_frequently, not_frequently] at hn
      have h1 : ∀ᶠ w in 𝓝 v.1, F i (v749107 D β w) = 0 := by
        rw [← c.op.isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact hn.mono fun w hw => not_not.1 hw
      rw [← (c.inv x hx).2]
      exact (c.w464246 (h i)).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.w321856.isPreconnected v.2 h1 (c.inv x hx).1).nonempty
  exact ⟨_, (c.mem _ v.2).1, fun i h0 => by_contra fun hn => Set.mem_iInter.1 w573381 ⟨i, hn⟩ h0⟩
theorem w688233.w979629 (h : D.w750543 f) (h' : D.w750543 g) (e : ∀ y ∈ D.X, f y * g y = 0) : (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨y, hy, h1⟩ := c.w806244 (fun b : Bool => cond b f g) fun b => by cases b <;> assumption
  exact (mul_eq_zero.1 (e y hy)).imp (h1 true) (h1 false)
theorem w688233.w942729 {r w Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (E : v200799 D M w z Δ) (M0 : 0 < M') (w450000 : 0 < k) {σ : Type} {wt : σ → ℕ}
    {u : w295602 D.n ℝ → σ → ℂ} (h : ∀ o, D.w387038 M' (k * wt o) (u · o)) {Q Q' : ℕ} {S : Set _} (hS : w241030 D M' Q' S) (hQ : k * Q ≤ Q')
    {B : ℝ} (hB : ∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, w134706 B (l ^ wt i * u y i)) {Δ' : ℕ} (hΔ : Δ * M' ^ D.n ^ 2 * k ^ v426578 D ≤ Δ') :
    w943200 D.X wt u (v426578 D) Δ' Q B := by
  refine ⟨fun j j' P P' a b e => c.w979629 (w001615 h a).1.1 (w001615 h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy),
    fun j n P a b => (E.dim M' _ n _ M0 (fun i => w001615 h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ)),
    S, hS.1, hB, fun j hj P a => hS.2 _ ((Nat.mul_le_mul_left k hj).trans hQ) _ (w001615 h a)⟩
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)

end w581521.w632733.K
