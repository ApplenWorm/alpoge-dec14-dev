import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.w325207
open MvPolynomial

section w053241
variable {k S σ τ : Type} [Field k] [CommRing S] [Algebra k S] {𝔪 : Ideal S} {x : σ → k}

theorem w305471 {y : σ → S} (h : ∀ i, y i - algebraMap k S (x i) ∈ 𝔪) (f : MvPolynomial σ k) :
    aeval y f - algebraMap k S (eval x f) ∈ 𝔪 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem a b
  | mul_X p j a =>
    rw [map_mul, map_mul, map_mul, aeval_X, eval_X]
    exact Ideal.mul_sub_mul_mem _ a (h j)

theorem w287942 {y t : σ → S} (q : MvPolynomial σ k) (h : ∀ i ∈ q.vars, y i - algebraMap k S (x i) = t i) :
    aeval y (aeval (fun i => X i - C (x i)) q : MvPolynomial σ k) = aeval t q :=
  hom_congr_vars (f₁ := ((aeval y).comp (aeval fun i => X i - C (x i)) : MvPolynomial σ k →ₐ[k] S).toRingHom)
    (f₂ := (aeval t : MvPolynomial σ k →ₐ[k] S).toRingHom) (p₁ := q) (p₂ := q) (RingHom.ext fun a => by simp)
    (fun i m _ => by simpa using h i m) rfl

variable [Fintype σ] [DecidableEq σ]

theorem v393700 {J : Ideal S} (l : J ≤ 𝔪) {y δ : σ → S} (h : ∀ i, y i - algebraMap k S (x i) ∈ 𝔪) (hδ : ∀ i, δ i ∈ J)
    (f : MvPolynomial σ k) : aeval (y + δ) f - aeval y f - ∑ i, algebraMap k S (eval x (pderiv i f)) * δ i ∈ J * 𝔪 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b =>
    convert add_mem a b using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p j a =>
    have n := w305471 (y := y + δ) (fun i => by
      rw [Pi.add_apply, add_sub_right_comm]
      exact add_mem (h i) (l (hδ i))) p
    have s : ∑ i, algebraMap k S (eval x (pderiv i p)) * δ i ∈ J := sum_mem fun i _ => J.mul_mem_left _ (hδ i)
    convert add_mem (add_mem (Ideal.mul_mem_left _ (y j) a) (Ideal.mul_mem_mul s (h j))) (Ideal.mul_mem_mul (hδ j) n) using 1
    have e : ∀ i, algebraMap k S (eval x (pderiv i (p * X j))) * δ i = algebraMap k S (x j) * (algebraMap k S (eval x (pderiv i p)) * δ i) +
        if j = i then algebraMap k S (eval x p) * δ i else 0 := fun i => by
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_mul, aeval_X, Pi.add_apply]
    ring

theorem w053241 [Fintype τ] [DecidableEq τ] (G : τ → MvPolynomial σ k) (κ : τ → σ) (h0 : ∀ i, eval x (G i) = 0)
    (d : (Matrix.of fun a b => eval x (pderiv (κ b) (G a))).det ≠ 0) (t : σ → S) (ht : ∀ i, t i ∈ 𝔪) (r : ℕ) :
    ∃ y : σ → S, (∀ i, y i - algebraMap k S (x i) ∈ 𝔪) ∧ (∀ i, (∀ a, κ a ≠ i) → y i - algebraMap k S (x i) = t i) ∧
      ∀ a, aeval y (G a) ∈ 𝔪 ^ (r + 1) := by
  induction r with
  | zero =>
    have h : ∀ i, t i + algebraMap k S (x i) - algebraMap k S (x i) ∈ 𝔪 := fun i => by rw [add_sub_cancel_right]; exact ht i
    refine ⟨fun i => t i + algebraMap k S (x i), h, fun i _ => add_sub_cancel_right _ _, fun a => ?_⟩
    simpa [h0] using w305471 h (G a)
  | succ r ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    obtain ⟨u, hu, e⟩ : ∃ u : τ → S, (∀ b, u b ∈ 𝔪 ^ (r + 1)) ∧
        ∀ a, ∑ b, algebraMap k S (eval x (pderiv (κ b) (G a))) * u b = -aeval y (G a) := by
      refine ⟨((Matrix.of fun a b => eval x (pderiv (κ b) (G a)))⁻¹.map (algebraMap k S)).mulVec fun c => -aeval y (G c),
        fun b => sum_mem fun c _ => Ideal.mul_mem_left _ _ (neg_mem (h3 c)), fun a => ?_⟩
      have e := Matrix.mulVec_mulVec (fun c => -aeval y (G c)) ((Matrix.of fun a b => eval x (pderiv (κ b) (G a))).map (algebraMap k S))
        ((Matrix.of fun a b => eval x (pderiv (κ b) (G a)))⁻¹.map (algebraMap k S))
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ d.isUnit, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at e
      exact congrFun e a
    have l : 𝔪 ^ (r + 1) ≤ 𝔪 := Ideal.pow_le_self r.succ_ne_zero
    have hδ : ∀ i, (∑ b, if κ b = i then u b else 0) ∈ 𝔪 ^ (r + 1) := fun i => sum_mem fun b _ => by
      split_ifs
      exacts [hu b, zero_mem _]
    refine ⟨y + fun i => ∑ b, if κ b = i then u b else 0, fun i => ?_, fun i n => ?_, fun a => ?_⟩
    · rw [Pi.add_apply, add_sub_right_comm]
      exact add_mem (h1 i) (l (hδ i))
    · simp only [Pi.add_apply, n, ite_false, Finset.sum_const_zero, add_zero, h2 i n]
    · have q := v393700 l h1 hδ (G a)
      simp only [Finset.mul_sum] at q
      rw [Finset.sum_comm] at q
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, e, sub_neg_eq_add, sub_add_cancel] at q
      rwa [pow_succ]
end w053241

variable {k σ τ : Type} [Field k]

def v129527 (r : ℕ) : Ideal (MvPowerSeries σ k) where
  carrier := {f | (r : ℕ∞) ≤ f.order}
  add_mem' a b := (le_min a b).trans MvPowerSeries.min_order_le_add
  zero_mem' := by simp
  smul_mem' c f h := by
    show (r : ℕ∞) ≤ (c * f).order
    rw [MvPowerSeries.order_mul]
    exact le_add_left h

theorem v960297 (q : MvPolynomial σ k) : aeval MvPowerSeries.X q = (q : MvPowerSeries σ k) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q a b => rw [map_add, a, b, coe_add]
  | mul_X p j a => rw [map_mul, a, aeval_X, coe_mul, coe_X]

theorem v049081 (r : ℕ) : (v129527 1 : Ideal (MvPowerSeries σ k)) ^ r ≤ v129527 r := by
  induction r with
  | zero => exact fun f _ => (zero_le : (0 : ℕ∞) ≤ f.order)
  | succ r ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    show ((r + 1 : ℕ) : ℕ∞) ≤ (a * b).order
    rw [MvPowerSeries.order_mul, Nat.cast_add]
    exact add_le_add (ih ha) hb

theorem v113605 [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (G : τ → MvPolynomial σ k) (κ : τ → σ) (x : σ → k)
    (h0 : ∀ i, eval x (G i) = 0) (d : (Matrix.of fun a b => eval x (pderiv (κ b) (G a))).det ≠ 0)
    (w324956 : ∀ (f : MvPolynomial σ k) (r : ℕ), ∃ q : MvPolynomial σ k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
      f - aeval (fun i => X i - C (x i)) q ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ r)
    (w815428 : ∀ f, (∀ r : ℕ, f ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ r) →
      ∃ h, eval x h ≠ 0 ∧ h * f ∈ Ideal.span (Set.range G)) :
    ∃ P : Ideal (MvPolynomial σ k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ Ideal.span (Set.range G) := by
  have lm : Ideal.span (Set.range G) ≤ RingHom.ker (eval x) := Ideal.span_le.2 (Set.range_subset_iff.2 h0)
  let P : Ideal (MvPolynomial σ k) :=
    { carrier := {f | ∃ h, eval x h ≠ 0 ∧ h * f ∈ Ideal.span (Set.range G)}
      add_mem' := fun {f g} ⟨a, a0, ha⟩ ⟨b, w277002, hb⟩ => ⟨a * b, by rw [map_mul]; exact mul_ne_zero a0 w277002, by
        rw [show a * b * (f + g) = b * (a * f) + a * (b * g) by ring]
        exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)⟩
      zero_mem' := ⟨1, by simp, by simp⟩
      smul_mem' := fun c f ⟨a, a0, ha⟩ => ⟨a, a0, by
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ ha⟩ }
  refine ⟨P, ⟨(Ideal.ne_top_iff_one P).2 fun ⟨a, a0, ha⟩ => a0 (lm (mul_one a ▸ ha)), fun {f g} ⟨h, hx, hm⟩ => ?_⟩, fun _ => Iff.rfl⟩
  by_contra n
  obtain ⟨r, hr⟩ := not_forall.1 fun a => n (.inl (w815428 f a))
  obtain ⟨s, hs⟩ := not_forall.1 fun a => n (.inr (w815428 g a))
  obtain ⟨y, h1, h2, h3⟩ := w053241 (𝔪 := (v129527 1 : Ideal (MvPowerSeries σ k))) G κ h0 d MvPowerSeries.X
    (fun i => MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (MvPowerSeries.constantCoeff_X i)) (r + s)
  have l1 : Ideal.span (Set.range G) ≤ (v129527 1 ^ (r + s + 1)).comap (aeval y) := Ideal.span_le.2 (Set.range_subset_iff.2 h3)
  have w079641 : RingHom.ker (eval x) ≤ (v129527 1).comap (aeval y) := fun p m => by
    have q := w305471 h1 p
    rwa [show eval x p = 0 from m, map_zero, sub_zero] at q
  have key : ∀ (p : MvPolynomial σ k) (j : ℕ), j ≤ r + s + 1 → p ∉ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ j →
      (aeval y p).order < j := by
    intro p j l w951349
    obtain ⟨q, w087246, w105579⟩ := w324956 p j
    have w166225 : Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ j ≤ (v129527 1 ^ j).comap (aeval y) :=
      sup_le (l1.trans (Ideal.comap_mono (Ideal.pow_le_pow_right l))) ((Ideal.pow_right_mono w079641 j).trans (Ideal.le_comap_pow _ j))
    have e : aeval y (aeval (fun i => X i - C (x i)) q : MvPolynomial σ k) = (q : MvPowerSeries σ k) := by
      rw [← v960297]
      refine w287942 q fun i m => ?_
      obtain ⟨α, m1, w066881⟩ := (mem_vars_iff_mem_support i).1 m
      exact h2 i fun a c => Finsupp.mem_support_iff.1 w066881 (c ▸ (w087246 α m1).2 a)
    have w358612 := v049081 j (w166225 w105579)
    rw [map_sub, e] at w358612
    refine not_le.1 fun c => w951349 ?_
    have w862949 := sub_mem (show aeval y p ∈ v129527 j from c) w358612
    rw [sub_sub_cancel] at w862949
    have q0 : q = 0 := by_contra fun z => by
      obtain ⟨α, m⟩ := support_nonempty.2 z
      exact (Nat.cast_lt.2 (w087246 α m).1).not_ge (le_trans w862949 (MvPowerSeries.order_le (mem_support_iff.1 m)))
    rwa [q0, map_zero, sub_zero] at w105579
  have w456038 := key h 1 (by omega) fun m => hx (by rwa [pow_one, sup_eq_right.2 lm] at m)
  have w475049 := key f r (by omega) hr
  have w303567 := key g s (by omega) hs
  have w824431 : ((r + s + 1 : ℕ) : ℕ∞) ≤ (aeval y (h * (f * g))).order := v049081 _ (l1 hm)
  rw [map_mul, map_mul, MvPowerSeries.order_mul, MvPowerSeries.order_mul] at w824431
  generalize (aeval y h).order = a, (aeval y f).order = b, (aeval y g).order = c at w456038 w475049 w303567 w824431
  lift a to ℕ using w456038.ne_top
  lift b to ℕ using w475049.ne_top
  lift c to ℕ using w303567.ne_top
  norm_cast at w456038 w475049 w303567 w824431
  omega

def W [DecidableEq σ] (P : (σ →₀ ℕ) → Prop) : AddSubmonoid (MvPolynomial σ k) where
  carrier := {q | ∀ α ∈ q.support, P α}
  add_mem' a b α m := (Finset.mem_union.1 (support_add m)).elim (a α) (b α)
  zero_mem' := by simp

theorem w815428 [Finite σ] (x : σ → k) (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k)
    (h : ∀ r : ℕ, f ∈ I ⊔ RingHom.ker (eval x) ^ r) : ∃ h, eval x h ≠ 0 ∧ h * f ∈ I := by
  obtain ⟨a, e⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (RingHom.ker (eval x)) (Ideal.Quotient.mk I f)).1
    ((Submodule.mem_iInf _).2 fun r => by
      obtain ⟨i, hi, u, hu, rfl⟩ := Submodule.mem_sup.1 (h r)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, ← mul_one u]
      exact Submodule.smul_mem_smul hu (n := Ideal.Quotient.mk I 1) trivial)
  refine ⟨1 - a, ?_, ?_⟩
  · rw [map_sub, map_one, show eval x a.1 = 0 from a.2, sub_zero]
    exact one_ne_zero
  · rw [sub_mul, one_mul]
    exact Ideal.Quotient.eq.1 e.symm

section w515110
variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (G : τ → MvPolynomial σ k) (κ : τ → σ) (x : σ → k)
  (h0 : ∀ i, eval x (G i) = 0) (d : (Matrix.of fun a b => eval x (pderiv (κ b) (G a))).det ≠ 0)
include h0 d

theorem w561243 {g : MvPolynomial σ k} (hg : eval x g = 0) : ∃ q ∈ W (k := k) fun α => α.degree = 1 ∧ ∀ i, α (κ i) = 0,
    g - aeval (fun i => X i - C (x i)) q ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : τ → k, ∀ b, ∑ a, c a * eval x (pderiv (κ b) (G a)) = eval x (pderiv (κ b) g) := by
    have e := Matrix.vecMul_vecMul (fun b => eval x (pderiv (κ b) g)) (Matrix.of fun a b => eval x (pderiv (κ b) (G a)))⁻¹
      (Matrix.of fun a b => eval x (pderiv (κ b) (G a)))
    rw [Matrix.nonsing_inv_mul _ d.isUnit, Matrix.vecMul_one] at e
    exact ⟨_, congrFun e⟩
  obtain ⟨p, p1, p2, w042049⟩ : ∃ p : MvPolynomial σ k, g - p ∈ Ideal.span (Set.range G) ∧ eval x p = 0 ∧
      ∀ b, eval x (pderiv (κ b) p) = 0 := by
    refine ⟨g - ∑ a, C (c a) * G a, ?_, by simp [hg, h0], fun b => ?_⟩
    · rw [sub_sub_cancel]
      exact sum_mem fun a _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
    · simp only [map_sub, map_sum, pderiv_C_mul, map_mul, eval_C, hc, sub_self]
  have t := v393700 (𝔪 := RingHom.ker (eval x)) (x := x) le_rfl (y := fun i => C (x i)) (δ := fun i => X i - C (x i))
    (fun i => by simp) (fun i => by simp [RingHom.mem_ker]) p
  have e1 : ((fun i => C (x i)) + fun i => X i - C (x i) : σ → MvPolynomial σ k) = X := funext fun i => add_sub_cancel _ _
  have e2 : aeval (fun i => (C (x i) : MvPolynomial σ k)) p = 0 :=
    (aeval_algebraMap_apply (MvPolynomial σ k) x p).trans (by rw [aeval_eq_eval, p2, map_zero])
  rw [e1, e2, aeval_X_left_apply, sub_zero, ← sq] at t
  refine ⟨∑ i, C (eval x (pderiv i p)) * X i, sum_mem fun i _ α m => ?_, ?_⟩
  · have n : eval x (pderiv i p) ≠ 0 := fun z => by simp [z] at m
    rw [C_mul_X_eq_monomial] at m
    rw [Finset.mem_singleton.1 (support_monomial_subset m)]
    exact ⟨Finsupp.degree_single _ _, fun b => Finsupp.single_eq_of_ne fun z => n (z ▸ w042049 b)⟩
  · simp only [map_sum, map_mul, aeval_C, aeval_X]
    rw [← sub_add_sub_cancel _ p]
    exact Submodule.add_mem_sup p1 t

theorem w236312 (r : ℕ) {f : MvPolynomial σ k} (hf : f ∈ RingHom.ker (eval x) ^ r) :
    ∃ q ∈ W (k := k) fun α => α.degree = r ∧ ∀ i, α (κ i) = 0,
      f - aeval (fun i => X i - C (x i)) q ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ (r + 1) := by
  have mul : ∀ {a b : ℕ} {u v : MvPolynomial σ k}, u ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ a →
      v ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ b → u * v ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ (a + b) := by
    intro a b u v hu w573381
    obtain ⟨i, hi, s, hs, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨j, hj, t, ht, rfl⟩ := Submodule.mem_sup.1 w573381
    rw [show (i + s) * (j + t) = (j + t) * i + s * j + s * t by ring, pow_add]
    exact Submodule.add_mem_sup (add_mem (Ideal.mul_mem_left _ _ hi) (Ideal.mul_mem_left _ _ hj)) (Ideal.mul_mem_mul hs ht)
  induction r generalizing f with
  | zero =>
    refine ⟨C (eval x f), fun α m => ?_, Submodule.mem_sup_right (by simp [RingHom.mem_ker])⟩
    rw [Finset.mem_singleton.1 (support_monomial_subset m)]
    simp
  | succ r ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun u hu v w573381 => ?_) fun u v ⟨p, p1, p2⟩ ⟨q, w087246, w105579⟩ => ⟨p + q, add_mem p1 w087246, ?_⟩
    · obtain ⟨p, p1, p2⟩ := ih hu
      obtain ⟨q, w087246, w105579⟩ := w561243 G κ x h0 d w573381
      refine ⟨p * q, fun α m => ?_, ?_⟩
      · obtain ⟨β, w142726, γ, mγ, rfl⟩ := Finset.mem_add.1 (support_mul p q m)
        exact ⟨by rw [map_add, (p1 β w142726).1, (w087246 γ mγ).1], fun i => by rw [Finsupp.add_apply, (p1 β w142726).2, (w087246 γ mγ).2]⟩
      · have a1 := mul p2 (Submodule.mem_sup_right ((pow_one (RingHom.ker (eval x))).ge w573381))
        have l : Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ (r + 1) ≤ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ r :=
          sup_le_sup_left (Ideal.pow_le_pow_right r.le_succ) _
        have a2 := mul (sub_mem (Submodule.mem_sup_right hu) (l p2)) w105579
        convert add_mem a1 a2 using 1
        rw [map_mul]
        ring
    · rw [map_add, add_sub_add_comm]
      exact add_mem p2 w105579

theorem w324956 (f : MvPolynomial σ k) (r : ℕ) : ∃ q : MvPolynomial σ k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
    f - aeval (fun i => X i - C (x i)) q ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ r := by
  induction r with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨q, w087246, w105579⟩ := ih
    obtain ⟨i, hi, u, hu, e⟩ := Submodule.mem_sup.1 w105579
    obtain ⟨p, p1, p2⟩ := w236312 G κ x h0 d r hu
    refine ⟨q + p, fun α m => (Finset.mem_union.1 (support_add m)).elim (fun m => ⟨(w087246 α m).1.trans r.lt_succ_self, (w087246 α m).2⟩)
      fun m => ⟨(p1 α m).1.trans_lt r.lt_succ_self, (p1 α m).2⟩, ?_⟩
    rw [map_add, ← sub_sub, ← e, add_sub_assoc]
    exact add_mem (Submodule.mem_sup_left hi) p2
end w515110

end w675311.w325207
