import Mathlib

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w675311.w628588

theorem w387345 {A K σ : Type} [CommRing A] [CommRing K] [Fintype σ] {f : MvPolynomial σ A} {d : ℕ} (h : f.IsHomogeneous d) (φ : A →+* K) (t : K)
    (x : σ → K) : eval₂ φ (t • x) f = t ^ d * eval₂ φ x f := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : d = ∑ i, m i := by rw [← h (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

structure w238469 {L K : Type} [Field L] [Field K] (T : Subring (L × K)) : Prop where
  zero : ∀ c, (0, c) ∈ T → c = 0
  inv : ∀ w c, (w, c) ∈ T → c ≠ 0 → (w⁻¹, c⁻¹) ∈ T

section
variable {A L K σ : Type} [CommRing A] [Field L] [Field K]

theorem w238469.v964276 {T : Subring (L × K)} (h : w238469 T) {v w : L} {b c : K} (m : (v, b) ∈ T) (n : (w, c) ∈ T) (e : c ≠ 0) : (v / w, b / c) ∈ T := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact T.mul_mem m (h.inv w c n e)

theorem w238469.v164908 {T : Subring (L × K)} (h : w238469 T) {w : L} {c : K} (n : (w, c) ∈ T) (e : c ≠ 0) : w ≠ 0 := fun q => e (h.zero c (q ▸ n))

theorem w047497 (T : Subring (L × K)) {j : A →+* L} {φ : A →+* K} {z : σ → L} {x : σ → K} (hc : ∀ c, (j c, φ c) ∈ T) (hx : ∀ i, (z i, x i) ∈ T)
    (f : MvPolynomial σ A) : (eval₂ j z f, eval₂ φ x f) ∈ T := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [eval₂_C, eval₂_C]; exact hc c
  | add f g a b => rw [eval₂_add, eval₂_add]; exact T.add_mem a b
  | mul_X f i a => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; exact T.mul_mem a (hx i)

theorem w891755 (T : Subring (L × K)) [Fintype σ] {z : σ → L} {x : σ → K} (hx : ∀ i, (z i, x i) ∈ T) : (∏ i, z i, ∏ i, x i) ∈ T := by
  convert T.prod_mem fun i (_ : i ∈ Finset.univ) => hx i using 1
  ext
  · simp [Prod.fst_prod]
  · simp [Prod.snd_prod]

def w348245 (j : A →+* L) (φ : A →+* K) (z : σ → L) (x : σ → K) : Subring (L × K) where
  carrier := {q | ∃ (d : ℕ) (f g : MvPolynomial σ A), f.IsHomogeneous d ∧ g.IsHomogeneous d ∧ eval₂ φ x g ≠ 0 ∧
    q.1 * eval₂ j z g = eval₂ j z f ∧ q.2 * eval₂ φ x g = eval₂ φ x f}
  mul_mem' := fun ⟨d, f, g, a, b, c, u, v⟩ ⟨d', f', g', a', b', c', u', v'⟩ => ⟨d + d', f * f', g * g', a.mul a', b.mul b',
    by rw [eval₂_mul]; exact mul_ne_zero c c', by rw [eval₂_mul, eval₂_mul, ← u, ← u', Prod.fst_mul]; ring,
    by rw [eval₂_mul, eval₂_mul, ← v, ← v', Prod.snd_mul]; ring⟩
  one_mem' := ⟨0, 1, 1, isHomogeneous_one _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩
  add_mem' := fun ⟨d, f, g, a, b, c, u, v⟩ ⟨d', f', g', a', b', c', u', v'⟩ => ⟨d + d', f * g' + g * f', g * g', (a.mul b').add (b.mul a'), b.mul b',
    by rw [eval₂_mul]; exact mul_ne_zero c c', by rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, ← u, ← u', Prod.fst_add]; ring,
    by rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, ← v, ← v', Prod.snd_add]; ring⟩
  zero_mem' := ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩
  neg_mem' := fun ⟨d, f, g, a, b, c, u, v⟩ => ⟨d, -f, g, a.neg, b, c, by rw [eval₂_neg, ← u, Prod.fst_neg]; ring,
    by rw [eval₂_neg, ← v, Prod.snd_neg]; ring⟩

variable {j : A →+* L} {φ : A →+* K} {z : σ → L} {x : σ → K}

theorem w000536 (c : A) : (j c, φ c) ∈ w348245 j φ z x := ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩

variable (H : ∀ (f : MvPolynomial σ A) d, f.IsHomogeneous d → eval₂ j z f = 0 → eval₂ φ x f = 0)
include H

theorem w605084 : w238469 (w348245 j φ z x) := by
  have h : ∀ c, (0, c) ∈ w348245 j φ z x → c = 0 := fun c ⟨d, f, g, a, _, n, u, v⟩ =>
    (mul_eq_zero.1 (v.trans (H f d a (u.symm.trans (zero_mul _))))).resolve_right n
  refine ⟨h, fun w c m e => ?_⟩
  have w579066 : w ≠ 0 := fun q => e (h c (q ▸ m))
  obtain ⟨d, f, g, a, b, n, u, v⟩ := m
  exact ⟨d, g, f, b, a, v ▸ mul_ne_zero e n, by rw [← u]; exact inv_mul_cancel_left₀ w579066 _, by rw [← v]; exact inv_mul_cancel_left₀ e _⟩

theorem w234325 {f g : MvPolynomial σ A} {d : ℕ} (a : f.IsHomogeneous d) (b : g.IsHomogeneous d) (n : eval₂ φ x g ≠ 0) :
    (eval₂ j z f / eval₂ j z g, eval₂ φ x f / eval₂ φ x g) ∈ w348245 j φ z x :=
  ⟨d, f, g, a, b, n, div_mul_cancel₀ _ fun q => n (H g d b q), div_mul_cancel₀ _ n⟩

end

section
variable {Ω : Type}

def v024928 (R : Ω → ℝ) (hR : ∀ ω, 1 ≤ R ω) : Subring (Ω → ℂ) where
  carrier := {f | ∃ (B : ℝ) (c : ℕ), 0 ≤ B ∧ ∀ ω, ‖f ω‖ ≤ B * R ω ^ c}
  mul_mem' := fun ⟨B, c, p, h⟩ ⟨B', c', p', h'⟩ => ⟨B * B', c + c', mul_nonneg p p', fun ω => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h ω) (h' ω) (norm_nonneg _) ((norm_nonneg _).trans (h ω))⟩
  one_mem' := ⟨1, 0, zero_le_one, by simp⟩
  add_mem' := fun ⟨B, c, p, h⟩ ⟨B', c', p', h'⟩ => ⟨B + B', c + c', add_nonneg p p', fun ω => by
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h ω).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hR ω) (Nat.le_add_right _ _)) p))
      ((h' ω).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hR ω) (Nat.le_add_left _ _)) p')))⟩
  zero_mem' := ⟨0, 0, le_rfl, by simp⟩
  neg_mem' := fun ⟨B, c, p, h⟩ => ⟨B, c, p, fun ω => by rw [Pi.neg_apply, norm_neg]; exact h ω⟩

variable {R : Ω → ℝ} {hR : ∀ ω, 1 ≤ R ω} {f g : Ω → ℂ}

theorem w013334 (h : g ∈ v024928 R hR) (e : ∀ ω, ‖f ω‖ ≤ ‖g ω‖) : f ∈ v024928 R hR :=
  let ⟨B, c, p, h⟩ := h; ⟨B, c, p, fun ω => (e ω).trans (h ω)⟩

theorem w621458 (e : ∀ ω, ‖f ω‖ ≤ 1) : f ∈ v024928 R hR := ⟨1, 0, zero_le_one, by simpa using e⟩

theorem w901448 (e : ∀ ω, ‖f ω‖ ≤ R ω) : f ∈ v024928 R hR := ⟨1, 1, zero_le_one, by simpa using e⟩

theorem w521311 (c : ℂ) : (fun _ => c) ∈ v024928 R hR := ⟨‖c‖, 0, norm_nonneg c, by simp⟩

theorem w831684 {a : ℕ} (ha : 0 < a) (h : (fun ω => f ω ^ a) ∈ v024928 R hR) : f ∈ v024928 R hR := by
  obtain ⟨B, c, p, h⟩ := h
  refine ⟨B + 1, c, by positivity, fun ω => ?_⟩
  have u : 1 ≤ R ω ^ c := one_le_pow₀ (hR ω)
  have v : ‖f ω‖ ^ a ≤ B * R ω ^ c := (norm_pow _ _).symm.trans_le (h ω)
  rcases le_total ‖f ω‖ 1 with q | q
  · nlinarith [mul_nonneg p (zero_le_one.trans u)]
  · nlinarith [le_self_pow₀ q ha.ne']

theorem w775935 {A σ : Type} [CommRing A] {φ : Ω → A →+* ℂ} {x : Ω → σ → ℂ} (hc : ∀ c, (fun ω => φ ω c) ∈ v024928 R hR)
    (hx : ∀ i, (fun ω => x ω i) ∈ v024928 R hR) (q : MvPolynomial σ A) : (fun ω => eval₂ (φ ω) (x ω) q) ∈ v024928 R hR := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa only [eval₂_C] using hc c
  | add f g a b => simp only [eval₂_add]; exact add_mem a b
  | mul_X f i a => simp only [eval₂_mul, eval₂_X]; exact mul_mem a (hx i)

theorem w318352 (n : ℕ) (c : ℕ → ℂ) (w : ℂ) (h : w ^ n + ∑ i ∈ Finset.range n, c i * w ^ i = 0) : ‖w‖ ≤ 1 + ∑ i ∈ Finset.range n, ‖c i‖ := by
  have p : 0 ≤ ∑ i ∈ Finset.range n, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases le_total ‖w‖ 1 with q | q
  · linarith
  obtain _ | n := n
  · simp at h
  have u : 0 < ‖w‖ ^ n := by positivity
  have : ‖w‖ * ‖w‖ ^ n ≤ (∑ i ∈ Finset.range (n + 1), ‖c i‖) * ‖w‖ ^ n := by
    rw [← pow_succ', ← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q (Nat.le_of_lt_succ (Finset.mem_range.1 hi))) (norm_nonneg _)
  linarith [le_of_mul_le_mul_right this u]

theorem w823857 (n : ℕ) (c : ℕ → Ω → ℂ) (hc : ∀ i, c i ∈ v024928 R hR) (h : ∀ ω, f ω ^ n + ∑ i ∈ Finset.range n, c i ω * f ω ^ i = 0) :
    f ∈ v024928 R hR := by
  refine w013334 (add_mem (one_mem _) (sum_mem fun i (_ : i ∈ Finset.range n) => w013334 (f := fun ω => (‖c i ω‖ : ℂ)) (hc i) (by simp))) fun ω => ?_
  refine (w318352 n (c · ω) _ (h ω)).trans ((le_abs_self _).trans_eq ?_)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp [Finset.sum_apply]

theorem w032896 {L : Type} [Field L] (T : Ω → Subring (L × ℂ)) (hT : ∀ ω, w238469 (T ω)) (W : L) (hW : ∀ ω, (W, f ω) ∈ T ω)
    (h : ∀ O : ValuationSubring L, (∀ w, ∀ g ∈ v024928 R hR, (∀ ω, (w, g ω) ∈ T ω) → w ∈ O) → W ∈ O) : f ∈ v024928 R hR := by
  let U : Subring L :=
    { carrier := {w | ∃ g ∈ v024928 R hR, ∀ ω, (w, g ω) ∈ T ω}
      mul_mem' := fun ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨g * g', mul_mem a a', fun ω => (T ω).mul_mem (b ω) (b' ω)⟩
      one_mem' := ⟨1, one_mem _, fun ω => (T ω).one_mem⟩
      add_mem' := fun ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨g + g', add_mem a a', fun ω => (T ω).add_mem (b ω) (b' ω)⟩
      zero_mem' := ⟨0, zero_mem _, fun ω => (T ω).zero_mem⟩
      neg_mem' := fun ⟨g, a, b⟩ => ⟨-g, neg_mem a, fun ω => (T ω).neg_mem (b ω)⟩ }
  have : W ∈ (integralClosure (Subring.closure (U : Set L)) L).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 fun w g hg e => V.2 (show w ∈ U from ⟨g, hg, e⟩)
  obtain ⟨p, m, e⟩ := this
  choose c h1 h2 using fun i => (show ∃ g ∈ v024928 R hR, ∀ ω, ((p.coeff i : L), g ω) ∈ T ω from (Subring.closure_eq U).le (p.coeff i).2)
  refine w823857 p.natDegree c h1 fun ω => (hT ω).zero _ ?_
  have e' : W ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (p.coeff i : L) * W ^ i = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm] at e
    exact e
  convert add_mem (pow_mem (hW ω) p.natDegree) (sum_mem fun i (_ : i ∈ Finset.range p.natDegree) => mul_mem (h2 i ω) (pow_mem (hW ω) i)) using 1
  ext
  · simp [Prod.fst_sum, e']
  · simp [Prod.snd_sum]

end

end w675311.w628588
