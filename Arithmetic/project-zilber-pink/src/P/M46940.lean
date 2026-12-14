import Mathlib

set_option autoImplicit false
noncomputable section
namespace w056784.C.w875138
open Filter Topology Finset

inductive Q {E : Type} (U : Set E) (G : Set (E → ℂ)) : ℕ → (E → ℂ) → Prop
  | const (z : ℂ) : Q U G 0 fun _ => z
  | gen {f : E → ℂ} : f ∈ G → Q U G 1 f
  | add {d : ℕ} {f h : E → ℂ} : Q U G d f → Q U G d h → Q U G d fun p => f p + h p
  | mul {d e : ℕ} {f h : E → ℂ} : Q U G d f → Q U G e h → Q U G (d + e) fun p => f p * h p
  | mono {d e : ℕ} {f : E → ℂ} : Q U G d f → d ≤ e → Q U G e f
  | congr {d : ℕ} {f h : E → ℂ} : Q U G d f → (∀ p ∈ U, h p = f p) → Q U G d h

namespace Q
variable {E : Type} {U : Set E} {G G' : Set (E → ℂ)} {d b : ℕ} {f h : E → ℂ}

theorem c (d : ℕ) (z : ℂ) : Q U G d fun _ => z := (const z).mono d.zero_le
theorem w040872 (z : ℂ) (a : Q U G d f) : Q U G d fun p => z * f p := ((const z).mul a).mono (zero_add d).le
theorem v121055 (a : Q U G d f) (a' : Q U G d h) : Q U G d fun p => f p - h p := (a.add (a'.w040872 (-1))).congr fun _ _ => by ring
theorem v078602 {ι : Type} (s : Finset ι) {F : ι → E → ℂ} (a : ∀ i ∈ s, Q U G d (F i)) : Q U G d fun p => ∑ i ∈ s, F i p := by
  induction s using Finset.cons_induction with
  | empty => exact c d 0
  | cons i s hi ih =>
    exact ((a i (mem_cons_self _ _)).add (ih fun j hj => a j (mem_cons_of_mem hj))).congr fun _ _ => sum_cons hi
theorem v227210 {ι : Type} (s : Finset ι) {F : ι → E → ℂ} {k : ι → ℕ} (a : ∀ i, Q U G (k i) (F i)) :
    Q U G (∑ i ∈ s, k i) fun p => ∏ i ∈ s, F i p := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih => exact (((a i).mul ih).mono (sum_cons hi).ge).congr fun _ _ => prod_cons hi
theorem pow (a : Q U G d f) (k : ℕ) : Q U G (k * d) fun p => f p ^ k := by
  simpa using v227210 (range k) (k := fun _ => d) fun _ => a
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ} (a : ∀ i j, Q U G d fun p => A p i j) :
    Q U G (Fintype.card n * d) fun p => (A p).det :=
  (v078602 univ fun (σ : Equiv.Perm n) _ => ((v227210 univ fun i => a (σ i) i).mono (by simp)).w040872
    ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr fun _ _ => Matrix.det_apply' _
theorem eval {ν : Type} {ψ : ν → E → ℂ} (a : ∀ i, Q U G d (ψ i)) {P : MvPolynomial ν ℂ} (hP : P.totalDegree ≤ b) :
    Q U G (b * d) fun p => MvPolynomial.eval (fun i => ψ i p) P :=
  (v078602 P.support fun m hm => ((v227210 m.support fun i => (a i).pow (m i)).mono (by
    rw [← sum_mul]; exact Nat.mul_le_mul_right d ((MvPolynomial.le_totalDegree hm).trans hP))).w040872 (P.coeff m)).congr
    fun _ _ => MvPolynomial.eval_eq _ _
theorem le (hG : G ⊆ G') (a : Q U G d f) : Q U G' d f := by
  induction a with
  | const z => exact const z
  | gen k => exact gen (hG k)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ k a => exact a.mono k
  | congr _ k a => exact a.congr k
theorem v185148 {ν : Type} {φ : ν → E → ℂ} (a : Q U (Set.range φ) d f) :
    ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ d ∧ ∀ p ∈ U, f p = MvPolynomial.eval (fun i => φ i p) P := by
  induction a with
  | const z => exact ⟨.C z, by simp, fun _ _ => by simp⟩
  | gen k => obtain ⟨i, rfl⟩ := k; exact ⟨.X i, by simp, fun _ _ => by simp⟩
  | add _ _ a b =>
    obtain ⟨P, h1, h2⟩ := a
    obtain ⟨R, h3, h4⟩ := b
    exact ⟨P + R, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun p hp => by rw [map_add, ← h2 p hp, ← h4 p hp]⟩
  | mul _ _ a b =>
    obtain ⟨P, h1, h2⟩ := a
    obtain ⟨R, h3, h4⟩ := b
    exact ⟨P * R, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun p hp => by
      rw [map_mul, ← h2 p hp, ← h4 p hp]⟩
  | mono _ k a => exact a.imp fun _ h => ⟨h.1.trans k, h.2⟩
  | congr _ k a => exact a.imp fun _ h => ⟨h.1, fun p hp => (k p hp).trans (h.2 p hp)⟩

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem w107538 (op : IsOpen U) (hG : G ⊆ G') (ξ : E) (k : ∀ u ∈ G, AnalyticOnNhd ℂ u U ∧ Q U G' b fun p => fderiv ℂ u p ξ)
    (a : Q U G d f) : AnalyticOnNhd ℂ f U ∧ Q U G' (d + b) fun p => fderiv ℂ f p ξ := by
  induction a with
  | const z => exact ⟨analyticOnNhd_const, (c _ 0).congr fun _ _ => by simp⟩
  | gen h => exact ⟨(k _ h).1, (k _ h).2.mono (by omega)⟩
  | add _ _ a b => exact ⟨a.1.add b.1, (a.2.add b.2).congr fun p hp => by
      rw [fderiv_fun_add (a.1 p hp).differentiableAt (b.1 p hp).differentiableAt]; rfl⟩
  | mul x y a b =>
    refine ⟨a.1.mul b.1, ((((x.le hG).mul b.2).mono (by omega)).add (((y.le hG).mul a.2).mono (by omega))).congr
      fun p hp => ?_⟩
    rw [fderiv_fun_mul (a.1 p hp).differentiableAt (b.1 p hp).differentiableAt]; rfl
  | mono _ h a => exact ⟨a.1, a.2.mono (by omega)⟩
  | congr _ h a =>
    have e := fun p hp => eventuallyEq_of_mem (op.mem_nhds (x := p) hp) h
    exact ⟨fun p hp => (a.1 p hp).congr (e p hp).symm, a.2.congr fun p hp => by rw [(e p hp).fderiv_eq]⟩

theorem v308409 {ξ : E} (a : AnalyticOnNhd ℂ f U ∧ Q U G b fun p => fderiv ℂ f p ξ) (h0 : ∀ p ∈ U, f p ≠ 0)
    (k : (fun p => (f p)⁻¹) ∈ G) :
    AnalyticOnNhd ℂ (fun p => (f p)⁻¹) U ∧ Q U G (1 + 1 + b) fun p => fderiv ℂ (fun p => (f p)⁻¹) p ξ :=
  ⟨a.1.fun_inv h0, ((((gen k).mul (gen k)).mul a.2).w040872 (-1)).congr fun p hp => by
    rw [HasFDerivAt.fderiv (f := fun p => (f p)⁻¹)
      ((hasDerivAt_inv (h0 p hp)).comp_hasFDerivAt p (a.1 p hp).differentiableAt.hasFDerivAt)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring⟩
end Q

variable {n : Type} [DecidableEq n]

def w007973 (A : Option n → Option n → (n → ℂ) → ℂ) : Prop := (∀ i, A none i = A i none) ∧ ∀ i j t (ε : ℂ),
  HasDerivAt (fun x : ℂ => A i none (t + (ε * x) • Pi.single j 1)) (ε * A i (some j) t) 0

theorem w417204 {D : Type} [Fintype D] {A B : Option n → Option n → (n → ℂ) → ℂ} {C C' : D → Option n → Option n → (n → ℂ) → ℂ}
    (a : w007973 A) (b : w007973 B) (c : ∀ d, w007973 (C d)) (c' : ∀ d, w007973 (C' d)) {z : D → ℂ} {K : ℂ} {s : n → ℂ}
    (e : ∀ t, A none none (s + t) * B none none (s - t) * K = ∑ d, z d * (C d none none t * C' d none none t)) (i j : n) :
    (A i j s * B none none s - A i none s * B j none s - A j none s * B i none s + A none none s * B i j s) * K =
      ∑ d, z d * (C d i j 0 * C' d none none 0 + C d i none 0 * C' d j none 0 + C d j none 0 * C' d i none 0 +
        C d none none 0 * C' d i j 0) := by
  have l1 : ∀ k l (m : n) t, HasDerivAt (fun x : ℂ => A k none (s + (t + x • Pi.single m 1)) * B l none (s - (t + x • Pi.single m 1)))
      (A k m (s + t) * B l none (s - t) - A k none (s + t) * B l m (s - t)) 0 := fun k l m t => by
    have := (a.2 k m (s + t) 1).fun_mul (b.2 l m (s - t) (-1))
    simp only [one_mul, neg_mul, neg_smul, zero_smul, neg_zero, add_zero, add_assoc, ← sub_eq_add_neg, sub_sub, mul_neg] at this
    exact this
  have w079641 : ∀ d k l (m : n) t, HasDerivAt (fun x : ℂ => C d k none (t + x • Pi.single m 1) * C' d l none (t + x • Pi.single m 1))
      (C d k m t * C' d l none t + C d k none t * C' d l m t) 0 := fun d k l m t => by
    simpa only [one_mul, zero_smul, add_zero] using ((c d).2 k m t 1).fun_mul ((c' d).2 l m t 1)
  have e1 : ∀ t, (A i none (s + t) * B none none (s - t) - A none none (s + t) * B i none (s - t)) * K =
      ∑ d, z d * (C d i none t * C' d none none t + C d none none t * C' d i none t) := fun t => by
    have := ((l1 none none i t).mul_const K).unique (by
      simp only [e]; exact HasDerivAt.fun_sum fun d _ => (w079641 d none none i t).const_mul (z d))
    simpa only [a.1 (some i), b.1 (some i), (c _).1 (some i), (c' _).1 (some i)] using this
  have := (((l1 i none j 0).fun_sub (l1 none i j 0)).mul_const K).unique (by
    simp only [e1]; exact HasDerivAt.fun_sum fun d _ => ((w079641 d i none j 0).fun_add (w079641 d none i j 0)).const_mul (z d))
  simp only [a.1 (some j), b.1 (some j), (c _).1 (some j), (c' _).1 (some j), add_zero, sub_zero] at this
  rw [show _ * K = _ from Eq.trans (by ring) this]
  exact sum_congr rfl fun d _ => by ring

end w056784.C.w875138
