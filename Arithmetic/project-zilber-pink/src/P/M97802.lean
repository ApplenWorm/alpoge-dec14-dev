import P.M77555
import P.M27141

set_option autoImplicit false
noncomputable section
namespace w175273.G
open Matrix Complex MvPolynomial Filter Topology Metric w581521 w581521.w035694 w581521.w747705 w175273.A w892357
open w810138 (w300491 w613553 w073643 w536605 w890648)
open w810138.w468798 (sym)
open w174642.w484517 (w964983)

theorem w466517 (ch : N.w722121) (w109143 : N.w781405) {D : w063846} {y : ℂ → w295602 D.n ℝ} {Q : ℂ → w427199 D.n ℂ} (ar : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.X)
    (cl : ∀ t ∈ ball (0 : ℂ) 1, w581521.G.w408743 D (y t) (Q t)) (j) : ∃ p q : MvPolynomial _ ℂ, eval (w536605 Q 0) p ≠ 0 ∧
      ∀ t ∈ ball (0 : ℂ) 1, eval (w536605 Q t) p * D.co D.y₀ (y t) j = eval (w536605 Q t) q := by
  have h0 := w237247 D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar t ht)
  let T : w427199 D.n ℂ → w295602 D.n ℂ →ₗ[ℂ] w427199 D.n ℂ × w295602 D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.v132842 D.y₀ * A) ∘ₗ w447472 D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.v132842 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v w573381 => ?_
    rw [← (w762417 (w115063 h0 (k 0 z0).1) w573381).1, ← w617225 ((v233583 w109143 h0 (k 0 z0).1 (k 0 z0).2.1).1 v w573381), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.v132842 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => w005594 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.v132842 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => w005594 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.v132842 D.y₀ - D.pm D.y₀)) 0
  have w717726 : ∀ t, (eval (w536605 Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine ⟨(Matrix.of M).det, ((Matrix.of M).adjugate *ᵥ r) j, ?_, fun t ht => ?_⟩
  · rw [RingHom.map_det, w717726, hS, LinearMap.toMatrix'_id, det_one]
    exact one_ne_zero
  · have w := w115063 h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.v132842 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := w762417 w ((v233583 w109143 h0 (k t ht).1 (k t ht).2.1).2 _ (w639949 (ar t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (w116488 h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (w536605 Q t) ∘ r = (eval (w536605 Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [w717726, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have w694113 := (eval (w536605 Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at w694113
    exact w694113.symm

def v579514 (G : ℕ) : Matrix (Fin G) (w613553 G) ℂ := fromCols 1 0
theorem w466740 {G : ℕ} (S T : w300491 G) : v579514 G * fromRows S T = S := by simp [v579514, fromCols_mul_fromRows]
theorem w830086 {G : ℕ} (S T : w300491 G) : lo G * fromRows S T = T := by simp [lo, fromCols_mul_fromRows]
section
variable {N N' : Type} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
theorem w834045 {p : Matrix N N ℂ} {p' : Matrix N' N' ℂ} {Q} (h : w408743 (fromBlocks p 0 0 p') (fromBlocks 1 0 0 0) Q) :
    ((1 - p) * Q.toBlocks₁₁ = 0 ∧ ∃ u, Q.toBlocks₁₁ * u = p) ∧ (1 - p') * Q.toBlocks₂₂ = 0 ∧ ∃ u, Q.toBlocks₂₂ * u = p' := by
  obtain ⟨⟨h1, u, h2⟩, h3⟩ := h
  rw [← fromBlocks_toBlocks Q] at h1 h2 h3
  rw [← fromBlocks_toBlocks u] at h2
  rw [v777765, ← fromBlocks_zero] at h1
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] at h1 h2 h3
  simp only [h3.2.1, ← h3.2.2.1, Matrix.zero_mul, add_zero, zero_add] at h2
  exact ⟨⟨h1.1, _, h2.1⟩, h1.2.2.2, _, h2.2.2.2⟩
omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem w603864 {m : ℕ} (q : _ → Matrix N N ℂ) (q' : _ → Matrix N' N' ℂ) (z : Fin m → ℂ) :
    w914363 (fun a => fromBlocks (q a) 0 0 (q' a)) z = fromBlocks (w914363 q z) 0 0 (w914363 q' z) := by
  ext (i | i) (k | k) <;> simp [w914363, Matrix.sum_apply]
end
variable {g r L M : ℕ} {B : w892357 g}
def w043532 (x : B.P r) : Matrix (w613553 (g + r) ⊕ Fin B.D.n) (w613553 (g + r) ⊕ Fin B.D.n) ℂ := fromBlocks (w073643 x.1 * lo (g + r)) 0 0 (B.D.v132842 x.2)

theorem w766217 (a : w481439) (x : w037870) {z : ℂ → B.P r} {Q} {n : ℕ} (m : ∀ t ∈ ball (0 : ℂ) 1, (z t).2 ∈ B.D.X) (w499379 : w810138.w750543 fun t => v811181 (z t))
    (ho : w810138.w750543 (w536605 Q)) (cl : ∀ t ∈ ball (0 : ℂ) 1, w408743 (w043532 (z t)) (fromBlocks 1 0 0 0) (Q t)) (rk : w890648 n (w536605 Q)) :
    w890648 n fun t => v811181 (z t) := by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices ∀ j, ∃ p q : MvPolynomial _ ℂ, eval (w536605 Q 0) p ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, eval (w536605 Q t) p * v811181 (z t) j = eval (w536605 Q t) q from
    (a.G.f.w611068 _ _ n _ _ ho w499379 rk).2 fun j => (this j).elim fun p ⟨q, h1, h2⟩ => ⟨.C p * .X - .C q, ⟨0, z0, fun e => h1 (by
      simpa [Polynomial.coeff_C] using congrArg (·.coeff 1) e)⟩, fun t u => by simp [h2 t u]⟩
  rintro (j | j)
  · obtain ⟨u, hu⟩ := (w834045 (cl 0 z0)).1.2
    let K := MvPolynomial ((w613553 (g + r) ⊕ Fin B.D.n) × (w613553 (g + r) ⊕ Fin B.D.n)) ℂ
    let P := fun A : Matrix (Fin (g + r)) (w613553 (g + r)) ℂ => A.map (C : ℂ → K) *
      (of fun i k => MvPolynomial.X (.inl i, .inl k) : w810138.v460876 (g + r) K) * (u * w073643 (0 : w300491 (g + r))).map (C : ℂ → K)
    have e : ∀ t A, (eval (w536605 Q t)).mapMatrix (P A) = A * (Q t).toBlocks₁₁ * (u * w073643 (0 : w300491 (g + r))) := fun t A => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      congr 1
      exacts [congrArg₂ _ (Matrix.ext fun _ _ => eval_C _) (Matrix.ext fun _ _ => eval_X _), Matrix.ext fun _ _ => eval_C _]
    refine ⟨(P (lo (g + r))).det, (P (v579514 (g + r)) * (P (lo (g + r))).adjugate) j.1 j.2, ?_, fun t ht => ?_⟩
    · rw [RingHom.map_det, e, Matrix.mul_assoc, ← Matrix.mul_assoc _ u, hu, Matrix.mul_assoc, w721811, w042562, det_one]
      exact one_ne_zero
    · have c := (w834045 (cl t ht)).1.1
      rw [sub_mul, one_mul, sub_eq_zero] at c
      have c' : (eval (w536605 Q t)).mapMatrix (P (v579514 (g + r))) = (z t).1 * (eval (w536605 Q t)).mapMatrix (P (lo (g + r))) := by
        rw [e, e, ← Matrix.mul_assoc (z t).1, ← Matrix.mul_assoc (z t).1]
        conv_lhs => rw [c, ← Matrix.mul_assoc, ← Matrix.mul_assoc (v579514 (g + r)), ← Matrix.mul_assoc (v579514 (g + r)), w073643, w466740, Matrix.mul_assoc]
      refine Eq.symm (congrFun (congrFun (show (eval (w536605 Q t)).mapMatrix _ = eval (w536605 Q t) (P (lo (g + r))).det • (z t).1 from ?_) j.1) j.2)
      rw [map_mul, c', RingHom.map_adjugate, mul_assoc, mul_adjugate, RingHom.map_det, mul_smul_comm, mul_one]
  · obtain ⟨p, q, h⟩ := w466517 x.ch x.aut (Q := fun t => (Q t).toBlocks₂₂) m (fun t u => (w834045 (cl t u)).2) j
    exact ⟨rename (Prod.map .inr .inr) p, rename (Prod.map .inr .inr) q, by simp only [eval_rename]; exact h⟩

theorem w333150 (a : w481439) (x : w037870) (w079641 : w968803) (G : w551701 B r L M) {l : B.L r} {y} (w831843 : w496948 l y) :
    ∃ (q : _ → v783488.v460876 G.w281695 ℂ) (η : v783488.w541248 G.w281695 → Fin (w457948 l y) → ℂ) (R : v783488.w541248 G.w281695 → v783488.v460876 G.w281695 ℂ),
      (∀ w, fromBlocks 1 0 0 0 * w914363 q w = w914363 q w * fromBlocks 1 0 0 0) ∧ (∀ z ∈ B.X r, ∀ w, (1 - w043532 z) * w914363 q w = 0 → z ∈ v460018 l y) ∧
      ∀ v ∈ G.w281695.X, G.v749107 v ∈ v460018 l y → (AnalyticAt ℂ η v ∧ w964983 R v) ∧ (1 - w043532 (G.v749107 v)) * w914363 q (η v) = 0 ∧
        w914363 q (η v) * R v * w043532 (G.v749107 v) = w043532 (G.v749107 v) := by
  obtain ⟨⟨Ω, Φ, op, -, m0, e0, im, w464246, w729444, Ξ, b, h⟩, -⟩ := w079641 g r B l y w831843
  generalize w457948 l y = m at *
  have w686601 : v460018 l y ⊆ B.X r := fun z u => ⟨u.1.1, ((B.w938532.2.1 _ _).1 u.2.1).2⟩
  have w362432 := w686601 (im.le ⟨0, m0, e0⟩)
  have o := w362432.2
  have w506766 := (a.l.w751528 g r _ w362432.1).1.isUnit
  generalize w228282.w676138 y.1 = F at h w506766
  let Λ₀ := (Fintype.linearCombination ℂ (M := Fin (g + r) → Fin (g + r) → ℂ) Ξ).prod (Fintype.linearCombination ℂ b)
  replace h : ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔ (∃ k : w300491 (g + r), k.det ≠ 0 ∧ w073643 z.1 * k = F * fromRows (1 : w300491 (g + r)) (of (Λ₀ w).1)) ∧
    B.D.co y.2 z.2 = (Λ₀ w).2 := h
  obtain ⟨Λ, hΛ⟩ := Λ₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e => w729444 0 m0
    ((HasDerivAt.unique ((w464246 0 m0).differentiableAt.hasFDerivAt.hasLineDerivAt w) ((hasDerivAt_const _ (v811181 y)).congr_of_eventuallyEq
      (.of_forall fun t => congrArg v811181 ((h _ y w362432).2 (by
        simpa only [map_add, map_smul, e, smul_zero, add_zero] using (h 0 y w362432).1 ⟨m0, e0⟩)).2))).trans (map_zero _).symm))
  have pm : ∀ w, B.D.pm y.2 *ᵥ (Λ₀ w).2 = (Λ₀ w).2 := fun w => by
    obtain ⟨t, t1, t0⟩ := (((((continuous_id.smul continuous_const).tendsto' (0 : ℂ) _ (zero_smul _ w)).eventually (op.mem_nhds m0)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    replace t1 : t • w ∈ Ω := t1
    have u := w686601 (im.le ⟨_, t1, rfl⟩)
    have := (((x.ch B.D).1 _ o).2 _ u.2).1
    rw [((h _ _ u).1 ⟨t1, rfl⟩).2, map_smul, Prod.smul_snd, mulVec_smul] at this
    exact smul_right_injective _ t0 this
  obtain ⟨q, eq⟩ : ∃ q, ∀ w, w914363 q w = fromBlocks (F * fromRows (1 : w300491 (g + r)) (of (Λ₀ w).1) * lo (g + r)) 0 0 (B.D.e2 (Λ₀ w).2 * B.D.v132842 y.2) :=
    ⟨_, fun w => (w603864 (fun a => a.2.elim (a.1.elim (F * fromRows (1 : w300491 (g + r)) (0 : w300491 (g + r)) * lo (g + r)) fun i => F * fromRows (0 : w300491 (g + r)) (Ξ i) * lo (g + r)) fun _ => 0)
      (fun a => a.1.elim (a.2.elim (B.D.v132842 y.2) fun _ => 0) fun i => a.2.elim (ad B.D.L ℂ (b i) * B.D.v132842 y.2) fun j =>
        (2 : ℂ)⁻¹ • (ad B.D.L ℂ (b i) * ad B.D.L ℂ (b j) * B.D.v132842 y.2)) w).trans (by
      rw [show of (Λ₀ w).1 = ∑ i, w i • Ξ i from rfl, show fromRows (1 : w300491 (g + r)) (∑ i, w i • Ξ i) =
        fromRows 1 0 + ∑ i, w i • fromRows 0 (Ξ i) by ext (i | i) k <;> simp [Matrix.sum_apply],
        show (Λ₀ w).2 = ∑ i, w i • b i from rfl, w063846.e2, w581521.L.w963047, sq, Finset.sum_mul_sum]
      simp only [w914363, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
        Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, w758509, smul_mul_smul_comm, add_mul, Finset.sum_mul, Finset.smul_sum,
        add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add, mul_comm (w _) (w _)])⟩
  let A := fun v : v783488.w541248 G.w281695 => F⁻¹ * w073643 (G.v749107 v).1
  refine ⟨q, fun v => Λ (of.symm (lo (g + r) * A v * (v579514 (g + r) * A v)⁻¹), B.D.co y.2 (G.v749107 v).2), fun v => fromBlocks (w073643 (0 : w300491 (g + r)) * (v579514 (g + r) * A v) * lo (g + r)) 0 0
    (B.D.e2 (-B.D.co y.2 (G.v749107 v).2)), fun w => by rw [eq, w687994, w687994, one_mul, mul_one, zero_mul, mul_zero],
    fun z hz w e => im.le ⟨w, (h w z hz).2 ?_⟩, fun v w573381 u => ?_⟩
  · rw [eq, w043532, v777765, w687994, ← fromBlocks_zero, fromBlocks_inj, sub_mul, one_mul, sub_eq_zero] at e
    obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hz.2
    have e1 := congrArg (· * w073643 (0 : w300491 (g + r))) e.1.symm
    simp only [Matrix.mul_assoc, w721811, Matrix.mul_one] at e1
    refine ⟨⟨_, (isUnit_det_of_left_inverse (B := v579514 (g + r) * (F⁻¹ * w073643 z.1)) ?_).ne_zero, e1⟩, neg_add_eq_zero.1 ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ w506766, w466740]
    have p2 : B.D.pm y.2 *ᵥ (-B.D.co y.2 z.2 + (Λ₀ w).2) = -B.D.co y.2 z.2 + (Λ₀ w).2 := by rw [mulVec_add, mulVec_neg, p, pm]
    refine inj o p2 fun v w573381 => ?_
    have k := (v233583 x.aut o p t).2 _ (w639949 hz.2 e.2.2.2 v)
    rw [← mulVec_mulVec, w617225 w573381, mulVec_mulVec, ← w633736 o (w115063 o p).v480196 (w115063 o (pm w))] at k
    rw [← (w762417 (w115063 o p2) w573381).2, sub_mulVec, sub_mulVec, one_mulVec, w617225 k, k.pm rfl, sub_self, sub_zero]
  obtain ⟨w, hw⟩ := im.ge u
  obtain ⟨⟨k, -, e1⟩, e2⟩ := (h w _ (w686601 u)).1 hw
  have w694113 : A v * k = fromRows (1 : w300491 (g + r)) (of (Λ₀ w).1) := by rw [Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ w506766]
  have w033666 : v579514 (g + r) * A v * k = 1 := by rw [Matrix.mul_assoc, w694113, w466740]
  have w435247 : w964983 A v := (w964983.const _).mul fun i k => i.rec (fun i => w810138.w468798.w339855 (w128548 _ v) i k) fun _ => analyticAt_const
  have ac : AnalyticAt ℂ (fun v => B.D.co y.2 (G.v749107 v).2) v := w160093 _ (w341602 x.ch x.aut x.w059429 G.c o w573381.2)
  have hy := (w686601 u).2
  obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hy
  refine ⟨⟨((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp ((((w964983.const (lo (g + r))).mul w435247).mul (((w964983.const _).mul w435247).v308409
    (isUnit_det_of_right_inverse w033666).ne_zero)).v361912.prod ac), ?_⟩, ?_⟩
  · rintro (i | i) (k | k)
    exacts [((w964983.const _).mul ((w964983.const _).mul w435247)).mul (w964983.const _) i k, analyticAt_const, analyticAt_const, w559466 ac.neg i k]
  beta_reduce
  rw [inv_eq_right_inv w033666, Matrix.mul_assoc (lo (g + r)), w694113, w830086, show Λ (of.symm (of (Λ₀ w).1), _) = w from (congrArg (fun s => Λ (_, s)) e2).trans
    (LinearMap.congr_fun hΛ w), eq, ← e1, ← e2, w043532, v777765, w687994, w687994, w687994, ← fromBlocks_zero, fromBlocks_inj, fromBlocks_inj]
  refine ⟨⟨by simp only [sub_mul, one_mul, Matrix.mul_assoc, w042562, sub_self], rfl, rfl, ext_iff_mulVec.2 fun u => ?_⟩, ?_, rfl, rfl,
    ext_iff_mulVec.2 fun u => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, w617225 ((v233583 x.aut o p t).1 _ (w624273 o u)), sub_self, zero_mulVec]
  · generalize v579514 (g + r) * A v = k' at w033666
    simp only [Matrix.mul_assoc, w042562]
    rw [← Matrix.mul_assoc k, mul_eq_one_comm.1 w033666, Matrix.one_mul]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w617225 ((v233583 x.aut o p t).2 _ (w624273 hy u)), mulVec_mulVec,
      (w116488 o (w115063 o p)).2, one_mulVec]
end w175273.G
