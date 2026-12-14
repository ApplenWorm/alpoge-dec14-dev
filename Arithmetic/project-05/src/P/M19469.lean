module
public import P.M11438

@[expose] public section

noncomputable section
namespace w439130.V.v878938
open w313156 w351061 NumberField Height MvPolynomial Module

namespace v249888

variable {K F : Type} [Field K] [Field F]

def w271602 (z : v294081 K F) (y : K) (y' : F) : Prop := ∃ h : y ∈ z.A, z.φ ⟨y, h⟩ = y'

variable {z : v294081 K F}

theorem w271602.v850030 (a : z.A) : w271602 z a (z.φ a) := ⟨a.2, rfl⟩

theorem w271602.v994837 {y : K} {y' : F} (h : w271602 z y y') : z.val y = y' := by
  obtain ⟨hy, rfl⟩ := h
  unfold v294081.val
  simp [hy]

theorem w271602.v498551 {y : K} {y' y'' : F} (h : w271602 z y y') (e : y' = y'') : w271602 z y y'' :=
  e ▸ h

theorem w271602.v500185 {y' : F} (h : w271602 z 0 y') : y' = 0 := by
  obtain ⟨h0, rfl⟩ := h
  have e : (⟨0, h0⟩ : z.A) = 0 := rfl
  rw [e, map_zero]

theorem w271602.add {a b : K} {a' b' : F} (ha : w271602 z a a') (hb : w271602 z b b') :
    w271602 z (a + b) (a' + b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.add_mem ha hb, map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem w271602.v121055 {a b : K} {a' b' : F} (ha : w271602 z a a') (hb : w271602 z b b') :
    w271602 z (a - b) (a' - b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.sub_mem ha hb, map_sub z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem w271602.mul {a b : K} {a' b' : F} (ha : w271602 z a a') (hb : w271602 z b b') :
    w271602 z (a * b) (a' * b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.mul_mem ha hb, map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem w271602.v456241 (n : ℤ) : w271602 z (n : K) (n : F) := by
  simpa using w271602.v850030 (z := z) (n : z.A)

theorem w271602.natCast (n : ℕ) : w271602 z (n : K) (n : F) := by
  simpa using w271602.v850030 (z := z) (n : z.A)

theorem w271602.v308409 {a : K} {a' : F} (ha : w271602 z a a') (hi : a⁻¹ ∈ z.A) : w271602 z a⁻¹ a'⁻¹ := by
  refine ⟨hi, ?_⟩
  obtain ⟨ha, rfl⟩ := ha
  by_cases h0 : a = 0
  · have e1 : (⟨a, ha⟩ : z.A) = 0 := Subtype.ext h0
    have e2 : (⟨a⁻¹, hi⟩ : z.A) = 0 := Subtype.ext (by simp [h0])
    rw [e1, e2, map_zero, inv_zero]
  · have e : (⟨a⁻¹, hi⟩ : z.A) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, e, map_one])

theorem w271602.v078602 {ι : Type} (s : Finset ι) {a : ι → K} {a' : ι → F} (h : ∀ i, w271602 z (a i) (a' i)) :
    w271602 z (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w271602.v850030 (z := z) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem w271602.det {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K} {M' : Matrix n n F}
    (h : ∀ i j, w271602 z (M i j) (M' i j)) : w271602 z M.det M'.det := by
  choose hm w573381 using h
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hm i j⟩
  have e1 : ((N.det : z.A) : K) = M.det := by
    rw [show ((N.det : z.A) : K) = z.A.subtype N.det from rfl, RingHom.map_det]
    congr 1
  have e2 : z.φ N.det = M'.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact w573381 i j
  have h := w271602.v850030 (z := z) N.det
  rwa [e2, e1] at h

theorem w271602.aeval {ι : Type} {X : ι → K} {x : ι → F} (hX : ∀ l, w271602 z (X l) (x l))
    (p : MvPolynomial ι ℤ) : w271602 z (aeval X p) (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using w271602.v456241 (z := z) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (hX l)

theorem w936188 [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (Y : ι → K)
    (p : MvPolynomial ι ℤ) : D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) = aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) = Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun l _ => by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

theorem w228253 [CharZero K] (D : Derivation ℚ K K) (c : ℕ) {p q : K} {p' q' dp dq : F} (hp : w271602 z p p')
    (hq : w271602 z q q') (w751579 : q⁻¹ ∈ z.A) (w350140 : w271602 z (D p) dp) (w877104 : w271602 z (D q) dq)
    (hu : (p / q + c)⁻¹ ∈ z.A) :
    w271602 z (D (p / q + c) / (p / q + c)) ((dp * q' - p' * dq) / q' ^ 2 / (p' / q' + c)) := by
  have hu' : w271602 z (p / q + c) (p' / q' + c) := by
    simp only [div_eq_mul_inv]
    exact (hp.mul (hq.v308409 w751579)).add (w271602.natCast c)
  have e : D (p / q + c) / (p / q + c) = q⁻¹ * q⁻¹ * (q * D p - p * D q) * (p / q + c)⁻¹ := by
    rw [map_add, D.leibniz_div, D.map_natCast, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact ((((hq.v308409 w751579).mul (hq.v308409 w751579)).mul ((hq.mul w350140).v121055 (hp.mul w877104))).mul (hu'.v308409 hu)).v498551
    (by ring)

theorem w103525 (S : System) {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.v724991 x v) (s : S.σ)
    (w : S.σ ⊕ S.ν → F) (h1 : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (h2 : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0) : w = v s := by
  obtain ⟨-, w557112, hv1, w291978⟩ := hx
  set δ : S.ν → F := fun j => w (.inr j) - v s (.inr j) with hδ
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).mulVec δ = 0 := by
    funext i
    have e1 := h2 i
    have e2 := w291978 s i
    rw [Fintype.sum_sum_type] at e1 e2
    simp only [h1] at e1
    simp only [hv1] at e2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hδ]
    rw [Finset.sum_congr rfl fun j _ => (by ring : aeval x (pderiv (.inr j) (S.ρ i)) * (w (.inr j) - v s (.inr j)) =
      w (.inr j) * aeval x (pderiv (.inr j) (S.ρ i)) - v s (.inr j) * aeval x (pderiv (.inr j) (S.ρ i))),
      Finset.sum_sub_distrib]
    linear_combination e1 - e2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero w557112 hmul
  funext l
  cases l with
  | inl t => rw [h1, hv1]
  | inr j => exact sub_eq_zero.1 (congrFun h0 j)

def v812463 {S : System} {lead : S.B → S.σ} (M : S.v827334 lead) (k : S.Frame) (i : Fin M.P.n) : M.P.K :=
  S.w794167 lead M.X k (M.free i)

end v249888

open v249888

theorem w568285 : w064094 := by
  intro w737560 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := w737560 M.P
    {k : S.Frame // (∀ i, v812463 M k i ≠ 0) ∧ M.P.w965591 (v812463 M k) ≠ 0} (fun k => v812463 M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.w107538 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (v812463 M p.1 p.2)⁻¹), fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d (Set.mem_univ d)
  refine ⟨C, ?_⟩
  intro F _ _ hd x v z hx _ hG hq hX a b ha hb
  have w221785 : ∀ l, w271602 z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have w701051 : ∀ j l, M.P.w107538 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.w107538 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (v812463 M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (v812463 M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have w197245 : ∀ j l, w271602 z (M.P.w107538 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, w701051 j l⟩) = v (M.free j).1 := by
      refine w103525 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, w701051 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, w701051 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have w573381 := w271602.v078602 Finset.univ fun l =>
          (w271602.aeval w221785 (pderiv l (S.ρ i))).mul (w271602.v850030 (z := z) ⟨_, w701051 j l⟩)
        rw [← w936188, M.zero i, map_zero] at w573381
        rw [← w573381.v500185]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨w701051 j l, congrFun hw l⟩
  have hU : ∀ k i, w271602 z (v812463 M k i) (S.w794167 lead x k (M.free i)) := by
    intro k i
    simp only [v812463, System.w794167, div_eq_mul_inv]
    exact ((w221785 _).mul ((w221785 _).v308409 (hinv _))).add (w271602.natCast _)
  have w513829 : ∀ k, w271602 z (M.P.w965591 (v812463 M k)) (S.w105166 lead x v k) := by
    intro k
    have h := w271602.det (z := z) (M := Matrix.of fun i j => M.P.w107538 j (v812463 M k i) / v812463 M k i)
      fun i j => w228253 (M.P.w107538 j) (k.2.2 (M.free i) : ℕ) (w221785 _) (w221785 _) (hinv _) (w197245 j _)
        (w197245 j _) (hUinv k i)
    refine h.v498551 ?_
    rw [System.w105166, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have w847363 : ∀ k, (S.w105166 lead x v k ≠ 0 ∧ ∀ t, S.w794167 lead x k t ≠ 0) →
      (∀ i, v812463 M k i ≠ 0) ∧ M.P.w965591 (v812463 M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.v500185
    · have h := w513829 k
      rw [h0] at h
      exact h.v500185
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, w847363 _ (ha w)⟩) (fun w => ⟨b w, w847363 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold w449595
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(w513829 (a w)).v994837]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.w794167 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (v812463 M (b w) i)) ≠ 1 := by
      have w573381 : ∀ i, z.val (v812463 M (b w) i) = S.w794167 lead x (b w) (M.free i) := fun i => (hU (b w) i).v994837
      simp only [w573381]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(w513829 (b w)).v994837]
    by_cases h : ∃ t, w (S.w794167 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end w439130.V.v878938
