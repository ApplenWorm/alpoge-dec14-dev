import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w391531

open MvPolynomial

section
variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
  [Algebra B k] [IsScalarTower A B k] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def v080867 : MvPolynomial (Fin (n + 1)) A →ₐ[A] k :=
  (IsScalarTower.toAlgHom A B k).comp (aeval P.val)

lemma w297772 (p : MvPolynomial (Fin (n + 1)) A) :
    v080867 P p = algebraMap B k (aeval P.val p) := rfl

def w578634 (z : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) A →ₗ[A] k :=
  ∑ j, z j • ((v080867 (k := k) P).toLinearMap ∘ₗ (pderiv (R := A) j).toLinearMap)

lemma w593970 (z : Fin (n + 1) → k) (p : MvPolynomial (Fin (n + 1)) A) :
    w578634 P z p = ∑ j, z j * v080867 P (pderiv j p) := by
  simp [w578634, smul_eq_mul]

lemma w998758 (z : Fin (n + 1) → k) (p q : MvPolynomial (Fin (n + 1)) A) :
    w578634 P z (p * q) = v080867 P p * w578634 P z q + v080867 P q * w578634 P z p := by
  simp only [w593970, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma w651278 (a : Fin n) : v080867 (k := k) P (P.relation a) = 0 := by
  simp [w297772]

lemma w525931 {z : Fin (n + 1) → k} (hz : ∀ a, w578634 P z (P.relation a) = 0)
    (p : MvPolynomial (Fin (n + 1)) A) (hp : aeval P.val p = 0) : w578634 P z p = 0 := by
  have hmem : p ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp [map_sum, w998758, hz, w651278]

lemma w115748 {z : Fin (n + 1) → k} (hz : ∀ a, w578634 P z (P.relation a) = 0)
    {p q : MvPolynomial (Fin (n + 1)) A} (h : aeval P.val p = aeval P.val q) :
    w578634 P z p = w578634 P z q := by
  have := w525931 P hz (p - q) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

def w107538 (z : Fin (n + 1) → k) (hz : ∀ a, w578634 P z (P.relation a) = 0) :
    Derivation A B k where
  toFun b := w578634 P z (P.σ b)
  map_add' b c := by
    rw [← map_add]
    exact w115748 P hz (by simp)
  map_smul' a b := by
    rw [RingHom.id_apply, ← map_smul]
    exact w115748 P hz (by simp [map_smul])
  map_one_eq_zero' := by
    change w578634 P z (P.σ 1) = 0
    rw [w115748 P hz (q := 1) (by simp)]
    simp [w593970]
  leibniz' a b := by
    change w578634 P z (P.σ (a * b)) = a • w578634 P z (P.σ b) + b • w578634 P z (P.σ a)
    rw [w115748 P hz (q := P.σ a * P.σ b) (by simp), w998758]
    simp [w297772, Algebra.smul_def]

lemma w230527 (z : Fin (n + 1) → k) (hz : ∀ a, w578634 P z (P.relation a) = 0)
    (m : Fin (n + 1)) : w107538 P z hz (P.val m) = z m := by
  change w578634 P z (P.σ (P.val m)) = z m
  rw [w115748 P hz (q := MvPolynomial.X m) (by simp), w593970]
  simp [pderiv_X, Pi.single_apply]

lemma w246917 (δ : Derivation A B B)
    (hP : ∀ p, δ (aeval P.val p) = aeval P.val (w094155 P.relation p))
    (hk : ∀ b, algebraMap B k (δ b) = 0) (i : Fin (n + 1)) :
    ∃ z : Fin (n + 1) → k, z ≠ 0 ∧ z i = 0 ∧ ∀ a, w578634 P z (P.relation a) = 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    Matrix.of fun a b =>
      pderiv b (Fin.cons (α := fun _ => _) (MvPolynomial.X i) P.relation a) with hM
  have w557112 : ((v080867 (k := k) P).toRingHom.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det (v080867 (k := k) P).toRingHom M]
    have h := hk (aeval P.val (MvPolynomial.X (R := A) i))
    rw [hP] at h
    exact h
  obtain ⟨z, w333658, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 w557112
  refine ⟨z, w333658, ?_, fun a => ?_⟩
  · have h0 := congrFun hz 0
    simpa [Matrix.mulVec, dotProduct, hM, pderiv_X, Pi.single_apply] using h0
  · have ha := congrFun hz a.succ
    simp only [Matrix.mulVec, dotProduct, hM, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cons_succ, Pi.zero_apply] at ha
    rw [w593970, ← ha]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end w391531

theorem w391531 : w762088 := by
  intro _ A B _ _ _ δ hδ k _ _ _ _ hk
  obtain ⟨n, P, hP⟩ := hδ
  obtain ⟨z, w333658, -, hz⟩ := w391531.w246917 P δ hP hk 0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w333658
  obtain ⟨w, hw0, w192477, hw⟩ := w391531.w246917 P δ hP hk j
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hw0
  refine ⟨w391531.w107538 P z hz, w391531.w107538 P w hw, P.val j, P.val l, ?_⟩
  rw [w391531.w230527, w391531.w230527, w391531.w230527, w391531.w230527, w192477,
    mul_zero]
  exact mul_ne_zero hj hl

end w439130.w285463.v861911
