module
public import P.M98458
public import P.M66300

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

section Valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem w373482 (Q : v921748 k K) (c : k) : Q.1 (algebraMap k K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (Q.2.2 c hc).le

private theorem w216058 {Q : v921748 k K} {a : K} (ha : Q.1 a ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    Q.1 (a ^ m) ≤ Q.1 a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [map_pow, pow_succ]
  exact mul_le_of_le_one_left' (pow_le_one' ha m)

private theorem w870455 {Q : v921748 k K} {a : K} (ha : 1 < Q.1 a) : Q.1 a⁻¹ < 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine lt_of_not_ge fun hs => ?_
  have h1 := le_mul_of_one_le_left' (b := Q.1 a⁻¹) (a := Q.1 a) hs
  rw [← map_mul, inv_mul_cancel₀ ha0, map_one] at h1
  exact absurd ha (not_lt.2 h1)

private theorem w625898 (Q : v921748 k K) {n : ℕ} {f : ℕ → K} {t : K}
    (w044520 : f n = 1) (hf : ∀ j ≤ n, Q.1 (f j) ≤ 1) (w029106 : Q.1 (f 0) = 1)
    (ht : ∑ j ∈ Finset.range (n + 1), f j * t ^ j = 0) : Q.1 t = 1 := by
  have hle : Q.1 t ≤ 1 := by
    refine le_of_not_gt fun hlt => ?_
    have w846707 : t ≠ 0 := by
      rintro rfl
      simp at hlt
    have hs := w870455 hlt
    have e : ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) = -1 := by
      have h2 := congrArg (· * t⁻¹ ^ n) ht
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_range_succ, w044520, one_mul, ← mul_pow, mul_inv_cancel₀ w846707, one_pow] at h2
      have e2 : ∑ j ∈ Finset.range n, f j * t ^ j * t⁻¹ ^ n = ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
        rw [hm, show j + m + 1 - j = m + 1 by omega, show j + m + 1 = j + (m + 1) by ring, pow_add, ← mul_assoc,
          mul_assoc (f j), ← mul_pow, mul_inv_cancel₀ w846707, one_pow, mul_one]
      rw [← e2]
      linear_combination h2
    have w242314 : Q.1 (∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [map_mul]
      exact (mul_le_of_le_one_left' (hf j hj.le)).trans_lt ((w216058 hs.le (by omega)).trans_lt hs)
    rw [e, Valuation.map_neg, map_one] at w242314
    exact lt_irrefl _ w242314
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have e : f 0 = -∑ j ∈ Finset.range n, f (j + 1) * t ^ (j + 1) := by
    rw [Finset.sum_range_succ'] at ht
    simp only [pow_zero, mul_one] at ht
    linear_combination ht
  have h0 : Q.1 (f 0) < 1 := by
    rw [e, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hf (j + 1) (by omega))).trans_lt
      ((w216058 hle (by omega)).trans_lt hlt)
  rw [w029106] at h0
  exact lt_irrefl _ h0

private theorem w309375 {n : ℕ} {f : ℕ → K} {a u W : K} (hu : u ≠ 0) (hW : W ≠ 0)
    (h : ∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j) = 0) :
    ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j = 0 := by
  have e : ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j =
      (∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j)) / (u * W) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [Nat.add_sub_cancel_left, div_pow, mul_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hW) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hW)))
        (pow_ne_zero _ (mul_ne_zero hu hW))]
    ring
  rw [e, h, zero_div]

private theorem w876195 (Q : v921748 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d - algebraMap k K (p.coeff d)) < 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi := w870455 hx
  have e : aeval x p / x ^ d - algebraMap k K (p.coeff d) =
      ∑ i ∈ Finset.range d, algebraMap k K (p.coeff i) * x⁻¹ ^ (d - i) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, add_div, Finset.sum_div]
    simp only [Algebra.smul_def]
    rw [mul_div_assoc, div_self (pow_ne_zero _ hx0), mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [hm, show i + m + 1 - i = m + 1 by omega, inv_pow, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ hx0) (pow_ne_zero _ hx0)]
    ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun i hi' => ?_
  have := Finset.mem_range.1 hi'
  rw [map_mul]
  exact (mul_le_of_le_one_left' (w373482 Q _)).trans_lt
    ((w216058 hi.le (by omega)).trans_lt hi)

private theorem w319895 (Q : v921748 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d) ≤ 1 := by
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d))]
  exact Q.1.map_add_le (w876195 Q hx hp).le (w373482 Q _)

private theorem w344979 (Q : v921748 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : p.coeff d ≠ 0) : Q.1 (aeval x p / x ^ d) = 1 := by
  have h1 : Q.1 (algebraMap k K (p.coeff d)) = 1 := Q.2.2 _ hc
  have h := (w876195 Q hx hp).trans_eq h1.symm
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d)), Q.1.map_add_eq_of_lt_right h, h1]

end Valuation

private abbrev w201712.w499625 {s : w119141} {k : Type} [Field k] [IsAlgClosed k] (b : w201712 s k)
    (C : w478571 b.core) (c : s.σ.Γ) : Fin 3 → C.K :=
  s.σ.w462496 C.ξ C.υ (v088177.w399135 b.core) (v088177.w872776 b.core) c

private theorem w520326 (s : w119141) : 0 < s.σ.w095456 := by
  have := s.σ.two_le
  unfold v088177.w095456
  omega

variable {s : w119141} {k : Type} [Field k] [IsAlgClosed k] {b : w201712 s k} {P : w001041 k} {A B : s.σ.Γ}
  {e : ℕ} (h : P.w776169 b A B e) (C : w478571 b.core)

private theorem w046650 (A : s.σ.Γ) : ∃ lam : C.K, lam ≠ 0 ∧ ∀ c j,
    aevalAeval (b.w612997 C A) (b.w202729 C A) (b.w136368 A (s.σ.s c j)) = b.w499625 C c j * lam := by
  have hpc := C.w630916.tov420879.w915059
  have hD : w093574 k C.ξ (b.w612997 C A) ≠ 0 := (w646193 (b.w605801 C)).1 (hpc.w346957 A)
  have hg := b.w340678 C A
  refine ⟨aevalAeval (b.w612997 C A) (b.w202729 C A) (derivative (b.w399135 A)) ^ (4 * s.σ.w095456) /
    w093574 k C.ξ (b.w612997 C A) ^ 4, div_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hD), fun c j => ?_⟩
  have w573381 := C.w630916.value A (s.σ.s c j)
  simp only [v088177.w000012, s.σ.w778034] at w573381
  have e : b.w499625 C c j = s.σ.w598524 C.ξ C.υ (v088177.w399135 b.core) (v088177.w872776 b.core) A 4
      (b.w136368 A (s.σ.s c j)) := w573381
  rw [e, v088177.w598524, w916766]
  field_simp

private theorem w947620 {Q : v921748 k C.K} {z : C.K} (hz : w279540 (((4 : ℕ) : ℤ) • w963748 k C.ξ) z Q)
    (w573381 : Q.1 (w984198 (b.w499625 C B) (b.w399135 B)) = Q.1 z ^ s.σ.w095456) :
    w966096 (b.w612997 C B) (b.w202729 C B) (b.w399135 B) Q := by
  refine ((C.w630916.w667821 B).w476935 Q).1 ?_
  unfold w279540 at hz ⊢
  rw [w573381, hz, C.w630916.natDegree_eq B, ← WithZero.exp_nsmul]
  congr 1

include h

private theorem w001041.w776169.v293834 {w : C.K} (hw : w ≠ 0) :
    ∑ j ∈ Finset.range (s.σ.w095456 + 1), aeval (b.w612997 C A) (P.χ.coeff j) / (w ^ s.σ.w095456) ^ (s.σ.w095456 - j) *
      (w984198 (b.w499625 C B) (b.w399135 B) / (b.w499625 C A 0 * w) ^ s.σ.w095456) ^ j = 0 := by
  obtain ⟨lam, w605702, w107972⟩ := w046650 C A
  have hpc := C.w630916.tov420879.w915059
  have hp := b.w717078 C A
  have hB0 : b.w499625 C B 0 ≠ 0 := (C.w630916.w667821 B).v915263.1
  have w671926 : b.w499625 C A 0 ≠ 0 := (C.w630916.w667821 A).v915263.1
  have hu : b.w612997 C B * aevalAeval (b.w612997 C A) (b.w202729 C A) (b.w136368 A (s.σ.s B 0)) =
      aevalAeval (b.w612997 C A) (b.w202729 C A) (b.w136368 A (s.σ.s B 1)) := by
    rw [w107972, w107972]
    change b.w499625 C B 1 / b.w499625 C B 0 * _ = _
    field_simp
  have w573381 : b.w202729 C B * aevalAeval (b.w612997 C A) (b.w202729 C A) (b.w136368 A (s.σ.s B 0)) =
      aevalAeval (b.w612997 C A) (b.w202729 C A) (b.w136368 A (s.σ.s B 2)) := by
    rw [w107972, w107972]
    change b.w499625 C B 2 / b.w499625 C B 0 * _ = _
    field_simp
  have w920755 : aevalAeval (b.w612997 C A) (b.w202729 C A) (s.σ.w673880 b.w399135 (b.w136368 A) B) =
      aevalAeval (b.w612997 C A) (b.w202729 C A) (b.w136368 A (s.σ.s B 0)) ^ (s.σ.w095456 - 1) *
        aevalAeval (b.w612997 C B) (b.w202729 C B) (derivative (b.w399135 B)) :=
    v088177.w561856 hu w573381 (hpc.w639936 B).v367928
  obtain ⟨r, hr⟩ := h.eqn
  have e0 : aevalAeval (b.w612997 C A) (b.w202729 C A) (b.w399135 A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr] at e0
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, w920755, w107972, pow_mul] at e0
  have e1 := w309375 (W := w ^ s.σ.w095456) (pow_ne_zero _ (mul_ne_zero w671926 w605702)) (pow_ne_zero _ hw) e0
  refine (congrArg (fun t => ∑ j ∈ Finset.range (s.σ.w095456 + 1), aeval (b.w612997 C A) (P.χ.coeff j) /
    (w ^ s.σ.w095456) ^ (s.σ.w095456 - j) * t ^ j) ?_).trans e1
  rw [w984198, hpc.natDegree_eq B]
  obtain ⟨m, hm⟩ : ∃ m, s.σ.w095456 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (w520326 s)).symm⟩
  rw [hm, Nat.add_sub_cancel]
  field_simp
  ring

theorem w001041.w776169.w826018 {Q : v921748 k C.K} (hx : Q.1 (b.w612997 C A) ≤ 1)
    (hn : Q.1 (aeval (b.w612997 C A) P.n) = 1) : w966096 (b.w612997 C A) (b.w202729 C A) (b.w399135 A) Q := by
  have hp := b.w717078 C A
  have hy : Q.1 (b.w202729 C A) ≤ 1 := w001267 Q hp.monic hp.aeval_eq_zero hx
  obtain ⟨r, hr⟩ := h.polar
  have e0 : aevalAeval (b.w612997 C A) (b.w202729 C A) (b.w399135 A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr, map_sub, map_mul, map_pow, aevalAeval_C, sub_eq_zero] at e0
  refine ⟨hx, le_antisymm (w090161 Q hx hy _) (not_lt.1 fun hlt => ?_)⟩
  have h1 : Q.1 (aevalAeval (b.w612997 C A) (b.w202729 C A) (derivative (b.w399135 A)) ^ s.σ.w095456 *
      aevalAeval (b.w612997 C A) (b.w202729 C A) P.w826713) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (w090161 Q hx hy _)).trans_lt
      ((w216058 hlt.le (w520326 s).ne').trans_lt hlt)
  rw [e0, hn] at h1
  exact lt_irrefl _ h1

theorem w001041.w776169.w733816 (he : 0 < e) {Q : v921748 k C.K}
    (hQ : ¬(Q.1 (b.w612997 C A) ≤ 1 ∧ Q.1 (aeval (b.w612997 C A) P.n) = 1)) :
    w966096 (b.w612997 C B) (b.w202729 C B) (b.w399135 B) Q := by
  have hA := C.w630916.w667821 A
  have w671926 : b.w499625 C A 0 ≠ 0 := hA.v915263.1
  have w044520 : aeval (b.w612997 C A) (P.χ.coeff s.σ.w095456) = 1 := by rw [h.w942209.1, map_one]
  by_cases hx : Q.1 (b.w612997 C A) ≤ 1
  · have hreg : ∀ p : k[X], Q.1 (aeval (b.w612997 C A) p) ≤ 1 := fun p => by
      simpa only [aevalAeval_C] using w090161 Q hx hx (Polynomial.C p)
    have hnx : Q.1 (aeval (b.w612997 C A) P.n) < 1 := lt_of_le_of_ne (hreg _) fun e => hQ ⟨hx, e⟩
    obtain ⟨r, hr⟩ := h.w096180
    have e1 := congrArg (aeval (b.w612997 C A)) hr
    rw [map_sub, map_one, map_mul, map_mul, map_pow] at e1
    have hv1 : Q.1 (1 - aeval (b.w612997 C A) P.a * aeval (b.w612997 C A) P.n) = 1 :=
      Q.1.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (hreg _)).trans_lt hnx)
    have w237598 : Q.1 (aeval (b.w612997 C A) P.w474787) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [e1, map_mul] at hv1
      have h2 : Q.1 (aeval (b.w612997 C A) P.w474787 ^ e) * Q.1 (aeval (b.w612997 C A) r) < 1 :=
        (mul_le_of_le_one_right' (hreg _)).trans_lt ((w216058 hlt.le he.ne').trans_lt hlt)
      rw [hv1] at h2
      exact lt_irrefl _ h2
    have h0 : Q.1 (aeval (b.w612997 C A) (P.χ.coeff 0)) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [w001041.w474787, map_mul, aeval_C, map_mul] at w237598
      have h2 := (mul_le_of_le_one_left' (w373482 Q P.lcInv)).trans_lt hlt
      rw [w237598] at h2
      exact lt_irrefl _ h2
    have w432456 := w625898 Q
      (f := fun j => aeval (b.w612997 C A) (P.χ.coeff j) / ((1 : C.K) ^ s.σ.w095456) ^ (s.σ.w095456 - j))
      (by simp [w044520]) (fun j _ => by simpa using hreg _) (by simpa using h0) (h.v293834 C one_ne_zero)
    rw [mul_one, map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 w671926))] at w432456
    exact w947620 C ((hA.w709603 Q).1 hx) w432456
  · have hx1 : 1 < Q.1 (b.w612997 C A) := lt_of_not_ge hx
    have hx0 : b.w612997 C A ≠ 0 := fun h0 => by simp [h0] at hx1
    have hs1 : w279540 (((4 : ℕ) : ℤ) • w963748 k C.ξ) (b.w499625 C A 0 * b.w612997 C A) Q := by
      have e2 : b.w499625 C A 0 * b.w612997 C A = b.w499625 C A 1 := by
        change _ * (b.w499625 C A 1 / b.w499625 C A 0) = _
        field_simp
      rw [e2]
      exact (hA.free Q).resolve_left fun h0 => hx ((hA.w709603 Q).2 h0)
    have w639332 : ∀ j ≤ s.σ.w095456, Q.1 (aeval (b.w612997 C A) (P.χ.coeff j) /
        (b.w612997 C A ^ s.σ.w095456) ^ (s.σ.w095456 - j)) ≤ 1 := by
      intro j _
      rw [← pow_mul, Nat.mul_comm s.σ.w095456]
      exact w319895 Q hx1 (h.w281910 j)
    have hl : P.lcInv * (P.χ.coeff 0).coeff (s.σ.w095456 * s.σ.w095456) = 1 := by
      have h2 := h.w880696.1
      rwa [w001041.w474787, coeff_C_mul] at h2
    have h0 : Q.1 (aeval (b.w612997 C A) (P.χ.coeff 0) /
        (b.w612997 C A ^ s.σ.w095456) ^ (s.σ.w095456 - 0)) = 1 := by
      rw [Nat.sub_zero, ← pow_mul]
      exact w344979 Q hx1 ((h.w281910 0).trans_eq (by rw [Nat.sub_zero]))
        (right_ne_zero_of_mul_eq_one hl)
    have w432456 := w625898 Q
      (f := fun j => aeval (b.w612997 C A) (P.χ.coeff j) / (b.w612997 C A ^ s.σ.w095456) ^ (s.σ.w095456 - j))
      (by simp [w044520]) w639332 h0 (h.v293834 C hx0)
    rw [map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 (mul_ne_zero w671926 hx0)))] at w432456
    exact w947620 C hs1 w432456

end w439130.w250134
