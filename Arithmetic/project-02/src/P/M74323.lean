import P.M75282

noncomputable section
namespace w439130.v240138.w105062
open w563048.V IsLocalRing Polynomial IntermediateField Module w235297
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L] {R : Subring K}
  {f z : L} {G : K[X][Y]} (E : w647678 f z R G)
include E

theorem v485831 : aevalAeval f z G = 0 := (E.ker G).2 dvd_rfl

theorem v687809 {p : K[X][Y]} (hp : p ∈ w238084 R) (h : aevalAeval f z p = 0) : ∃ q ∈ w238084 R, p = G * q := by
  obtain ⟨q, rfl⟩ := (E.ker p).1 h
  exact ⟨q, w008212 E.mem E.monic hp, rfl⟩

theorem w198333 (hf : Transcendental K f) : aevalAeval f z (derivative G) ≠ 0 := fun e => by
  have := w275895 hf
  have n : G.natDegree ≠ 0 := E.degree ▸ finrank_pos.ne'
  exact n (derivative_eq_zero.1
    (eq_zero_of_dvd_of_natDegree_lt ((E.ker _).1 e) (natDegree_derivative_lt n)))

theorem w751390 : w647678 f z ⊤ G := ⟨w398948.2 fun _ _ => trivial, E.monic, E.degree, E.ker, E.top⟩

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (hA : ∀ y ∈ gen R {f, z}, v y ≤ 1)
  {s w r : L} {a c : K}
include hA

omit E in
theorem small {x : L} (h : v x < 1) {p : K[X][Y]} (hp : p ∈ w238084 R) : v (x * aevalAeval f z p) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h (hA _ (w510790 hp))

theorem w452207 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (f - algebraMap K L a) = (z - algebraMap K L c) * w) : v (aevalAeval f z (v608009 G)) = 1 := by
  replace hs := w491206 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := w491206 hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := v687809 E (sub_mem (mul_mem hs (sub_mem w598701 (w746136 ha)))
    (mul_mem (sub_mem w715389 (w746136 hc)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (v608009 p)) k
  simp only [w240119, w799744, w317989, w465203, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, v485831 E] at k
  refine (hA _ (w510790 (w039688 E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h1 (w039688 hs))) (small v hA h2 (w039688 hw)) using 2
  linear_combination k

theorem w750274 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (z - algebraMap K L c) = (f - algebraMap K L a) * w) : v (aevalAeval f z (derivative G)) = 1 := by
  replace hs := w491206 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := w491206 hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := v687809 E (sub_mem (mul_mem hs (sub_mem w715389 (w746136 hc)))
    (mul_mem (sub_mem w598701 (w746136 ha)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative p)) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, v485831 E] at k
  refine (hA _ (w510790 (w928994 E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h2 (w928994 hs))) (small v hA h1 (w928994 hw)) using 2
  linear_combination k

theorem w509929 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (hr : r ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R)
    (u : v (2 * s) = 1) (h1 : v (f - algebraMap K L a) < 1) (h2 : v z < 1) (h3 : v (algebraMap K L c) < 1)
    (e : s * z * z = (f - algebraMap K L a) * w + algebraMap K L c * r) (h4 : v (aevalAeval f z (derivative G)) < 1) :
    v (aevalAeval f z (derivative (derivative G))) = 1 := by
  replace hs := w491206 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := w491206 hw
  obtain ⟨w, hw, rfl⟩ := hw
  replace hr := w491206 hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨q, hq, k⟩ := v687809 E (sub_mem (mul_mem (mul_mem hs w715389) w715389)
    (add_mem (mul_mem (sub_mem w598701 (w746136 ha)) hw) (mul_mem (w746136 hc) hr)))
    (by simpa only [map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative (derivative p))) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, derivative_one, map_one, map_zero, v485831 E] at k
  refine (hA _ (w510790 (w928994 (w928994 E.mem)))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (small v hA l hq) (small v hA h4 (add_mem (w928994 hq) (w928994 hq))))
    (v.map_add_lt (small v hA h1 (w928994 (w928994 hw))) (small v hA h3 (w928994 (w928994 hr)))))
    (small v hA h2 (add_mem (mul_mem (w928994 (w928994 hs)) w715389) (nsmul_mem (w928994 hs) 4))) using 2
  simp only [map_add, map_mul, map_natCast, aevalAeval_Y, nsmul_eq_mul]
  push_cast
  linear_combination k

end

theorem w630204 (hf : Transcendental K f) (d : Derivation K L L) (P : v921748 K L) (h1 : P.1 f ≤ 1) (h2 : P.1 z ≤ 1)
    (h : ∀ x, P.1 x ≤ 1 → ∃ s ∈ gen (⊤ : Subring K) {f, z}, P.1 s = 1 ∧ s * x ∈ gen (⊤ : Subring K) {f, z}) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  replace E := w751390 E
  have hA : ∀ y ∈ gen (⊤ : Subring K) {f, z}, P.1 y ≤ 1 := (w199476 (C := P.1.valuationSubring.toSubring)).2
    ⟨fun a _ => w425345 P a, by rintro _ (rfl | rfl); exacts [h1, h2]⟩
  have n := w198333 E hf
  have k := v113546 (f := f) (z := z) d G
  rw [v485831 E, map_zero] at k
  set θ := d f / aevalAeval f z (derivative G)
  have e1 : d f = aevalAeval f z (derivative G) * θ := (mul_div_cancel₀ _ n).symm
  have e2 : d z = -(aevalAeval f z (v608009 G) * θ) := mul_left_cancel₀ n (by rw [e1] at k; linear_combination -k)
  have le (y) (hy : y ∈ gen (⊤ : Subring K) {f, z}) : P.1 (d y) ≤ P.1 θ := by
    obtain ⟨p, hp, rfl⟩ := w491206 hy
    have : d (aevalAeval f z p) = aevalAeval f z (v608009 p * derivative G - derivative p * v608009 G) * θ := by
      rw [v113546, e1, e2, map_sub, map_mul, map_mul]; ring
    rw [this, map_mul]
    exact mul_le_of_le_one_left' (hA _ (w510790 (w398948.2 fun _ _ => trivial)))
  refine le_antisymm ?_ ?_
  · have t1 := P.w350113 h1
    have t2 := P.w350113 h2
    have t0 : f - algebraMap K L (P.ev f) ≠ 0 := fun e => w148549.1 hf ⟨_, (sub_eq_zero.1 e).symm⟩
    rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (f - algebraMap K L (P.ev f))) with l | l
    · obtain ⟨s, s1, s2, w624511⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := w910817 d P h1
      rwa [e1, map_mul, w750274 E P.1 hA s1 w624511 trivial trivial s2 t1 t2 (by field_simp), one_mul] at this
    · have t0 : z - algebraMap K L (P.ev z) ≠ 0 := fun e => t0 (by simpa [e] using l)
      obtain ⟨s, s1, s2, w624511⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := w910817 d P h2
      rwa [e2, Valuation.map_neg, map_mul, w452207 E P.1 hA s1 w624511 trivial trivial s2 t1 t2 (by field_simp),
        one_mul] at this
  · obtain ⟨s, s1, s2, w624511⟩ := h P.u (w866409 P).le
    have : s * d P.u = d (s * P.u) - P.u * d s := by simp
    rw [show P.1 (d P.u) = P.1 (s * d P.u) by rw [map_mul, s2, one_mul], this]
    refine P.1.map_sub_le (le _ w624511) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (w866409 P).le).trans (le _ s1)

omit E in
theorem v976526 {d : Derivation K L L} (hd : d ≠ 0) (P : v921748 K L) {y : L} (h : P.1 y < 1) :
    P.v121985 y = 1 ↔ P.1 (d y) = P.1 (d P.u) := by
  refine ⟨fun e => (w985506 hd P e).2, fun e => ?_⟩
  have l := w131300 P h
  have n : 0 < P.1 (d P.u) := by simpa [zero_lt_iff] using (w985506 hd P P.w622521.2.1).1
  obtain ⟨w, rfl⟩ : ∃ w, y = P.u * w := ⟨_, (mul_div_cancel₀ _ (w802482 P)).symm⟩
  rw [mul_div_cancel_left₀ _ (w802482 P)] at l
  rcases l.eq_or_lt with l' | l'
  · rw [v921748.v121985, map_mul, l', mul_one]; exact P.w622521.2.1
  · refine (e.not_lt ?_).elim
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_right (w910817 d P l) _).trans_lt (mul_lt_of_lt_one_left n (w866409 P))
    · exact mul_lt_of_lt_one_left n l'

end w439130.v240138.w105062
