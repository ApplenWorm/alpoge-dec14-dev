module
public import P.M84485

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial
open scoped Polynomial.Bivariate

namespace w698571

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K} {n : ℕ}
  {w w' : K}

theorem v665726 : w698571 F J x y n 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem v122109 : w698571 F J x y n 1 :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

theorem eval {P : F[X][Y]} (hP : (w438057 F J).w284285.size P ≤ n) :
    w698571 F J x y n (aevalAeval x y P) :=
  ⟨P, 1, hP, by simp, by simp, by simp⟩

theorem const {c : F} (hc : (w438057 F J).size c ≤ n) : w698571 F J x y n (algebraMap F K c) := by
  refine ⟨C (C c), 1, ?_, by simp, by simp, by simp⟩
  exact ((w438057 F J).v185148.w658910 (C c)).trans (((w438057 F J).w658910 c).trans hc)

theorem natCast {N : ℕ} (hN : N ≤ n) : w698571 F J x y n (N : K) := by
  have := const (x := x) (y := y) (K := K) (J := J) (((w438057 F J).w174568 N).trans hN)
  rwa [map_natCast] at this

theorem v480196 (h : w698571 F J x y n w) : w698571 F J x y n (-w) := by
  obtain ⟨P, Q, hP, hQ, w307765, hw⟩ := h
  refine ⟨-P, Q, by rwa [v100803.w745277], hQ, w307765, ?_⟩
  rw [map_neg, ← hw, neg_mul]

theorem v308409 (h : w698571 F J x y n w) : w698571 F J x y n w⁻¹ := by
  by_cases hw0 : w = 0
  · rw [hw0, inv_zero]
    exact v665726
  · obtain ⟨P, Q, hP, hQ, w307765, hw⟩ := h
    have hP0 : aevalAeval x y P ≠ 0 := hw ▸ mul_ne_zero hw0 w307765
    exact ⟨Q, P, hQ, hP, hP0, by rw [← hw, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]⟩

private theorem w184835 {m m' : ℕ} (h : w698571 F J x y m w) (h' : w698571 F J x y m' w') :
    w698571 F J x y (m + m' + 1) (w + w') := by
  obtain ⟨P, Q, hP, hQ, w307765, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', w085620, hw'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · have h0 : (w438057 F J).w284285.size (P * Q' + P' * Q) ≤
        max ((w438057 F J).w284285.size (P * Q')) ((w438057 F J).w284285.size (P' * Q)) + 1 :=
      (w438057 F J).v185148.w343148 _ _
    have h1 := (w438057 F J).w284285.w838423 P Q'
    have h2 := (w438057 F J).w284285.w838423 P' Q
    omega
  · have := (w438057 F J).w284285.w838423 Q Q'
    omega
  · rw [map_mul]
    exact mul_ne_zero w307765 w085620
  · rw [map_add, map_mul, map_mul, map_mul, ← hw, ← hw']
    ring

private theorem w220890 {m m' : ℕ} (h : w698571 F J x y m w) (h' : w698571 F J x y m' w') :
    w698571 F J x y (m + m') (w * w') := by
  obtain ⟨P, Q, hP, hQ, w307765, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', w085620, hw'⟩ := h'
  refine ⟨P * P', Q * Q', ?_, ?_, ?_, ?_⟩
  · exact ((w438057 F J).w284285.w838423 P P').trans (by omega)
  · exact ((w438057 F J).w284285.w838423 Q Q').trans (by omega)
  · rw [map_mul]
    exact mul_ne_zero w307765 w085620
  · rw [map_mul, map_mul, ← hw, ← hw']
    ring

private theorem w677581 {m : ℕ} (h : w698571 F J x y m w) (k : ℕ) :
    w698571 F J x y (k * m) (w ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact v122109
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact w220890 ih h

private theorem w842210 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, w698571 F J x y m (u a)) → w698571 F J x y (s.card * (m + 1)) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.sum_empty]
    exact v665726
  | @insert a s ha ih =>
    intro hu
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (w184835 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

private theorem w665855 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, w698571 F J x y m (u a)) → w698571 F J x y (s.card * m) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact v122109
  | @insert a s ha ih =>
    intro hu
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (w220890 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

variable {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {α : Type*}
include hG

private theorem w246497 {m : ℕ} (hm : m ≤ (G^[i] b + 2) ^ 2) : m ≤ G^[i + 1] b :=
  hm.trans (hG.w738684 (x := G^[i] b + 2) (y := 2) le_rfl (by omega))

theorem up {j : ℕ} (h : w698571 F J x y (G^[i] b) w) (hij : i ≤ j) :
    w698571 F J x y (G^[j] b) w :=
  h.mono (hG.w324033 hij le_rfl)

theorem left : w698571 F J x y (G^[i + 1] b) x := by
  refine ⟨C X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_X]⟩
  exact ((w438057 F J).v185148.w658910 X).trans ((w438057 F J).w470456.trans hG.v207317)

theorem right : w698571 F J x y (G^[i + 1] b) y := by
  refine ⟨X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_Y]⟩
  exact (w438057 F J).v185148.w470456.trans hG.v207317

theorem add (h : w698571 F J x y (G^[i] b) w) (h' : w698571 F J x y (G^[i] b) w') :
    w698571 F J x y (G^[i + 1] b) (w + w') :=
  (w184835 h h').mono (w246497 hG (by nlinarith))

theorem v121055 (h : w698571 F J x y (G^[i] b) w) (h' : w698571 F J x y (G^[i] b) w') :
    w698571 F J x y (G^[i + 1] b) (w - w') := by
  rw [sub_eq_add_neg]
  exact add hG h h'.v480196

theorem mul (h : w698571 F J x y (G^[i] b) w) (h' : w698571 F J x y (G^[i] b) w') :
    w698571 F J x y (G^[i + 1] b) (w * w') :=
  (w220890 h h').mono (hG.v707039 le_rfl le_rfl)

theorem v964276 (h : w698571 F J x y (G^[i] b) w) (h' : w698571 F J x y (G^[i] b) w') :
    w698571 F J x y (G^[i + 1] b) (w / w') := by
  rw [div_eq_mul_inv]
  exact mul hG h h'.v308409

theorem smul {c : F} (h : w698571 F J x y (G^[i] b) w) (hc : (w438057 F J).size c ≤ G^[i] b) :
    w698571 F J x y (G^[i + 1] b) (c • w) := by
  rw [Algebra.smul_def]
  exact mul hG (const hc) h

theorem pow {k : ℕ} (h : w698571 F J x y (G^[i] b) w) (hk : k ≤ G^[i] b) :
    w698571 F J x y (G^[i + 1] b) (w ^ k) :=
  (w677581 h k).mono (hG.v904578 hk le_rfl)

theorem v078602 {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, w698571 F J x y (G^[i] b) (u a)) :
    w698571 F J x y (G^[i + 1] b) (∑ a ∈ s, u a) :=
  (w842210 s hu).mono (w246497 hG (by nlinarith [Nat.mul_le_mul_right (G^[i] b + 1) hs]))

theorem v227210 {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, w698571 F J x y (G^[i] b) (u a)) :
    w698571 F J x y (G^[i + 1] b) (∏ a ∈ s, u a) :=
  (w665855 s hu).mono (hG.v904578 hs le_rfl)

theorem v096756 [Fintype α] {c : α → F} {u : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hc : ∀ a, (w438057 F J).size (c a) ≤ G^[i] b) (hu : ∀ a, w698571 F J x y (G^[i] b) (u a)) :
    w698571 F J x y (G^[i + 2] b) (∑ a, c a • u a) :=
  v078602 hG (i := i + 1) (hG.up (hG.w877672 hα) (by omega)) fun a _ => smul hG (hu a) (hc a)

end w698571

end w439130.w250134
