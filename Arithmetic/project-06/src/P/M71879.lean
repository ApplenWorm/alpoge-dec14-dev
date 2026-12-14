module
public import P.M37672
public import P.M29293
public import P.M43155

@[expose] public section

open w387988 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace w461327.D
open H
variable {X Y B : w935529} {s t s' t' : ℍ} {σ : ℂ ≃+* ℂ}

theorem v761929 (t : ℍ) : ∃ P : w196953, P.τ = t :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (w062041 t) (n := 6) (by norm_num); ⟨⟨t, u, h⟩, rfl⟩

theorem w882992 (P : w196953) : P.c₄ ^ 3 = w949631 P.τ := by
  rw [← w506107, w383786, ← P.w739387, w196953.c₄]; ring

theorem w255048 (P : w196953) : P.c₆ ^ 2 = w949631 P.τ - 1728 := by
  have := w803799 P.τ
  rw [← w506107, w383786, w196953.c₆, div_pow, ← pow_mul, P.w739387, div_sub' this]
  rw [w062041]; ring

theorem v485831 {a b : ℂ} {n : ℕ} (h : a ^ (n + 1) = b ^ (n + 1)) : ∃ w, w ^ (n + 1) = 1 ∧ a = b / w := by
  rcases eq_or_ne a 0 with rfl | z
  · exact ⟨1, by simp, by simp [pow_eq_zero_iff n.succ_ne_zero |>.1 (h.symm.trans (by simp))]⟩
  have z' := pow_ne_zero (n + 1) z
  have : b ≠ 0 := fun e => z' (by simp [h, e])
  exact ⟨b / a, by rw [div_pow, ← h, div_self z'], by field_simp⟩

theorem w104601 (P : w196953) (h : σ (w949631 P.τ) = w949631 t) : ∃ Q : w196953, Q.τ = t ∧ σ P.c₄ = Q.c₄ ∧ σ P.c₆ = Q.c₆ := by
  obtain ⟨Q, rfl⟩ := v761929 t
  obtain ⟨w, w247127, w187560⟩ := v485831 (n := 2) (a := σ P.c₄) (b := Q.c₄) (by rw [← map_pow, w882992, w882992, h])
  obtain ⟨e, e1, e2⟩ := v485831 (n := 1) (a := σ P.c₆) (b := Q.c₆) (by
    rw [← map_pow, w255048, w255048, map_sub, h, map_ofNat])
  refine ⟨⟨Q.τ, Q.u * (e * w ^ 2), ?_⟩, rfl, w187560.trans ?_, e2.trans ?_⟩
  · rw [← Q.w739387]; grind
  · rw [w196953.c₄, w196953.c₄, div_div]; grind
  · rw [w196953.c₆, w196953.c₆, div_div]; grind

theorem w373349 (s : ℍ) (h : 0 < X.det) : ∃ t, w891620 X s t := by
  have z : (X 1 0 : ℂ) * s + X 1 1 ≠ 0 := fun z => by
    have a : X 1 0 = 0 := by simpa [s.im_ne_zero] using congrArg Complex.im z
    have b : X 1 1 = 0 := by simpa [a] using z
    simp [det_fin_two, a, b] at h
  refine ⟨⟨(X 0 0 * s + X 0 1) / (X 1 0 * s + X 1 1), ?_⟩, h, (mul_div_cancel₀ _ z).symm⟩
  rw [Complex.div_im, ← sub_div]
  refine div_pos ((mul_pos (Int.cast_pos.2 h : (0 : ℝ) < _) s.im_pos).trans_eq ?_) (Complex.normSq_pos.2 z)
  simp [det_fin_two]; ring

theorem v638593 (h : w891620 X s t) (e : X.det = 1) : w949631 s = w949631 t :=
  (w202222.2 _ _).2 ⟨⟨X, e⟩, w936267 (w114769.w783083 ⟨X, e⟩ s) h⟩

theorem _root_.w387988.w891620.v387518 (h : w891620 X t t') (h' : w891620 Y s t) : w891620 (X * Y) s t' :=
  w114769.w891620.mul h h'

theorem w159140 (k : ℤ) (X : w935529) : (k • X).det = k ^ 2 * X.det := by rw [det_smul, Fintype.card_fin]

theorem w171810 (s : ℍ) : w891620 1 s s := ⟨by simp, by simp⟩

theorem w666025 (c : w192991 s) (h : w891620 X s t) : w192991 t := fun Y y => by
  obtain ⟨k, e⟩ := c _ ((w633604 h).v387518 (y.v387518 h))
  have e2 : X.det ^ 2 • Y = (X.det * k) • (1 : w935529) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul] at this
    rw [sq, this, mul_comm]
  have d := pow_ne_zero 2 h.1.ne'
  have a := congrFun (congrFun e2 0) 0
  exact ⟨Y 0 0, smul_right_injective _ d (by
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one] at a
    simp only [e2, smul_smul, a])⟩

theorem w107570 (c : w192991 s) (pr : v785893 X) (h : w891620 X s t) (h' : w891620 Y s t) :
    ∃ k : ℤ, Y = k • X ∧ Y.det = k ^ 2 * X.det :=
  let ⟨k, _, e⟩ := w745991 c pr h h'; ⟨k, e, e ▸ w159140 _ _⟩

theorem w004309 (c : w192991 s) (pr : v785893 X) (h : w891620 X s t) (h' : w891620 Y s t) : X.det ∣ Y.det :=
  let ⟨_, _, e⟩ := w107570 c pr h h'; e ▸ dvd_mul_left _ _

theorem v484508 (c : w192991 s) (pr : v785893 X) (h : w891620 X s t) (h' : w891620 Y s t) (d : Y.det = X.det) :
    Y = X ∨ Y = -X := by
  obtain ⟨k, e, f⟩ := w107570 c pr h h'
  rw [d, eq_comm, mul_eq_right₀ h.1.ne', sq_eq_one_iff] at f
  exact f.imp (by simp [e, ·]) (by simp [e, ·])

theorem w767861 (h : w891620 X s t) : ∃ Y, v785893 Y ∧ w891620 Y s t := by
  obtain ⟨k, Y, a, b, rfl⟩ := w288477 h.1.ne'
  exact ⟨Y, b, (w074843 a).1 h⟩

theorem w301901 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.adjugate = A := by
  simp [adjugate_adjugate']

theorem w161724 : X.adjugate.det = X.det := by simp [det_adjugate]

theorem w789514 (h : v785893 X) : v785893 X.adjugate := fun k Y e =>
  h k Y.adjugate (by rw [← w301901 X, e, adjugate_smul]; simp)

theorem w207312 (h : Squarefree X.det) : v785893 X := fun k Y e => h k ⟨Y.det, by rw [e, w159140, sq]⟩

theorem w495080 (hC : v089376) (c : w192991 s) (h : σ (w949631 s) = w949631 t) : w192991 t := by
  obtain ⟨P, rfl⟩ := v761929 s
  obtain ⟨Q, rfl, a, b⟩ := w104601 P h
  exact ((hC σ P).2 Q c a b).1

theorem move (hI : w378099) (c : w192991 s) (h : w891620 X s t) (a : σ (w949631 s) = w949631 s') (b : σ (w949631 t) = w949631 t') :
    ∃ Y, w891620 Y s' t' ∧ Y.det = X.det ∧ (v785893 X → v785893 Y) := by
  obtain ⟨P, rfl⟩ := v761929 s
  obtain ⟨Q, rfl⟩ := v761929 t
  obtain ⟨P', rfl⟩ := v761929 s'
  obtain ⟨Q', rfl⟩ := v761929 t'
  exact (hI σ P Q P' Q' X c h a b).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem w102934 {P P' : w196953} {N : ℕ} {M : w892617 N} (h : v667774 σ P P' N M) : σ (w949631 P.τ) = w949631 P'.τ := by
  rw [← w882992, map_pow, h.1, w882992]

variable {l : ℕ} [Fact l.Prime]

theorem w118672 {A U V : w892617 l} (a : A ≠ 0) (u : U * A = 0) (v : V * A = 0) : U * V.adjugate = 0 := by
  obtain ⟨i, j, n⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! z
    exact a (ext z)
  have u0 := congrFun (congrFun u 0) j
  have u1 := congrFun (congrFun u 1) j
  have v0 := congrFun (congrFun v 0) j
  have v1 := congrFun (congrFun v 1) j
  simp only [mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at u0 u1 v0 v1
  ext x y
  refine (mul_eq_zero_iff_left n).1 ?_
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [adjugate_fin_two, mul_apply, -mul_eq_zero] <;> grind

theorem w156057 : v040221 l X = 0 ↔ ∃ W, X = (l : ℤ) • W :=
  ⟨fun h => ⟨fun i j => X i j / l, ext fun i j => (Int.mul_ediv_cancel'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun (congrFun h i) j))).symm⟩,
    by rintro ⟨W, rfl⟩; rw [w048352]; simp⟩

theorem v023688 (l : ℕ) [h : Fact l.Prime] : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 h.out

theorem w783217 (h : v785893 X) : v040221 l X ≠ 0 := fun z => let ⟨W, e⟩ := w156057.1 z; (v023688 l).not_isUnit (h _ W e)

theorem v687809 (h : w891620 X s t) (z : v040221 l X = 0) :
    ∃ W, w891620 W s t ∧ X = (l : ℤ) • W ∧ X.det = l ^ 2 * W.det := by
  obtain ⟨W, rfl⟩ := w156057.1 z
  exact ⟨W, (w074843 (v023688 l).ne_zero).1 h, rfl, w159140 _ _⟩

theorem w749489 (h : (l : ℤ) ∣ X.det) : v040221 l X * (v040221 l X).adjugate = 0 := by
  rw [mul_adjugate, w019863, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h, zero_smul]

theorem v791119 {A : w892617 l} (h : A.det = 0) : ∃ B : w935529, B.det = l ∧ v040221 l B 0 = 0 ∧ v040221 l B * A = 0 := by
  obtain ⟨w, n, e⟩ := exists_vecMul_eq_zero_iff.2 h
  have e := congrFun e
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e
  by_cases z : w 1 = 0
  · have : w 0 ≠ 0 := fun y => n (by ext i; fin_cases i <;> assumption)
    refine ⟨!![0, -l; 1, 0], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp_all [mul_apply]
  · refine ⟨!![l, 0; (w 0 / w 1).val, 1], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp [mul_apply]
    grind

theorem v427928 (hC : v089376) (hI : w378099) {P P' : w196953} {M : w892617 l} (c : w192991 P.τ) (h : w891620 X P.τ t)
    (r : v667774 σ P P' l M) (e : σ (w949631 t) = w949631 t') : ∃ (Q Q' : w196953) (M' : w892617 l) (Y : w935529) (k : ZMod l), Q.τ = t ∧
      Q'.τ = t' ∧ v667774 σ Q Q' l M' ∧ w891620 Y P'.τ t' ∧ Y.det = X.det ∧ k ≠ 0 ∧ M' * v040221 l X = k • (v040221 l Y * M) := by
  obtain ⟨Q, rfl⟩ := v761929 t
  obtain ⟨Q', rfl, a, b⟩ := w104601 Q e
  obtain ⟨M', r', -⟩ := ((hC σ Q).2 Q' (w666025 c h) a b).2 l Fact.out
  obtain ⟨Y, y, d, -, f⟩ := hI σ P Q P' Q' X c h (w102934 r) e
  rcases f l M M' Fact.out r r' with f | f
  · exact ⟨Q, Q', M', Y, 1, rfl, rfl, r', y, d, by simp, by simp [f]⟩
  · exact ⟨Q, Q', M', Y, -1, rfl, rfl, r', y, d, by simp, by simp [f]⟩

theorem w574343 (hC : v089376) (hI : w378099) {P P' : w196953} {M : w892617 l} (c : w192991 P.τ) (h : w891620 X P.τ t)
    (pr : v785893 X) (u : P'.τ = P.τ) (r : v667774 σ P P' l M) (e : σ (w949631 t) = w949631 t) :
    ∃ (Q Q' : w196953) (M' : w892617 l) (k : ZMod l), Q.τ = t ∧ Q'.τ = t ∧ v667774 σ Q Q' l M' ∧
      M' * v040221 l X = k • (v040221 l X * M) := by
  obtain ⟨Q, Q', M', Y, k, a, b, r', y, -, -, f⟩ := v427928 hC hI c h r e
  obtain ⟨n, -, rfl⟩ := w745991 c pr h (u ▸ y)
  exact ⟨Q, Q', M', k * n, a, b, r', by rw [f, w048352, Matrix.smul_mul, smul_smul]⟩

end w461327.D
