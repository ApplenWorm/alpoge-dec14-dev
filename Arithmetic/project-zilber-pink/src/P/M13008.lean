import P.M60232

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w926680
open Matrix w380013 w380013.w559729
open w581521.w568236 (w636364 w254398 w660661 w126605 w411717 v011502 w206300 w251474 w862183 w809764)
open w692049 (w555103)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : w151962 n m R} {b : w151962 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : w427199 n A}
  {Z Z' : w295602 n A}

variable (H μ) in
def w385141 (s : ℤ) (c : A) (g : w427199 n A) : Prop := ∀ i j, s ≤ H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ → c ∣ g i j
variable {s : ℤ} {c : A} {u : w427199 n A} {ν : Fin l → ℤ}
theorem w385141.w222759 (f : w925180 H (-μ) g) (h : w385141 H μ s c g') : w385141 H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g i r = 0
  · rw [e, zero_mul]; exact dvd_zero _
  · have := mt (f i r) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h r j (by omega)).mul_left _
theorem w385141.w093127 (h : w385141 H μ s c g) (f : w925180 H (-μ) g') : w385141 H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g' r j = 0
  · rw [e, mul_zero]; exact dvd_zero _
  · have := mt (f r j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h i r (by omega)).mul_right _
theorem w385141.add (h : w385141 H μ s c g) (h' : w385141 H μ s c g') : w385141 H μ s c (g + g') := fun i j q => (h i j q).add (h' i j q)
theorem w824676 (f : w925180 H (-μ) g) : w385141 H μ 1 c g := fun i j q => by
  rw [f i j (by simp only [dotProduct_neg]; omega)]; exact dvd_zero c
theorem w385141.w142278 (P : w590302 p A) (h : ∀ k, w385141 H μ 1 ((p : A) ^ k) g) : w925180 H (-μ) g := fun i j q => by
  have := P.2
  refine w809764 (I := w584435 p A) fun k => ?_
  rw [dotProduct_neg, dotProduct_neg] at q
  rw [Ideal.span_singleton_pow, mem_span_singleton]; exact h k i j (by omega)
theorem w385141.w789850 (P : w590302 p A) (h : ∀ k, w385141 H μ 1 ((p : A) ^ k) (g - 1)) : w925180 H (-μ) g :=
  sub_add_cancel g 1 ▸ w385141.w142278 P fun k => (h k).add (w824676 (w885129 _))
theorem w392960 (d : w927134 A) (h : (p : A) ^ k ∣ c) : (p : A) ^ k ∣ d c := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem w898334 (f : A →+* B) (h : (p : A) ^ k ∣ c) : (p : B) ^ k ∣ f c := by simpa using map_dvd f h
theorem w851701 (P : w590302 p A) (z : w135607 H μ Λ Z) : w925180 H (-μ) (ex H Z) ∧ w385141 H μ 0 c (ex H Z - 1) := by
  have h : ∀ c, w385141 H μ 0 c (ad H.L A Z) := fun c i j q => by
    rw [show ad H.L A Z i j = 0 from by_contra fun e => by
      have : _ ⬝ᵥ μ = -1 := w161820.lo z i j e
      rw [sub_dotProduct] at this; omega]
    exact dvd_zero c
  have h' : ∀ c, w385141 H μ 0 c (ex H Z - 1) := fun c => by
    rw [ex, add_assoc, add_sub_cancel_left, sq]
    exact (h c).add fun i j q => ((h c).w093127 (w385141.w142278 P fun _ i j q => h _ i j (by omega)) i j q).mul_left _
  exact ⟨w385141.w789850 P fun _ i j q => h' _ i j (by omega), h' c⟩
theorem v748064 (ok : a.v364617 p H μ Λ) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {u : w427199 n R} (hu : w231902 H (w476069.w095070 ⊤ μ) u) (e : a.G = w237790 p H μ R * u)
    (s0 : 0 ≤ s) (k : ℕ) (h : ∀ i, w385141 H μ s ((p : R) ^ k) (u.map (a.d i))) (i) : w385141 H μ s ((p : R) ^ k) (ad H.L R (a.A i)) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => (pow_zero (p : R)).symm ▸ one_dvd _
  | succ k ih =>
    have ih := ih fun i a b q => (pow_dvd_pow _ k.le_succ).trans (h i a b q)
    choose r hr using fun j => show (p : R) ∣ a.d i (a.φ (a.t j)) by
      obtain ⟨v, w573381⟩ := mem_span_singleton.1 (ok.pad.2 (a.t j))
      rw [sub_eq_iff_eq_add.1 w573381, map_add, Derivation.leibniz_pow, ← nsmul_eq_mul, map_nsmul, ← smul_add, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have f := ok.flat i
    rw [e, w581521.w568236.w915899.w759003, show (w237790 p H μ R).map (a.d i) = 0 by ext; simp [w237790, diagonal_apply, apply_ite (a.d i)], zero_mul, zero_add,
      mul_assoc, ← mul_add, w581521.w568236.w954568 (x := a.φ), ← w531907 hu, ← mul_assoc] at f
    simp only [hr, mul_smul, ← Finset.smul_sum, smul_mul_assoc (p : R) _ u] at f
    have hM := w385141.w093127 (s := s) (g := ∑ j, r j • (ad H.L R (a.A j)).map a.φ) (fun b c q => by
      rw [Matrix.sum_apply]; exact Finset.dvd_sum fun j _ => (w898334 a.φ (ih j b c q)).mul_left _) (w499190.1 hu).2.2
    rw [← nonsing_inv_mul_cancel_left u (ad H.L R (a.A i)) (w433939 hu)]
    refine .w222759 (v165967 (w499190.1 hu).2.2 (w433939 hu)) fun b c q => (dvd_add_right (h i b c q)).1 ?_
    have f := congrFun (congrFun f b) c
    have := abs_le.1 (w b)
    rw [w237790, diagonal_mul, mul_diagonal, show (1 - H.wt c ⬝ᵥ μ).toNat = (H.wt b ⬝ᵥ μ - H.wt c ⬝ᵥ μ).toNat + (1 - H.wt b ⬝ᵥ μ).toNat by
      omega, pow_add, ← mul_assoc, mul_comm] at f
    rw [← Matrix.add_apply, (ok.pad.1.1.pow _).2 f, pow_succ']
    exact (mul_dvd_mul_left _ (hM b c q)).mul_right _
theorem w515110 (f : ∀ i, w925180 H (-μ) (ad H.L R (a.A i))) (h : ∀ i, w385141 H μ s ((p : R) ^ k) (ad H.L R (a.A i))) (w) :
    (w925180 H (-μ) (w324956 H a w) ∧ ∀ d : w927134 R, w385141 H μ s ((p : R) ^ k) ((w324956 H a w).map d)) ∧
      (w ≠ [] → w385141 H μ s ((p : R) ^ k) (w324956 H a w)) := by
  induction w with
  | nil => exact ⟨⟨w885129 _, fun d => by rw [w324956, w286405]; exact fun _ _ _ => dvd_zero _⟩, fun c => (c rfl).elim⟩
  | cons i w ih =>
    have z := (ih.1.2 (a.d i)).add (.w222759 ih.1.1 (h i))
    exact ⟨⟨fun b c q => by rw [w324956, Matrix.add_apply, Matrix.map_apply, ih.1.1 b c q, map_zero, w318516 ih.1.1 (f i) b c q, add_zero],
      fun d b c q => w392960 d (z b c q)⟩, fun _ => z⟩
theorem w476188 (t : w568236 H a (w584435 p A) x x' Y) (h : ∀ w ≠ [], w385141 H μ s ((p : R) ^ k) (w324956 H a w)) : w385141 H μ s ((p : A) ^ k) (Y - 1) := by
  intro i j e
  obtain ⟨q, w087246, w105579⟩ := t.2
  obtain ⟨M, u, v⟩ := ((w105579 k).and (Filter.eventually_gt_atTop 0)).exists
  have u := u i j
  rw [Ideal.span_singleton_pow, mem_span_singleton, ← Finset.add_sum_erase _ _ (a := 0) (by simp [v]), show q 0 = 1 by simpa using w087246 0,
    show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] by simp, w324956,
    Matrix.map_one _ (map_zero x) (map_one x), one_smul, ← sub_sub, Matrix.sub_apply, Matrix.sum_apply] at u
  exact (dvd_sub_left (Finset.dvd_sum fun J w513829 => (w898334 x (h _ (fun c => Finset.ne_of_mem_erase w513829 (funext fun r =>
    List.replicate_eq_nil_iff r |>.1 (List.flatMap_eq_nil_iff.1 c r (List.mem_finRange r)))) i j e)).mul_left _)).1 u
theorem w942315 (h : w686899 p k g 1) (h' : w686899 p k g' 1) : w686899 p k (g * g') 1 := fun i j => by
  rw [← sub_add_sub_cancel _ (1 * g'), ← sub_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun r _ => Ideal.mul_mem_right _ _ (h i r)) (h' i j)
theorem w823931 (h : w686899 p k g 1) (f : A →+* B) : w686899 p k (g.map f) 1 := fun i j => by
  rw [← Matrix.map_one f (map_zero f) (map_one f), ← Matrix.map_sub _ (map_sub f)]
  exact mem_span_singleton.2 (w898334 f (mem_span_singleton.1 (h i j)))
theorem w369816 (z : w135607 H μ Λ Z) : w135607 H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
theorem w963208 (z : w135607 H μ Λ Z) (c : A) : w135607 H μ Λ (c • Z) := fun i e => z i (right_ne_zero_of_mul e)
theorem w613442.w062938 (K : w613442 p H μ) (ok : a.v364617 p H μ ⊤) (P : w590302 p A) (s : w565168 p H μ k a.G) (f : w664428 p H a φ x G) :
    ∃ Z u, w135607 H μ ⊤ Z ∧ w231902 H (w476069.w095070 ⊤ μ) u ∧ w686899 p k u 1 ∧ G = w237790 p H μ A * ex H Z * u := by
  obtain ⟨u, u1, w780697, w991243⟩ := s
  obtain ⟨Y, t, rfl⟩ := f
  have E := K.w113447 P
  have c1 := fun k => v748064 ok E.w u1 w991243 zero_le_one k fun i => w824676 fun b c q =>
    (congrArg (a.d i) ((w499190.1 u1).2.2 b c q)).trans (map_zero _)
  have f := fun i => w385141.w142278 ok.pad.1 (c1 · i)
  have w253539 := w476188 t fun w => (w515110 f (v748064 ok E.w u1 w991243 le_rfl k fun i b c _ => by
    rw [← sub_zero (u.map _), ← w286405 (a.d i), ← Matrix.map_sub _ (map_sub _)]
    exact w392960 (a.d i) (mem_span_singleton.1 (w780697 b c))) w).2
  obtain ⟨y2, w501625⟩ := K.w609755 ok P t
  obtain ⟨Z, ⟨z, w617143⟩, -⟩ := E.w100519 P.1 (v511422 P) y2 (w581521.w568236.low w501625)
  obtain ⟨e1, e0⟩ := w851701 P (w963208 z p)
  have hm := w499190.2 ⟨w939312 y2 (E.w107602 (w963208 z p)), w617143, w318516 (w385141.w789850 P fun k => w476188 t fun w => (w515110 f (c1 k) w).2) e1⟩
  have m1 := (w253539.w093127 e1).add e0
  have w066881 : Y * ex H ((p : A) • Z) * ex H ((p : A) • -Z) = Y := by
    rw [mul_assoc, ← E.w958366 (w963208 z p) (w963208 (w369816 z) p), smul_neg, add_neg_cancel, w161820.w287139, mul_one]
  rw [sub_mul, one_mul, sub_add_sub_cancel] at m1
  generalize Y * ex H ((p : A) • Z) = v at w617143 hm m1 w066881
  refine ⟨_, _, E.w210525 (w499190.1 hm).1 (w499190.1 hm).2.2 (w369816 z), w939312 hm (w179757 u1 x), w942315 (fun i j => ?_) (w823931 w780697 x), ?_⟩
  · obtain q | q := lt_or_ge (H.wt i ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)
    · rw [Matrix.sub_apply, w617143 i j q, show (1 : w427199 n A) i j = 0 from w885129 _ i j q, sub_zero]; exact zero_mem _
    · exact mem_span_singleton.2 (m1 i j (by omega))
  · rw [w991243, Matrix.map_mul, w449680, ← mul_assoc, ← mul_assoc, mul_assoc _ _ v, ← w928654 (hm.1.2 _), ← mul_assoc, ← w531907 hm,
      mul_assoc v, E.w044714 (w369816 z), ← mul_assoc, w066881]
theorem w010616 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : w938593 p H ⊤ (2 * N) (w225860 p H μ N ν A) := by
  have b : ∀ i, -(2 * N) ≤ H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ _ := fun i => abs_le.1 (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (h i) ?_)
    rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Int.natCast_nonneg N) (w i))
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (2 * N + H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [w225860, ← smul_mul_assoc, ← diagonal_smul]
    refine w454723 (μ := ν + (N : ℤ) • μ) _ _ _ (fun q i j e => ?_) x
    have := b q; have := b i; have := b j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [w225860, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := b i
    rw [← pow_add]; congr 1; omega
theorem w181556 (r : IsRegular (p : A)) (U : w938593 p H Λ N Γ) (h : w231902 H Λ' g) (e : g' * Γ = Γ * g) : w231902 H ⊤ g' := by
  obtain ⟨Γ', q⟩ := U.2.1
  refine v599770 ⟨(isUnit_iff_isUnit_det _).2 (((w499337 r U).2 (show g'.det * _ = g.det * _ by
    rw [← det_mul, e, det_mul, mul_comm])).symm ▸ w433939 h), fun y => w766342 (r.pow (2 * N)) (w165959 (r.pow _) q ?_)⟩
  rw [← mul_smul_comm, ← smul_mul_assoc, ← L.w758509, ← L.w758509, ← mulVec_smul, ← one_mulVec y, ← smul_mulVec, ← q,
    ← mulVec_mulVec, mul_assoc, ← U.1, mul_assoc, e, mulVec_mulVec _ g', e, ← mulVec_mulVec, ← mul_assoc, ← U.1, mul_smul_comm,
    ← mul_assoc, e, mul_assoc, h.1.2, smul_mul_assoc, mul_assoc]
theorem w613442.w361331 (K : w613442 p H μ) (ok : a.v364617 p H μ ⊤) (P : w590302 p A) (s : w565168 p H μ k a.G) (f : w664428 p H a φ x G) (q : 4 * N < k)
    (P' : w590302 p W) {σ : W →+* W} {j : W →+* A} (e : φ.comp j = j.comp σ) {Γ} (h : Γ ∈ v885827 p H μ σ N) :
    w938593 p H ⊤ (2 * N) (Γ.map j) ∧ ∃ G', w102026 p H μ ⊤ G' ∧ w697109 φ G G' (Γ.map j) := by
  obtain ⟨Z, u, z, u1, w780697, rfl⟩ := K.w062938 ok P s f
  obtain ⟨ν, g, ⟨v, v'⟩, h, rfl⟩ := h
  have E := K.w113447 P
  have w293545 : ∀ {B : Type} [CommRing B] (j : W →+* B), (w225860 p H μ N ν W * g).map j = w225860 p H μ N ν B * g.map j := fun j => by
    rw [Matrix.map_mul, w225860, diagonal_map (map_zero j)]; simp only [map_pow, map_natCast, w225860]
  have v := w179757 (K.w779923 P' v) j
  simp only [w697109]
  rw [show (Matrix.map _ j).map φ = (Matrix.map _ σ).map j from congrArg (fun f : W →+* A => Matrix.map _ f) e, w293545 σ, v', w293545 j]
  have U : w938593 p H ⊤ (2 * N) _ := w262505 (w010616 E.w h) (w275190 (w499190.1 v).1)
  have c : w237790 p H μ A * (w225860 p H μ N ν A * g.map j) = w225860 p H μ N ν A * g.map j * w237790 p H μ A := by
    rw [mul_assoc, w531907 v, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (commute_diagonal _ _)
  choose Z' w512847 using fun i => show (p : A) ^ (2 * N) ∣ ((w225860 p H μ N ν A * g.map j) *ᵥ Z) i by
    rw [← mulVec_mulVec, w225860, mulVec_diagonal]
    by_cases o : (g.map j *ᵥ Z) i = 0
    · rw [o, mul_zero]; exact dvd_zero _
    have := abs_le.1 (h i)
    rw [dotProduct_add, dotProduct_smul, (E.w210525 (w499190.1 v).1 (w499190.1 v).2.2 z i o).1, smul_eq_mul]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  generalize w225860 p H μ N ν A * g.map j = Γ at U c w512847
  obtain ⟨Γ', e⟩ := U.2.1
  choose M hM using fun i j => mem_span_singleton.1 (w780697 i j)
  have e' : Γ' * Γ = _ := (isRegular_of_isLeftRegular_det (w499337 P.1 U).1).1 (show Γ * _ = Γ * (p : A) ^ (2 * (2 * N)) • 1 by
    rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have e1 : ex H Z' * (1 + (p : A) ^ (k - 2 * (2 * N)) • (Γ * of M * Γ')) * Γ = Γ * (ex H Z * u) := by
    rw [← mul_assoc Γ (ex H Z), w928654 (Z' := Z') (w766342 (P.1.pow (2 * N)) (by
      rw [U.1, show Γ *ᵥ Z = (p : A) ^ (2 * N) • Z' from funext w512847, L.w758509, smul_mul_assoc])), mul_assoc, mul_assoc (ex H Z'),
      sub_eq_iff_eq_add'.1 (show u - 1 = (p : A) ^ k • of M from Matrix.ext hM), add_mul, mul_add Γ, smul_mul_assoc, mul_assoc _ Γ', e',
      mul_smul_comm, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega), mul_smul_comm, one_mul, mul_one, mul_one]
  exact ⟨U, _, ⟨_, w181556 P.1 U (w939312 (E.w107602 z) (w499190.1 u1).1) e1, rfl⟩, by
    rw [mul_assoc, e1, ← mul_assoc, c, mul_assoc, mul_assoc]⟩

theorem w588020 : w355945 := w539001 fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w w384715 _ I _ _ _ _ _ P w952638 f =>
  ⟨K.w062938 I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.w361331 I.ok.1 P I.ok.2.2 f q w.2.1 (w782877 (mem_span_singleton_self _) (w972394 w) (w411717 w952638 w384715)) h).2⟩

end w581521.w556393.w926680
