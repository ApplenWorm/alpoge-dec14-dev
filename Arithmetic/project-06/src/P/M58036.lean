module
public import P.M71879
public import P.M93909

@[expose] public section

open w387988 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace w461327.D
open H
variable {Y B B' E : w935529} {x x' z z' s t : ℍ} {σ : ℂ ≃+* ℂ} {l p : ℕ}

def w773707 (x s : ℍ) : Prop := ∃ σ : ℂ ≃+* ℂ, σ (w949631 x) = w949631 s
def w943908 (x : ℍ) (n : ℤ) : Prop := ∃ y Y, w773707 x y ∧ v785893 Y ∧ w891620 Y x y ∧ Y.det = n
def w767388 (l : ℕ) (x : ℍ) (B : w935529) : Prop :=
  ∀ y Y, w773707 x y → v785893 Y → w891620 Y x y → (l : ℤ) ∣ Y.det → v040221 l B * (v040221 l Y).adjugate = 0

theorem w773707.symm (h : w773707 s t) : w773707 t s := let ⟨σ, e⟩ := h; ⟨σ.symm, σ.symm_apply_eq.2 e.symm⟩
theorem w773707.trans (h : w773707 x s) (h' : w773707 s t) : w773707 x t :=
  let ⟨σ, e⟩ := h; let ⟨σ', e'⟩ := h'; ⟨σ.trans σ', by simp [e, e']⟩
theorem w069986 (σ : ℂ ≃+* ℂ) (s : ℍ) : ∃ t, σ (w949631 s) = w949631 t := (w202222.1 _).imp fun _ => Eq.symm

theorem w514114 {a b c k : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (h : a * b = k ^ 2 * c) :
    c * a.gcd b ^ 2 = a * b := by
  have w450000 : k ≠ 0 := fun z => mul_ne_zero ha.ne_zero hb.ne_zero (by simp [h, z])
  rw [h, mul_comm, Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne_zero) w450000 fun q => ?_]
  have := congrArg (·.factorization q) h
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul (pow_ne_zero 2 w450000) hc.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  have := ha.natFactorization_le_one q
  have := hb.natFactorization_le_one q
  have := hc.natFactorization_le_one q
  rw [Nat.factorization_gcd ha.ne_zero hb.ne_zero, Finsupp.inf_apply]
  omega

theorem w091428 (h : w106374 p x) {n : ℤ} (d : w943908 x n) : Squarefree (ordCompl[p] n.natAbs) := by
  obtain ⟨y, Y, a, b, c, rfl⟩ := d
  exact (h ![x, y, y] Y 1 Y (fun k => by
    fin_cases k
    exacts [⟨.refl _, rfl⟩, a, a]) b (w207312 (by simp)) b c (w171810 _) c).1

theorem w544576 [Fact l.Prime] (c : w192991 x) (g : w767388 l x B) (g' : w767388 l x' B') (j : w773707 x x') (b : w891620 B x z)
    (b' : w891620 B' x' z') (d : B.det = l) (d' : B'.det = l) (pr : v785893 E) (e : w891620 E x x') {n : ℤ}
    (w : w943908 x n) (w' : (l : ℤ) ∣ n) : ∃ W, w891620 W z z' ∧ W.det = E.det ∧ ((l : ℤ) ^ 2 ∣ E.det → v040221 l W = 0) := by
  have w702372 := (v023688 l).ne_zero
  by_cases u : (l : ℤ) ∣ E.det
  · obtain ⟨Z, a, f, h⟩ := v687809 (l := l) (e.v387518 (w633604 b)) (by
      simpa [w574632, w952884, adjugate_mul_distrib, w301901] using congrArg adjugate (g _ _ j pr e u))
    obtain rfl : E = Z * B := smul_right_injective _ w702372 (by
      simp only [← Matrix.smul_mul, ← f, Matrix.mul_assoc, adjugate_mul, d, Matrix.mul_smul, Matrix.mul_one])
    refine ⟨_, b'.v387518 a, by rw [det_mul, det_mul, d, d', mul_comm], fun v => ?_⟩
    rw [det_mul, d, sq, mul_dvd_mul_iff_right w702372, ← w161724] at v
    have := g' _ _ j.symm (w789514 pr) (w633604 e) (by rwa [w161724])
    rw [w952884, w301901] at this
    have k := w749489 v
    rw [w952884, w301901] at k
    rw [w574632, ← w301901 (v040221 l Z)]
    exact w118672 (w783217 pr) this (by rw [w574632, ← Matrix.mul_assoc, k, Matrix.zero_mul])
  · obtain ⟨y, Y, a, w864074, w234395, rfl⟩ := w
    obtain ⟨Y', w453090, w733044⟩ := w767861 (w234395.v387518 (w633604 e))
    obtain ⟨k, f, h⟩ := w107570 c w864074 w234395 (w733044.v387518 e)
    have := w118672 (V := v040221 l B * (v040221 l E).adjugate) (w952884 l Y' ▸ w783217 (w789514 w453090)) (g' _ _ (j.symm.trans a)
      w453090 w733044 (((v023688 l).dvd_or_dvd (by rw [← det_mul, h]; exact w'.mul_left _)).resolve_right u)) (by
        rw [Matrix.mul_assoc, ← adjugate_mul_distrib, ← w574632, f, w048352, adjugate_smul, Matrix.mul_smul,
          g _ _ a w864074 w234395 w', smul_zero])
    obtain ⟨W, a, -, h⟩ := v687809 (l := l) (b'.v387518 (e.v387518 (w633604 b))) (by
      rwa [w574632, w574632, w952884, ← w301901 (v040221 l E), ← adjugate_mul_distrib])
    rw [det_mul, det_mul, w161724, d, d'] at h
    exact ⟨W, a, mul_left_cancel₀ (pow_ne_zero 2 w702372) (by rw [← h]; ring),
      fun v => absurd ((dvd_pow_self _ two_ne_zero).trans v) u⟩

variable (hC : v089376) (hI : w378099)
include hC hI

theorem w617698 (c : w192991 x) (a : w773707 x s) (b : w773707 x t) (pr : v785893 Y) (h : w891620 Y s t) : w943908 x Y.det := by
  obtain ⟨σ, e⟩ := a.symm
  obtain ⟨y, f⟩ := w069986 σ t
  obtain ⟨Z, u, v, w⟩ := move hI (w495080 hC c a.choose_spec) h e f
  exact ⟨y, Z, b.trans ⟨σ, f⟩, w pr, u, v⟩

theorem w285875 (c : w192991 x) (h : ∀ n, w943908 x n → Squarefree (ordCompl[p] n.natAbs)) : w106374 p x :=
  fun t X Y Z j w043532 w864074 w851574 w766565 w234395 w519884 => by
    have a := h _ (w617698 hC hI c (j 0) (j 1) w043532 w766565)
    obtain ⟨k, -, e⟩ := w107570 (w495080 hC c (j 0).choose_spec) w851574 w519884 (w234395.v387518 w766565)
    refine ⟨a, w514114 (k := ordCompl[p] k.natAbs) a (h _ (w617698 hC hI c (j 1) (j 2) w864074 w234395))
      (h _ (w617698 hC hI c (j 0) (j 2) w851574 w519884)) ?_⟩
    simp only [v201174, sq, ← Nat.ordCompl_mul, ← Int.natAbs_mul]
    rw [← sq, ← e, det_mul, mul_comm]

theorem w284972 [Fact l.Prime] (c : w192991 x) {N : ℕ} (w314287 : N ≠ 0) (hN : ∀ n, w943908 x n → n ∣ N) {n : ℤ} (w : w943908 x n)
    (w' : (l : ℤ) ∣ n) : ∃ B : w935529, B.det = l ∧ w767388 l x B := by
  obtain ⟨a, ⟨_, ⟨y, Y, j, pr, w234395, rfl⟩, u⟩, v⟩ : ∃ a, (∃ n, w943908 x n ∧ (l : ℤ) ^ (a + 1) ∣ n) ∧
      ¬∃ n, w943908 x n ∧ (l : ℤ) ^ (a + 1 + 1) ∣ n := by
    by_contra! k
    obtain ⟨m, a, b⟩ : ∃ n, w943908 x n ∧ (l : ℤ) ^ (N + 1) ∣ n := N.rec ⟨n, w, by simpa⟩ k
    have := Nat.le_of_dvd w314287.bot_lt (by exact_mod_cast b.trans (hN m a) : l ^ (N + 1) ∣ N)
    have := Nat.lt_pow_self (n := N + 1) (Fact.out : l.Prime).one_lt
    omega
  obtain ⟨B, d, -, e⟩ := v791119 (A := (v040221 l Y).adjugate) (by
    rw [← w952884, w019863, w161724, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (dvd_pow_self _ a.succ_ne_zero).trans u)
  refine ⟨B, d, fun y' Y' j' w634831 w733044 u' => w118672 (w952884 l Y ▸ w783217 (w789514 pr)) e (by_contra fun f => v ?_)⟩
  have h := w733044.v387518 (w633604 w234395)
  obtain ⟨R, w391192, w229224⟩ := w767861 h
  obtain ⟨k, w456038, w475049⟩ := w107570 (w666025 c w234395) w391192 w229224 h
  refine ⟨_, w617698 hC hI c j j' w391192 w229224, (v023688 l).pow_dvd_of_dvd_mul_left _ (a := k ^ 2) (fun z => f ?_) ?_⟩
  · rw [← w952884, ← w574632, w456038, w048352, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 ((v023688 l).dvd_of_dvd_pow z),
      zero_smul]
  · rw [← w475049, det_mul, w161724, pow_succ']
    exact mul_dvd_mul u' u

theorem w309715 [Fact l.Prime] (c : w192991 x) (g : w767388 l x B) (b : w891620 B x z) (d : B.det = l)
    (e : σ (w949631 x) = w949631 x') (f : σ (w949631 z) = w949631 z') : ∃ B', w891620 B' x' z' ∧ B'.det = l ∧ w767388 l x' B' := by
  obtain ⟨B', b', d', -⟩ := move hI c b e f
  rw [d] at d'
  refine ⟨B', b', d', fun y' Y' j pr w733044 u => ?_⟩
  obtain ⟨y, h⟩ := w069986 σ.symm y'
  have c' := w495080 hC c e
  obtain ⟨Y, w234395, w492105, w864074⟩ := move hI c' w733044 (σ.symm_apply_eq.2 e.symm) h
  obtain ⟨W, w333408, -, w371869⟩ := v687809 (l := l) (b.v387518 (w633604 w234395)) (by
    rw [w574632, w952884, g y Y ((w773707.trans ⟨σ, e⟩ j).trans ⟨_, h⟩) (w864074 pr) w234395 (w492105 ▸ u)])
  obtain ⟨W', w188576, w926970, -⟩ := move hI (w666025 c w234395) w333408 (σ.symm_apply_eq.1 h).symm f
  rw [det_mul, w161724, d, sq, mul_assoc, mul_right_inj' (v023688 l).ne_zero] at w371869
  have k : v040221 l (B' * (B'.adjugate * W')) = 0 :=
    w156057.2 ⟨W', by rw [← Matrix.mul_assoc, mul_adjugate, d', smul_one_mul]⟩
  rw [← w952884, ← w574632]
  rcases v484508 (w666025 c' w733044) (w789514 pr) (w633604 w733044) ((w633604 b').v387518 w188576) (by
    rw [det_mul, w161724, w161724, d', w926970, ← w371869, w492105]) with r | r
  · rwa [← r]
  · rwa [r, Matrix.mul_neg, ← neg_one_smul ℤ, w048352, smul_eq_zero_iff_right (by simp)] at k

variable [Fact p.Prime] {K : Type} [Field K] {ι : K →+* ℂ} {φ : w892617 p}

theorem w989123 (N : ℕ) (w314287 : N ≠ 0) (hN : ∀ n, w943908 x n → n ∣ N) (S : w386868 ι x φ) :
    ∃ (τ' : ℍ) (φ' : w892617 p), w386868 ι τ' φ' ∧ φ'.det = φ.det ∧ w106374 p τ' := by
  induction N using Nat.strong_induction_on generalizing x φ with | _ N ih => ?_
  by_cases q : ∀ n, w943908 x n → Squarefree (ordCompl[p] n.natAbs)
  · exact ⟨x, φ, S, rfl, w285875 hC hI S.cm q⟩
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at q
  obtain ⟨n, w, l, hl, q⟩ := q
  have := Fact.mk hl
  have w187560 : (l : ℤ) * l ∣ n := by exact_mod_cast Int.natCast_dvd.2 (q.trans (Nat.ordCompl_dvd _ _))
  have w247127 := dvd_of_mul_left_dvd w187560
  have w502155 := w187560.trans (hN n w)
  have w814071 : (l : ZMod p) ≠ 0 := fun z => Nat.not_dvd_ordCompl Fact.out
    (Int.natAbs_ne_zero.2 (ne_zero_of_dvd_ne_zero (by simpa) (hN n w)))
    (((ZMod.natCast_eq_zero_iff _ _).1 z).trans (dvd_of_mul_left_dvd q))
  obtain ⟨B, d, g⟩ := w284972 hC hI S.cm w314287 hN w w247127
  obtain ⟨z, b⟩ := w373349 (X := B) x (by rw [d]; exact_mod_cast hl.pos)
  obtain ⟨N, rfl⟩ : l ∣ N := by exact_mod_cast dvd_of_mul_left_dvd w502155
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (v023688 l).ne_zero] at w502155
  have u : IsUnit (v040221 p B).det := by rw [w019863, d]; simpa
  have w966260 := right_ne_zero_of_mul w314287
  have w684624 := w666025 S.cm b
  have U := (isUnit_iff_isUnit_det _).2 u
  rw [← det_conj U φ]
  refine ih N (lt_mul_of_one_lt_left w966260.bot_lt hl.one_lt) (x := z) w966260 ?_ ⟨w684624, fun e => S.ne ?_, ?_, fun σ h => ?_⟩
  · rintro _ ⟨z', R, ⟨σ, f⟩, w391192, w229224, rfl⟩
    obtain ⟨x', e⟩ := w069986 σ x
    obtain ⟨B', b', d', g'⟩ := w309715 hC hI S.cm g b d e f
    obtain ⟨E, pE, w879939⟩ := w767861 ((w633604 b').v387518 (w229224.v387518 b))
    obtain ⟨W, w333408, w371869, k⟩ := w544576 S.cm g g' ⟨σ, e⟩ b b' d d' pE w879939 w w247127
    have h := hN _ ⟨x', E, ⟨σ, e⟩, pE, w879939, rfl⟩
    rw [Nat.cast_mul] at h
    by_cases v : (l : ℤ) ^ 2 ∣ E.det
    · obtain ⟨V, w246706, -, w285140⟩ := v687809 w333408 (k v)
      rw [← w371869, w285140, sq, mul_assoc, mul_dvd_mul_iff_left (v023688 l).ne_zero] at h
      exact (w004309 w684624 w391192 w229224 w246706).trans (dvd_of_mul_left_dvd h)
    refine (w004309 w684624 w391192 w229224 w333408).trans (w371869 ▸ ?_)
    by_cases v' : (l : ℤ) ∣ E.det
    · obtain ⟨m, hm⟩ := v'
      rw [hm, sq, mul_dvd_mul_iff_left (v023688 l).ne_zero] at v
      rw [hm, mul_dvd_mul_iff_left (v023688 l).ne_zero] at h
      exact hm ▸ ((v023688 l).coprime_iff_not_dvd.2 v).mul_dvd w502155 h
    · exact ((v023688 l).coprime_iff_not_dvd.2 v').symm.dvd_of_dvd_mul_left h
  · rw [← U.mul_right_eq_zero, ← nonsing_inv_mul_cancel_right _ (v040221 p B * φ) u, e, Matrix.zero_mul]
  · rw [trace_mul_cycle, nonsing_inv_mul _ u, Matrix.one_mul, S.tr]
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    have e := a ▸ w102934 r
    obtain ⟨z', f⟩ := w069986 σ z
    obtain ⟨B', b', d', g'⟩ := w309715 hC hI S.cm g b d e f
    obtain ⟨W, w333408, w371869, -⟩ := w544576 S.cm g g' ⟨σ, e⟩ b b' d d' (w207312 (by simp)) (w171810 _) w w247127
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := w574343 hC hI S.cm b (w207312 (d ▸ (v023688 l).squarefree)) a r
      (f.trans (v638593 w333408 (by simp [w371869])).symm)
    refine ⟨Q, Q', M', c, a1, a2, r', U.mul_right_cancel ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, o, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u]
    rw [← Matrix.mul_assoc, o, Matrix.smul_mul, Matrix.mul_assoc, k, Matrix.mul_smul, smul_comm]

omit [Fact p.Prime] in
theorem v903378 (hE : Ext) : w615998 := fun p _ K _ _ ι x φ _ S => by
  obtain ⟨j, hj⟩ := (hE K ι).2 (w949631 x) fun σ h => by
    obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
    rw [w102934 r, a]
  have f : {n | w943908 x n}.Finite := (Set.finite_iUnion (f := fun ι' : K →+* ℂ =>
    {n | ∃ y Y, ι' j = w949631 y ∧ v785893 Y ∧ w891620 Y x y ∧ Y.det = n}) fun ι' => Set.Subsingleton.finite (by
      rintro _ ⟨y, Y, a, b, c, rfl⟩ _ ⟨y', Y', a', b', c', rfl⟩
      obtain ⟨Z, u, v, w⟩ := move (σ := .refl _) hI S.cm c rfl (a.symm.trans a')
      exact v ▸ Int.dvd_antisymm u.1.le c'.1.le (w004309 S.cm (w b) u c') (w004309 S.cm b' c' u))).subset
    fun n ⟨y, Y, ⟨σ, a⟩, b⟩ => Set.mem_iUnion.2 ⟨σ.toRingHom.comp ι, y, Y, by simp [hj, a], b⟩
  refine w989123 hC hI (∏ n ∈ f.toFinset, n).natAbs (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun n h => ?_))
    (fun n h => Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 h))) S
  obtain ⟨_, _, _, _, c, rfl⟩ := f.mem_toFinset.1 h
  exact c.1.ne'

omit [Fact p.Prime] in
theorem v757872 : Dual := fun p hp K _ _ ι x φ _ S d0 ce => by
  obtain ⟨B, d, w277002, w450000⟩ := v791119 d0
  obtain ⟨z, b⟩ := w373349 (X := B) x (by rw [d]; exact_mod_cast hp.out.pos)
  have w684624 := w666025 S.cm b
  have pB := w207312 (d ▸ (v023688 p).squarefree)
  refine ⟨z, !![0, 0; 1, 0], B, ⟨w684624, fun e => by simpa using congrFun (congrFun e 1) 0, by simp, fun σ h => ?_⟩,
    by simp, w285875 hC hI w684624 ?_, b, d⟩
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    obtain ⟨z', f⟩ := w069986 σ z
    obtain ⟨-, -, M', Y, m, -, -, -, y, w492105, m0, o⟩ := v427928 hC hI S.cm b r f
    have U := (isUnit_iff_isUnit_det _).2 r.2.2.1
    obtain ⟨W, w333408, -, w371869⟩ := v687809 (l := p) (y.v387518 (a ▸ w633604 b)) (by
      rw [w574632, w952884]
      refine w118672 (mt U.mul_right_eq_zero.1 S.ne) ?_ ?_
      · rw [← smul_eq_zero_iff_right m0, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← o, Matrix.mul_assoc, w450000,
          Matrix.mul_zero]
      · rw [k, Matrix.mul_smul, ← Matrix.mul_assoc, w450000, Matrix.zero_mul, smul_zero])
    rw [det_mul, w161724, w492105, d, ← sq, left_eq_mul₀ (pow_ne_zero 2 (v023688 p).ne_zero)] at w371869
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := w574343 hC hI S.cm b pB a r (f.trans (v638593 w333408 w371869).symm)
    have e : M' 0 1 = 0 := by_contra fun e => w783217 (l := p) pB (ext fun i j => by
      have := congrFun (congrFun o 0) j
      simp only [mul_apply, Matrix.smul_apply, Fin.sum_univ_two, w277002, Pi.zero_apply, mul_zero, zero_mul, zero_add, smul_zero,
        mul_eq_zero_iff_left e] at this
      fin_cases i
      exacts [congrFun w277002 j, this])
    have n : M' 0 0 ≠ 0 := fun n => r'.2.2.1.ne_zero (by simp [det_fin_two, e, n])
    refine ⟨Q, Q', M', M' 1 1 / M' 0 0, a1, a2, r', ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [mul_apply, vecMul, dotProduct, e, n]
  · rintro _ ⟨z', R, ⟨σ, f⟩, w391192, w229224, rfl⟩
    obtain ⟨x', e⟩ := w069986 σ x
    obtain ⟨B', b', d', -⟩ := move hI S.cm b e f
    obtain ⟨E, pE, w879939⟩ := w767861 ((w633604 b').v387518 (w229224.v387518 b))
    refine (w091428 ce ⟨x', E, ⟨σ, e⟩, pE, w879939, rfl⟩).squarefree_of_dvd ((Nat.ordCompl_dvd_ordCompl_of_dvd
      (Int.natAbs_dvd_natAbs.2 (w004309 w684624 w391192 w229224 (b'.v387518 (w879939.v387518 (w633604 b))))) p).trans (dvd_of_eq ?_))
    rw [det_mul, det_mul, w161724, d', d, Int.natAbs_mul, Int.natAbs_mul, Nat.ordCompl_mul, Nat.ordCompl_mul]
    simp [hp.out.factorization_self, Nat.div_self hp.out.pos]

end w461327.D
