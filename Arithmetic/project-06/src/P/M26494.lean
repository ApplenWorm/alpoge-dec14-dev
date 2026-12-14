module
public import P.M89702

@[expose] public section

open w387988 UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace w461327.H
variable {P Q : w196953} {σ ρ : ℂ ≃+* ℂ} {p N : ℕ} {O : ValuationSubring ℂ} {X Y Z : w935529} {τ : ℍ}

theorem w450410 (hp : p.Prime) {a n : ℕ} (h : X.det = (p ^ a * n : ℕ)) (hn : ¬p ∣ n) : v201174 p X = n := by
  rw [v201174, h, Int.natAbs_natCast, Nat.ordCompl_pow_mul_of_not_dvd a hp hn]

theorem v232785 (p : ℕ) (h : 0 < X.det) : X.det = (p ^ X.det.natAbs.factorization p * v201174 p X : ℕ) := by
  rw [v201174, Nat.ordProj_mul_ordCompl_eq_self, Int.natAbs_of_nonneg h.le]

theorem v224196 (hp : p.Prime) (c : w106374 p τ) {t : Fin 3 → ℍ} (ht : ∀ k, ∃ σ : ℂ ≃+* ℂ, σ (w949631 τ) = w949631 (t k))
    (a : v785893 X) (b : v785893 Y) (hX : w891620 X (t 0) (t 1)) (hY : w891620 Y (t 1) (t 2)) (e : Y.det = X.det)
    (k : ¬(p : ℤ) ∣ X.det ∨ ¬(p : ℤ) ^ 2 ∣ X.det ∧ v040221 p (Y * X) = 0) :
    ∃ g : SL(2, ℤ), Y * X = X.det • g.1 ∧ t 2 = g • t 0 := by
  have m := w528651 hY hX
  obtain ⟨l, Z, w702372, pr, z⟩ := w288477 m.1.ne'
  have w512847 := (w074843 w702372).1 (z ▸ m)
  have d := congrArg det z
  rw [det_mul, e, det_smul, Fintype.card_fin] at d
  have q := (c t X Y Z ht a b pr hX hY w512847).2
  rw [show v201174 p Y = v201174 p X by rw [v201174, v201174, e], Nat.gcd_self, sq, mul_eq_right₀ (mul_self_ne_zero.2
    (show v201174 p X ≠ 0 from (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 hX.1.ne')).ne'))] at q
  have pi := Nat.prime_iff_prime_int.1 hp
  have w617143 : Z.det = 1 := by
    have f := v232785 p w512847.1
    rw [q, mul_one] at f
    by_contra n
    have w269440 : (p : ℤ) ∣ Z.det := f ▸ Int.natCast_dvd_natCast.2 (dvd_pow_self p fun z => n (by simpa [z] using f))
    have w287158 := (pi.dvd_or_dvd (d ▸ w269440.mul_left _)).elim id id
    obtain ⟨w456038, w475049⟩ := k.resolve_left (not_not.2 w287158)
    have := Fact.mk hp
    rw [z, w048352, smul_eq_zero] at w475049
    rcases w475049 with w475049 | w475049
    · obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 w475049
      obtain ⟨x, hx⟩ := w287158
      rw [hx] at d w456038
      have : x * x = l ^ 2 * Z.det := mul_left_cancel₀ (pow_ne_zero 2 pi.ne_zero) (by linear_combination d)
      exact w456038 (sq (p : ℤ) ▸ mul_dvd_mul_left _ ((pi.dvd_or_dvd (this ▸ w269440.mul_left _)).elim id id))
    · exact pi.not_unit (pr p (Z.map (· / (p : ℤ))) (Matrix.ext fun i j => (Int.mul_ediv_cancel'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun w475049 i) j))).symm))
  rw [w617143, mul_one, sq] at d
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g.1 = Z := ⟨⟨Z, w617143⟩, rfl⟩
  have := w936267 w512847 (w919259 g _)
  rcases mul_self_eq_mul_self_iff.1 d with d | d
  · exact ⟨g, d ▸ z, this⟩
  · exact ⟨-g, by rw [d, z, SpecialLinearGroup.coe_neg, neg_smul_neg], by rwa [ModularGroup.SL_neg_smul]⟩

theorem v037707 (n : 1 < N) {M : w892617 N} (h : v667774 σ P Q N M) {g : SL(2, ℤ)} (e : Q.τ = g • τ) :
    ∃ R : w196953, R.τ = τ ∧ R.c₄ = Q.c₄ ∧ R.c₆ = Q.c₆ ∧ ∀ N M, 1 < N → v667774 σ P Q N M → v667774 σ P R N (v040221 N g.1.adjugate * M) := by
  obtain ⟨R, a, b⟩ := w317189 g⁻¹ Q
  exact ⟨R, by rw [a, e, inv_smul_smul], (b N n).1.symm, (b N n).2.1.symm, fun N M n h => w063407 h (b N n)⟩

variable (S : v405171) (C : v089376) (I : w378099) (hp : p.Prime) (c : w106374 p P.τ) (cm : w192991 P.τ) (pr : v785893 X)
  (hX : w891620 X P.τ Q.τ) (d : ¬(p : ℤ) ∣ X.det)
include C I hp c cm pr hX d

theorem v940944 (h4 : σ P.c₄ = Q.c₄) (w911673 : σ P.c₆ = Q.c₆) : ∃ R : w196953, R.τ = P.τ ∧ ∀ N M, 1 < N → IsUnit (X.det : ZMod N) →
    v667774 σ P Q N M → ∃ B, v667774 (σ.trans σ) P R N B ∧ ((v040221 N X.adjugate * M) ^ 2 = (X.det : ZMod N) • B ∨
      (v040221 N X.adjugate * M) ^ 2 = -((X.det : ZMod N) • B)) := by
  obtain ⟨Q', w862949, w330112⟩ := (C σ Q).1
  have j : σ (w949631 P.τ) = w949631 Q.τ := by rw [v638593, v638593, map_pow, h4]
  have j' : σ (w949631 Q.τ) = w949631 Q'.τ := by rw [v638593, v638593, map_pow, w862949]
  obtain ⟨Y, hY, e, w864074, k⟩ := I σ P Q Q Q' X cm hX j j'
  obtain ⟨g, g1, g2⟩ := v224196 hp c (t := ![P.τ, Q.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩,
    Fin.forall_fin_two.2 ⟨⟨σ, j⟩, σ.trans σ, (congrArg σ j).trans j'⟩⟩) pr (w864074 pr) hX hY e (.inl d)
  obtain ⟨R, a, b⟩ := w317189 g⁻¹ Q'
  refine ⟨R, by rw [a, show Q'.τ = g • P.τ from g2, inv_smul_smul], fun N M n u h => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨M', h', -⟩ := ((C σ Q).2 Q' ((C σ P).2 Q cm h4 w911673).1 w862949 w330112).2 N n
  refine ⟨v040221 N (g⁻¹).1 * (M' * M), (w063407 (w063407 h h') (b N n) :), ?_⟩
  have a1 : (v040221 N X).adjugate * (v040221 N Y).adjugate = (X.det : ZMod N) • v040221 N (g⁻¹).1 := by
    rw [← adjugate_mul_distrib, ← w574632, g1, w048352, adjugate_smul, ← w952884]; simp
  have a2 : (X.det : ZMod N) • (v040221 N X.adjugate * M) ^ 2 =
      (X.det : ZMod N) • (v040221 N (g⁻¹).1 * (v040221 N Y * M) * (v040221 N X).adjugate * M) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← a1, mul_assoc _ _ (_ * M), ← mul_assoc _ _ M,
      adjugate_mul, w019863, e, w952884, sq]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  rw [u.smul_left_cancel] at a2
  refine (k N M M' n h h').imp (fun k => ?_) fun k => ?_ <;>
    simp only [a2, k, mul_neg, neg_mul, mul_assoc, ← mul_assoc (v040221 N X), mul_adjugate, w019863, smul_mul_assoc,
      mul_smul_comm, one_mul]

include S

theorem v413562 [Fact p.Prime] {q : ℕ} [Fact q.Prime] (w105579 : (2 : ZMod q) ≠ 0) (p2 : (2 : ZMod p) ≠ 0)
    (hq : X.det = 1 ∨ ¬IsSquare (X.det : ZMod q)) (o : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O) (op : (6 * p : ℂ)⁻¹ ∈ O)
    (co : P.c₄ ∈ O) {M : w892617 p} {M' : w892617 (p * q)} (h : v667774 σ P Q p M) (h' : v667774 σ P Q _ M') (m : M'.det = 1)
    (w674330 : w316979 O σ P p) (w399631 : w316979 O (σ.trans σ) P p) (w514551 : w316979 O (σ.trans σ) P (p * q))
    (ne : (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆)) :
    (v040221 p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, v040221 p X.adjugate * M ≠ k • 1 := by
  have p1 := hp.one_lt
  have q0 := (Fact.out : q.Prime)
  have n1 : 1 < p * q := one_lt_mul'' p1 q0.one_lt
  have u : (X.det : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 d
  obtain ⟨R, r, k⟩ := v940944 C I hp c cm pr hX d h.1 h.2.1
  obtain ⟨B, w747348, w583709⟩ := k p M p1 u.isUnit h
  obtain ⟨s1, s2⟩ := w118672 S p1 op co r w747348 w399631
  have mm := w732955 S p1 h (w313782 hp.pos q0.pos h')
  have w457948 : M.det = 1 := by
    have := (ZMod.castHom (dvd_mul_right p q) (ZMod p)).map_det M'
    rw [m, map_one] at this
    rcases mm with e | e <;> rw [e] <;> simpa [det_neg] using this.symm
  refine ⟨?_, fun t e => ?_⟩
  · have : B ^ 12 = 1 := by rw [show 12 = 6 * 2 from rfl, pow_mul]; rcases s1 with e | e <;> simp [e]
    rw [show 24 = 2 * 12 from rfl, pow_mul]
    rcases w583709 with e | e <;> simp only [e, Even.neg_pow (n := 12) (by decide), smul_pow, this]
  have t2 : (X.det : ZMod p) = t ^ 2 := by simpa [w952884, w019863, w457948, det_adjugate] using congrArg det e
  rcases hq with hq | hq
  · obtain ⟨R, a, b, f, g⟩ := v037707 p1 h (w936267 hX (w919259 ⟨X, hq⟩ _))
    rw [hq, Int.cast_one, eq_comm, sq_eq_one_iff] at t2
    obtain rfl := (w118672 S p1 op co a (g p M p1 h) w674330).2.2 (t2.imp (fun t => e.trans (by simp [t]))
      fun t => e.trans (by simp [t]))
    exact ne (Prod.ext b.symm f.symm)
  have e2 : (v040221 p X.adjugate * M) ^ 2 = (X.det : ZMod p) • 1 := by rw [e, smul_pow, one_pow, t2]
  obtain rfl := s2.2 (w583709.imp (fun b => (smul_right_injective _ u (e2.symm.trans b)).symm) fun b =>
    neg_eq_iff_eq_neg.1 (smul_right_injective _ u ((smul_neg _ _).trans (b.symm.trans e2))))
  have w145165 : (X.det : ZMod q) ≠ 0 := fun z => hq (z ▸ IsSquare.zero)
  obtain ⟨B', c1, c2⟩ := k _ M' n1 ((ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 d).mul_left
      ((Nat.prime_iff_prime_int.1 q0).coprime_iff_not_dvd.2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 w145165)))) h'
  have w915672 := (w118672 S n1 o co rfl c1 w514551).2.1 rfl
  have mp : ∀ {r : ℕ} (f : ZMod (p * q) →+* ZMod r) (s : ℤ), (v040221 _ X.adjugate * M') ^ 2 = (s : ZMod (p * q)) • 1 →
      (v040221 r X.adjugate * M'.map f) ^ 2 = (s : ZMod r) • 1 := fun f s e => by
    have := congrArg f.mapMatrix e
    rw [map_pow, map_mul, Int.cast_smul_eq_zsmul, map_zsmul, map_one] at this
    rw [Int.cast_smul_eq_zsmul, ← this]
    congr 2; ext; simp
  have : (v040221 _ X.adjugate * M') ^ 2 = (X.det : ZMod (p * q)) • 1 ∨
      (v040221 _ X.adjugate * M') ^ 2 = ((-X.det : ℤ) : ZMod (p * q)) • 1 := by
    rcases c2 with a | a <;> rcases w915672 with b | b <;> simp [a, b]
  rcases this with a | a
  · have a1 := mp (ZMod.castHom (dvd_mul_left q p) (ZMod q)) _ a
    have a2 : (v040221 q X.adjugate * M'.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))).det = X.det := by
      have := (ZMod.castHom (dvd_mul_left q p) (ZMod q)).map_det M'
      rw [m, map_one, RingHom.mapMatrix_apply] at this
      simp [w952884, w019863, ← this, det_adjugate]
    generalize v040221 q X.adjugate * _ = A at a1 a2
    rw [det_fin_two] at a2
    simp [sq, w536605, mul_apply] at a1
    exact hq ⟨(A 0 0 + A 1 1) / 2, by field_simp; linear_combination -a1.1 - a1.2.2.2 - 2 * a2⟩
  · have a1 := mp (ZMod.castHom (dvd_mul_right p q) (ZMod p)) _ a
    have : (X.det : ZMod p) • (1 : w892617 p) = ((-X.det : ℤ) : ZMod p) • 1 := by
      rw [← a1, ← e2]; rcases mm with e | e <;> simp [e]
    have := (w536605.1 this).1
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_neg] at this
    exact mul_ne_zero p2 u (by linear_combination this)

end w461327.H
