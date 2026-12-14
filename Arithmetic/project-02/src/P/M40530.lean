module
public import P.M23183
public import P.M83132
public import P.M69993

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]
set_option linter.unusedSectionVars false

theorem w917704 {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := w065783 ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem w910817 (d : Derivation k F F) (P : v921748 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := w497903 (w143784 P P.w622521.2.1) (w811652 P P.w622521.2.1)
  obtain ⟨s1, s2⟩ := hs P (w866409 P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => w161315 d P (w866409 P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩)) hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := w624270 P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.w622521.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right ((mul_le_of_le_one_left' (w866409 P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem w495545 (P : v921748 k F) {u : F} (hu : P.v121985 u = 1) : u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [v921748.v121985] at hu
  exact ⟨this, by rw [P.w719894 this, hu, P.w622521.1]⟩

theorem w910393 {d : Derivation k F F} (hd : d ≠ 0) (P : v921748 k F) [CharZero k] {w : F}
    (hw : P.1 w = 1) {n : ℕ} : P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (w123365 (w811652 P P.w622521.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n *
      (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (w910817 d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (w866409 P))

theorem w985506 {d : Derivation k F F} (hd : d ≠ 0) (P : v921748 k F) {u : F} (hu : P.v121985 u = 1) :
    d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (w123365 (w811652 P P.w622521.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (w495545 P hu).2, div_self ((P.1.ne_zero_iff).2 (w802482 P))]
  refine ⟨fun e => hd (w123365 (w811652 P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (w802482 P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (w910817 d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (w866409 P))

theorem w823926 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {f : F}
    (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := w275895 hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (w123365 inferInstance d e)

theorem w636393 {d : Derivation k F F} (hd : d ≠ 0) : ∃ W, w714403 d W := by
  obtain ⟨t, t₁, t₂⟩ := w034299 (k := k) (F := F)
  obtain ⟨s, hs⟩ := w497903 t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (w123365 t₂ d e)
  have fin : ∀ f : F, {P : v921748 k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | w085608
    · simp
    exact (v926655 w085608).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.v121985 (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union (v926655 t0)).subset fun P hP => ?_),
    fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.v121985 (d P.u) = 0 by
    rw [v921748.v121985, (w161315 d P c.1.1 s1 c.2.le c.1.2 (w866409 P).le (s2 _ (w866409 P).le)).antisymm
      (c.2.ge.trans (w910817 d P c.1.1)), WithZero.log_one, neg_neg])

theorem w197883 {W D : w385141 k F} (h : v410370 (W + D)) (hD : D ∈ w279957 k F) : v410370 W := fun E => by
  rw [h E, add_sub_right_comm, w099364 hD]

theorem w714403.v599583 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {W : w385141 k F}
    (h : w714403 d W) : v410370 W := by
  classical
  obtain ⟨t, ht, -⟩ := w034299 (k := k) (F := F)
  have t0 := w823926 hd ht
  have : w523590 k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have w417473 : φ RatFunc.X = t := by simp [φ]
  obtain ⟨w644953, W₀, h₀⟩ := w613443 (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := w522970 (RatFunc.adjoin_X (K := k))
  have w586492 := w336966 (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • v749107 (e none)).degree = 0 := by simp [h₀.v599583.v957260.1, w586492]
  obtain ⟨f, w085608, hf⟩ := w275805.1 (w569916 dg (by
    have := w199792 (W₀ + 2 • v749107 (e none))
    rw [dg, w586492] at this
    omega))
  have key : ∀ (Q : v921748 k F) (π : RatFunc k), ((v838904.v957874 φ).v163401 Q).v121985 π = 1 →
      Q.v121985 (d (φ π)) = (v838904.v957874 φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.v121985 (φ π) = (v838904.v957874 φ).e Q := ((v838904.v957874 φ).w732177 Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((v838904.v957874 φ).w126749 Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (w495545 _ hπ).1
    have u0 := pow_ne_zero (n + 1) (w802482 Q)
    have := w910393 hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.w719894 p0, o, hn, map_pow, Q.w622521.1, ← WithZero.exp_nsmul,
        div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [v921748.v121985, this, ← v921748.v121985, Q.v232594 (pow_ne_zero _ (w802482 Q)) (w985506 hd Q Q.w622521.2.1).1,
      ← zpow_natCast, Q.w674486, Q.w622521.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := w694836 (v838904.v957874 φ) h₀ (W := W + (w269440 k (d t) + w269440 k (φ f))) fun Q => by
    have a := congrArg (· ((v838904.v957874 φ).v163401 Q)) hf
    have b : Q.v121985 (φ f) = _ := (v838904.v957874 φ).w732177 Q f
    simp only [w042603, Finsupp.add_apply] at a ⊢
    rw [b, a]
    obtain ⟨o, ho⟩ := e.surjective ((v838904.v957874 φ).v163401 Q)
    cases o with
    | none =>
      have w214124 : t ≠ 0 := fun z => t0 (by simp [z])
      have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, v921748.w674486, e₁]; rfl)
      have c' : Q.v121985 t = -(v838904.v957874 φ).e Q := 
        w417473 ▸ ((v838904.v957874 φ).w732177 Q RatFunc.X).trans (by rw [← ho, e₁, mul_neg_one])
      rw [map_inv₀, w417473, d.leibniz_inv, smul_eq_mul, neg_mul, v921748.v121985, Valuation.map_neg, ← v921748.v121985,
        Q.v232594 (pow_ne_zero _ (inv_ne_zero w214124)) t0, inv_pow, ← zpow_natCast, ← zpow_neg,
        Q.w674486, c'] at c
      simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
      push_cast at c ⊢
      simp only [nsmul_eq_mul]
      push_cast
      linarith
    | some x =>
      have c := key Q (RatFunc.X - algebraMap k _ x) (by
        rw [← ho, ← w042603, e₂]
        simp)
      rw [map_sub, w417473, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
      simp only [← ho, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (by simp)]
      simp only [smul_zero, add_zero]
      linarith
  exact w197883 hω.v599583 (add_mem (w275805.2 ⟨_, t0, rfl⟩)
    (w275805.2 ⟨_, (_root_.map_ne_zero φ).2 w085608, rfl⟩))

end w563048.V

end
