module
public import P.M79378
public import P.M51937

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, w523590 (k o) (K o)] {σ : v088177}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.w380327 → B[X][Y]}

namespace w609803

structure w885911 (β : w609803 σ) : Prop where
  w400744 : β.r * β.d ≤ β.m
  le_top : ∀ i e, 4 * β.d + 2 ≤ σ.wt (β.top i e)
  w772581 : ∀ i e, 4 * β.d + 4 ≤ σ.wt (β.w129921 i e)

def w188832 {r : ℕ} (ev : ∀ o, B →+* k o) (ξ : ∀ o, K o) (π : B[X]) (a : Fin r → B) : Prop :=
  ∀ o, (Function.Injective fun i => ev o (a i)) ∧ ∀ P : v921748 (k o) (K o), P.1 (ξ o) ≤ 1 →
    (∀ i, P.ev (aeval (ξ o) (π.map (ev o))) ≠ ev o (a i)) →
      P.v121985 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (P.ev (aeval (ξ o) (π.map (ev o))))) = 1

section Helpers

omit [∀ o, CharZero (k o)]

variable (h : σ.w983577 ev ξ υ G N) (o : Ω)
include h

omit [∀ o, IsAlgClosed (k o)] [∀ o, w523590 (k o) (K o)] in
private theorem w505124 :
    aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ≠ 0 :=
  (h o).w915059.w761204.2.2

omit [∀ o, IsAlgClosed (k o)] [∀ o, w523590 (k o) (K o)] in
private theorem w803586 {p : B[X][Y]} (hp : G σ.w827718 ∣ p) :
    aevalAeval (ξ o) (υ o) (p.map (mapRingHom (ev o))) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.map_mul, map_mul, (h o).w915059.w761204.1.aeval_eq_zero, zero_mul]

omit [∀ o, IsAlgClosed (k o)] [∀ o, w523590 (k o) (K o)] in
private theorem w956898 (w : ℕ) (u : B[X][Y]) :
    aevalAeval (ξ o) (υ o) (u.map (mapRingHom (ev o))) = σ.w487675 ev ξ υ G o w u *
      (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ w := by
  rw [v088177.w487675, v088177.w777204, w916766, ← pow_mul',
    div_mul_cancel₀ _ (pow_ne_zero _ (w505124 h o))]

private theorem w250800 {β : w609803 σ} {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d)
    {a : Fin β.r → B} (ha : w188832 ev ξ π a) :
    w008291 (ξ o) (σ.w487675 ev ξ υ G o 4 (N (σ.s σ.w827718 0))) (π.map (ev o)) β.d
      (fun i => ev o (a i)) := by
  have hA := h o
  have hc : (π.map (ev o)).coeff β.d = 1 := by rw [coeff_map, hπ, map_one]
  have heq : (π.map (ev o)).natDegree = β.d :=
    le_antisymm (natDegree_map_le.trans hd) (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have w920755 := (hA.w667821 σ.w827718).w720516
  have hx : w125730 (σ.w462496 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) σ.w827718) = ξ o := hA.w598979
  rw [hx] at w920755
  exact { w508246 := hA.w858492 ▸ σ.two_le
          w346957 := hA.w915059.w761204.2.1
          ne_zero := (hA.w667821 σ.w827718).v915263.1
          w720516 := w920755
          w595605 := hA.w595605
          monic := by rw [Monic, leadingCoeff, heq, hc]
          natDegree_eq := heq
          pos := β.d_pos
          injective := (ha o).1
          branch := (ha o).2 }

end Helpers

theorem w829844 (β : w609803 σ) (hβ : β.w885911) (h : σ.w983577 ev ξ υ G N) (hB : v140110 ev)
    {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : w188832 ev ξ π a) :
    ∃ (η : B[X][Y]) (T D E : Fin β.r → Fin (σ.w095456 * β.d) → B[X][Y]) (A : Fin β.r → B[X][Y]),
      σ.w086522 ev ξ υ G (σ.wt β.eta) η ∧
      (∀ i e, σ.w086522 ev ξ υ G (σ.wt (β.top i e)) (T i e)) ∧
      (∀ i e, σ.w086522 ev ξ υ G (σ.wt (β.bot i e)) (D i e)) ∧
      (∀ i e, σ.w086522 ev ξ υ G (σ.wt (β.w129921 i e)) (E i e)) ∧
      (∀ i, σ.w086522 ev ξ υ G (σ.wt (β.w610401 i)) (A i)) ∧
      G σ.w827718 ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.w827718 0) ^ β.m -
        η * (C (derivative π) * derivative (G σ.w827718) ^ σ.w095456) ∧
      (∀ i e, G σ.w827718 ∣ C (π - C (a i)) * D i e - T i e * η ^ (e.val + 1)) ∧
      ∀ i, G σ.w827718 ∣ N (σ.s σ.w827718 0) ^ β.M -
        (C (π - C (a i)) * A i + ∑ e, E i e * (T i e * D i e)) := by
  classical
  have hy := fun o => w505124 h o
  have hz : ∀ o, aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456 ≠ 0 :=
    fun o => pow_ne_zero _ (hy o)
  have hS := fun o => w250800 h o (β := β) hπ hd ha
  have w114966 := fun o w u => w956898 h o w u
  have w462571 : ∀ o (w : ℕ), aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^
      (w * σ.w095456) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^
        σ.w095456) ^ w := fun o w => pow_mul' _ _ _
  have w775492 : ∀ o i, aevalAeval (ξ o) (υ o) ((C (π - C (a i))).map (mapRingHom (ev o))) =
      aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)) := by
    intro o i
    simp [Polynomial.map_C]
  have w742565 : ∀ o, aevalAeval (ξ o) (υ o) ((C (derivative π)).map (mapRingHom (ev o))) =
      aeval (ξ o) (derivative (π.map (ev o))) := by
    intro o
    simp [Polynomial.map_C, Polynomial.derivative_map]
  have w779249 : ∀ o, aevalAeval (ξ o) (υ o) ((derivative (G σ.w827718) ^ σ.w095456).map (mapRingHom (ev o))) =
      aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456 := by
    intro o
    rw [Polynomial.map_pow, map_pow, Polynomial.derivative_map]
  have hP : ∀ o, aevalAeval (ξ o) (υ o) ((∏ i, C (π - C (a i))).map (mapRingHom (ev o))) =
      ∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) := by
    intro o
    rw [Polynomial.map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => w775492 o i
  obtain ⟨w447865, w093589, w916435⟩ := h.w160280 hB (J := Unit) (w := fun _ => σ.wt β.eta) (fun _ => σ.w123263 _)
    ((∏ i, C (π - C (a i))) * N (σ.s σ.w827718 0) ^ β.m)
    (fun _ => C (derivative π) * derivative (G σ.w827718) ^ σ.w095456) (fun o => by
      have w579870 := (hS o).v341076
      have he := div_mul_cancel₀ ((∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.w487675 ev ξ υ G o 4 (N (σ.s σ.w827718 0)) ^ β.m) w579870
      refine ⟨fun _ => (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.w487675 ev ξ υ G o 4 (N (σ.s σ.w827718 0)) ^ β.m / aeval (ξ o) (derivative (π.map (ev o))),
        fun _ => ((hS o).w037176 hβ.w400744 β.w755674 he).2.1, ?_⟩
      have e1 := β.w755674
      have w188328 : (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^
          (4 * β.m) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^
            σ.w095456) ^ σ.wt β.eta * aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^
            σ.w095456 := by rw [← e1, pow_succ]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, w114966 o 4, Polynomial.map_mul, map_mul, w742565,
        w779249, w462571, mul_pow, ← pow_mul, w188328]
      linear_combination (-((aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456))) * he)
  have w089498 : ∀ o, σ.w487675 ev ξ υ G o (σ.wt β.eta) (w447865 ()) * aeval (ξ o) (derivative (π.map (ev o))) = (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) * σ.w487675 ev ξ υ G o 4 (N (σ.s σ.w827718 0)) ^ β.m := by
    intro o
    have h0 := w803586 h o w916435
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
    rw [Polynomial.map_sub, map_sub, Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, w114966 o 4,
      Polynomial.map_mul, map_mul, Polynomial.map_mul, map_mul, w742565, w779249, w114966 o (σ.wt β.eta), mul_pow, ← pow_mul,
      ← β.w755674, pow_succ] at h0
    have w713276 : (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz o)) (hz o)
    refine mul_right_cancel₀ w713276 ?_
    linear_combination -h0
  have hE := fun o => (hS o).w037176 hβ.w400744 β.w755674 (w089498 o)
  have hfac : ∀ i (e : Fin (σ.w095456 * β.d)), ∃ u : Bool → B[X][Y],
      (∀ j, σ.w086522 ev ξ υ G (bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (u j)) ∧
      G σ.w827718 ∣ ∑ j, (bif j then -w447865 () ^ (e.val + 1) else C (π - C (a i))) * u j ∧
      ∀ o, ∀ Q ∈ {Q : v921748 (k o) (K o) | Q.v121985 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1},
        w279540 ((σ.wt (β.top i e) : ℤ) • w963748 (k o) (ξ o)) (σ.w487675 ev ξ υ G o (σ.wt (β.top i e)) (u true))
          Q := by
    intro i e
    refine h.w461884 hB (J := Bool)
      (w := fun j => bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (fun j => by cases j <;> exact σ.w123263 _)
      (fun j => bif j then -w447865 () ^ (e.val + 1) else C (π - C (a i))) true (σ.w095456 * β.d)
      (fun o => {Q : v921748 (k o) (K o) | Q.v121985 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1}) (fun o => ?_) (fun o Q hQ => ?_)
    · obtain ⟨w713276, -, -, hfin, hcard⟩ := (hS o).v288850 (ev o (a i))
      rw [(h o).w858492] at hcard
      let f : {Q : v921748 (k o) (K o) | Q.v121985 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1} →
          {P : v921748 (k o) (K o) // P.1 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) < 1} :=
        fun Q => ⟨Q.1, (v921748.v456744 _ w713276).1 (by rw [Q.2]; positivity)⟩
      have hf : Function.Injective f := fun Q Q' w038899 => Subtype.ext (by have := congrArg Subtype.val w038899; exact this)
      exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hcard⟩
    · have hQ' : Q.v121985 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = ((e.val + 1 : ℕ) : ℤ) := by push_cast; exact hQ
      obtain ⟨T, hT, D, hD, w039027, w868588⟩ := (hS o).w188078 (hE o).1 (hE o).2.1 i
        (fun P hP => (hE o).2.2 P i hP) (hβ.le_top i e) hQ' (Nat.succ_pos _)
      refine ⟨fun j => bif j then T else D, fun j => ?_, ?_, w868588⟩
      · cases j
        · simp only [Bool.cond_false]
          rw [β.w935412]
          exact hD
        · exact hT
      · rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        rw [Polynomial.map_neg, map_neg, Polynomial.map_pow, map_pow, w114966 o (σ.wt β.eta), w775492, w462571, w462571,
          β.w935412]
        linear_combination ((aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456)        ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ σ.wt β.eta) ^ (e.val + 1)) * w039027
  choose w532672 huF w418463 w239708 using hfac
  have w655007 : ∀ o i e, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) * σ.w487675 ev ξ υ G o (σ.wt (β.bot i e)) (w532672 i e false) = σ.w487675 ev ξ υ G o (σ.wt (β.top i e)) (w532672 i e true) * σ.w487675 ev ξ υ G o (σ.wt β.eta) (w447865 ()) ^ (e.val + 1) := by
    intro o i e
    have h0 := w803586 h o (w418463 i e)
    rw [Fintype.sum_bool] at h0
    simp only [Bool.cond_true, Bool.cond_false, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_pow, map_add, map_mul, map_neg, map_pow] at h0
    rw [w114966 o (σ.wt β.eta) (w447865 ()), w114966 o (σ.wt (β.top i e)) (w532672 i e true),
      w114966 o (σ.wt (β.bot i e)) (w532672 i e false), w775492] at h0
    have hb' : (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ σ.wt (β.bot i e) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ σ.wt β.eta) ^ (e.val + 1) := by
      rw [β.w935412]
      ring
    rw [hb'] at h0
    have hK : (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ σ.wt β.eta) ^ (e.val + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hz o)) (pow_ne_zero _ (pow_ne_zero _ (hz o)))
    refine mul_right_cancel₀ hK ?_
    linear_combination h0
  have w358853 : ∀ i, ∃ u : Option (Fin (σ.w095456 * β.d)) → B[X][Y],
      (∀ j, σ.w086522 ev ξ υ G (Option.elim j (σ.wt (β.w610401 i)) fun e => σ.wt (β.w129921 i e)) (u j)) ∧
      G σ.w827718 ∣ N (σ.s σ.w827718 0) ^ β.M -
        ∑ j, (Option.elim j (C (π - C (a i))) fun e => w532672 i e true * w532672 i e false) * u j := by
    intro i
    refine h.w160280 hB (w := fun j => Option.elim j (σ.wt (β.w610401 i)) fun e => σ.wt (β.w129921 i e))
      (fun j => by cases j <;> exact σ.w123263 _) _ _ (fun o => ?_)
    obtain ⟨α, hα, b, hb, hbz⟩ := (hS o).w632665 (hE o).1 i (fun P hP => (hE o).2.2 P i hP)
      (c := σ.w095456 * β.d) (M := β.M) (by rw [(h o).w858492]; rfl)
      (v := fun e => σ.wt (β.top i e)) (b := fun e => σ.wt (β.w129921 i e))
      (T := fun e => σ.w487675 ev ξ υ G o (σ.wt (β.top i e)) (w532672 i e true)) (D := fun e => σ.w487675 ev ξ υ G o (σ.wt (β.bot i e)) (w532672 i e false))
      (fun e => (huF i e true).2 o) (fun e => by rw [← β.w935412]; exact (huF i e false).2 o)
      (fun e => w655007 o i e) (fun e Q hQ => w239708 i e o Q hQ) (fun e => hβ.w772581 i e)
      (fun e => by rw [← β.w935412]; exact β.w005716 i e)
    refine ⟨fun j => Option.elim j α b, fun j => ?_, ?_⟩
    · cases j
      · simp only [Option.elim]
        rw [β.w043399]
        exact hα
      · exact hb _
    · have hsum : ∀ e : Fin (σ.w095456 * β.d),
          aevalAeval (ξ o) (υ o) ((w532672 i e true * w532672 i e false).map (mapRingHom (ev o))) *
            (b e * aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^
              (σ.wt (β.w129921 i e) * σ.w095456)) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ (4 * β.M) * (b e * (σ.w487675 ev ξ υ G o (σ.wt (β.top i e)) (w532672 i e true) * σ.w487675 ev ξ υ G o (σ.wt (β.bot i e)) (w532672 i e false))) := by
        intro e
        rw [Polynomial.map_mul, map_mul, w114966 o (σ.wt (β.top i e)), w114966 o (σ.wt (β.bot i e)), w462571,
          ← β.w005716 i e]
        ring
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [Finset.sum_congr rfl fun e _ => hsum e, ← Finset.mul_sum, Polynomial.map_pow, map_pow,
        w114966 o 4, w775492, w462571, β.w043399]
      linear_combination (aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ σ.w095456) ^ (4 * β.M) * hbz
  choose w918499 huB w600512 using w358853
  refine ⟨w447865 (), fun i e => w532672 i e true, fun i e => w532672 i e false, fun i e => w918499 i (some e), fun i => w918499 i none,
    w093589 (), fun i e => huF i e true, fun i e => huF i e false, fun i e => huB i (some e), fun i => huB i none,
    ?_, fun i e => ?_, fun i => ?_⟩
  · convert w916435 using 2
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · convert w418463 i e using 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    ring
  · have h1 := w600512 i
    rw [Fintype.sum_option] at h1
    simp only [Option.elim] at h1
    convert h1 using 3
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end w609803

end w439130.w250134
