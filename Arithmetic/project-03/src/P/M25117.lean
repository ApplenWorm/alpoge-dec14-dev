module
public import P.M03898
public import P.M60464

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K] {σ : v088177} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.w380327 → k[X][Y]}

section Helpers

variable {x y : K} {H : k[X][Y]} {n : ℕ}

omit [IsAlgClosed k] [w523590 k K] in
private theorem w694482 (hH : aevalAeval x y H = 0) {w : ℕ} {u v : k[X][Y]} (h : H ∣ u - v) :
    w916766 x y H n w u = w916766 x y H n w v := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg (aevalAeval x y) hc
  rw [map_sub, map_mul, hH, zero_mul, sub_eq_zero] at e
  rw [w916766, w916766, e]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w986967 (u : k[X][Y]) : w916766 x y H n 0 u = aevalAeval x y u := by
  simp [w916766]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w576203 (w : ℕ) (u v : k[X][Y]) :
    w916766 x y H n w (u + v) = w916766 x y H n w u + w916766 x y H n w v := by
  simp [w916766, add_div]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w435312 {α : Type} (s : Finset α) (w : ℕ) (u : α → k[X][Y]) :
    w916766 x y H n w (∑ a ∈ s, u a) = ∑ a ∈ s, w916766 x y H n w (u a) := by
  simp [w916766, map_sum, Finset.sum_div]

omit [IsAlgClosed k] [w523590 k K] in
private theorem v182947 (P : v921748 k K) (f : K) (m : ℕ) : P.v121985 (f ^ m) = m * P.v121985 f := by
  rw [← zpow_natCast, P.w674486]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w026659 {P : v921748 k K} {D : w385141 k K} {f : K} (hf : f ≠ 0) (h : f ∈ w169090 D) :
    -D P ≤ P.v121985 f := by
  have h' : P.1 f ≤ WithZero.exp (D P) := h P
  rw [P.w719894 hf, WithZero.exp_le_exp] at h'
  omega

omit [IsAlgClosed k] [w523590 k K] in
private theorem w278408 {P : v921748 k K} {D : w385141 k K} {f : K} (hf : f ≠ 0) :
    w279540 D f P ↔ P.v121985 f = -D P := by
  rw [w279540, P.w719894 hf]
  constructor
  · intro h
    have := WithZero.exp_injective h
    omega
  · intro h
    rw [h, neg_neg]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w075386 {P : v921748 k K} {D : w385141 k K} {f : K} (h : w279540 D f P) : f ≠ 0 := by
  rintro rfl
  rw [w279540, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

omit [IsAlgClosed k] [w523590 k K] in
private theorem w023522 {P : v921748 k K} {a b : K} (hb : b ≠ 0) (h : a ≠ 0 → P.v121985 b < P.v121985 a) : P.1 a < P.1 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 hb)
  · rw [P.w719894 ha, P.w719894 hb, WithZero.exp_lt_exp]
    have := h ha
    omega

omit [IsAlgClosed k] [w523590 k K] in
private theorem w034843 (P : v921748 k K) {x : K} (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (P.w866371 _).1 (by rw [P.w621130])
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial j a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
    exact mul_le_one' h hx

omit [IsAlgClosed k] [w523590 k K] in
private theorem w373482 (P : v921748 k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 :=
  (P.w866371 _).1 (by rw [P.w621130])

end Helpers

theorem w609803.v359278.w409720 {β : w609803 σ} {π : k[X]} {a : Fin β.r → k}
    (h : β.v359278 (G σ.w827718) N π a) (hA : σ.v420879 ξ υ G N) (hd : π.natDegree = β.d)
    (ha : Function.Injective a) : β.w565711 ξ (σ.w000012 ξ υ G N) π a := by
  obtain ⟨w829438, hsep, hΔ⟩ := hA.w915059.w761204
  have w736210 : aevalAeval ξ υ (G σ.w827718) = 0 := w829438.aeval_eq_zero
  have w452736 : 0 < π.natDegree := hd ▸ β.d_pos
  set n := σ.w095456
  set t := aeval ξ π with ht
  set f := σ.w000012 ξ υ G N
  set s0 := σ.s σ.w827718 0
  set τ : Fin β.r → K := fun i => t - algebraMap k K (a i) with hτ
  have w885425 : Transcendental k t := (w278631 hsep.1 w452736).1
  have w551961 : ∀ i, τ i ≠ 0 := fun i e => w885425 (by
    rw [hτ, sub_eq_zero] at e
    rw [e]
    exact isAlgebraic_algebraMap _)
  have w114966 : ∀ s, f s = w916766 ξ υ (G σ.w827718) n (σ.wt s) (N s) := fun s => rfl
  have w169137 : σ.wt s0 = 4 := σ.w778034 _ _
  have w629137 : σ.w462496 ξ υ G N σ.w827718 0 = f s0 := by
    rw [w114966, w169137]
    rfl
  have w467789 : f s0 ≠ 0 := w629137 ▸ hA.w915059.ne_zero σ.w827718
  have e1 : (∏ i, τ i) * f s0 ^ β.m = f β.eta * aeval ξ (derivative π) := by
    have e := w694482 (n := n) (w := 4 * β.m) w736210 h.eta
    have L : w916766 ξ υ (G σ.w827718) n (4 * β.m)
        ((∏ i, C (π - C (a i))) * N s0 ^ β.m) = (∏ i, τ i) * f s0 ^ β.m := by
      rw [show 4 * β.m = 0 + β.m * 4 by ring, w595581, w403825, w986967, map_prod, w114966,
        w169137]
      simp [hτ, ht]
    have R : w916766 ξ υ (G σ.w827718) n (4 * β.m)
        (N β.eta * (C (derivative π) * derivative (G σ.w827718) ^ σ.w095456)) =
        f β.eta * aeval ξ (derivative π) := by
      rw [← β.w755674, w595581, w114966]
      congr 1
      rw [w916766, map_mul, map_pow, aevalAeval_C, one_mul, mul_div_assoc, div_self (pow_ne_zero _ hΔ),
        mul_one]
    rw [← L, ← R]
    exact e
  have e2 : ∀ i e, τ i * f (β.bot i e) = f (β.top i e) * f β.eta ^ (e.val + 1) := by
    intro i e
    have e' := w694482 (n := n) (w := σ.wt (β.bot i e)) w736210 (h.factor i e)
    have L : w916766 ξ υ (G σ.w827718) n (σ.wt (β.bot i e)) (C (π - C (a i)) * N (β.bot i e)) =
        τ i * f (β.bot i e) := by
      rw [← zero_add (σ.wt (β.bot i e)), w595581, w986967]
      simp [hτ, ht, w114966]
    have R : w916766 ξ υ (G σ.w827718) n (σ.wt (β.bot i e)) (N (β.top i e) * N β.eta ^ (e.val + 1)) =
        f (β.top i e) * f β.eta ^ (e.val + 1) := by
      rw [β.w935412, w595581, w403825]
    rw [← L, ← R]
    exact e'
  have w694113 : ∀ i, f s0 ^ β.M = τ i * f (β.w610401 i) +
      ∑ e, f (β.w129921 i e) * (f (β.top i e) * f (β.bot i e)) := by
    intro i
    have e' := w694482 (n := n) (w := 4 * β.M) w736210 (h.w096180 i)
    have L : w916766 ξ υ (G σ.w827718) n (4 * β.M) (N s0 ^ β.M) = f s0 ^ β.M := by
      rw [show 4 * β.M = β.M * 4 by ring, w403825, w114966, w169137]
    have R : w916766 ξ υ (G σ.w827718) n (4 * β.M) (C (π - C (a i)) * N (β.w610401 i) +
        ∑ e, N (β.w129921 i e) * (N (β.top i e) * N (β.bot i e))) =
        τ i * f (β.w610401 i) + ∑ e, f (β.w129921 i e) * (f (β.top i e) * f (β.bot i e)) := by
      rw [w576203, w435312]
      congr 1
      · rw [← β.w043399 i, ← zero_add (σ.wt (β.w610401 i)), w595581, w986967]
        simp [hτ, ht, w114966]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [← β.w005716 i e, ← mul_assoc, w595581, w595581, mul_assoc]
    rw [← L, ← R]
    exact e'
  have w034449 : (∏ i, τ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => w551961 i
  have w130035 : (∏ i, τ i) * f s0 ^ β.m ≠ 0 := mul_ne_zero w034449 (pow_ne_zero _ w467789)
  rw [e1] at w130035
  have w707163 : f β.eta ≠ 0 := left_ne_zero_of_mul w130035
  have w265341 : aeval ξ (derivative π) ≠ 0 := right_ne_zero_of_mul w130035
  have hdt : w093574 k ξ t = aeval ξ (derivative π) := by
    rw [ht, Derivation.map_aeval, w853243 hsep, smul_eq_mul, mul_one]
  have w082701 : w903725 k t := (w646193 hsep).2 (hdt ▸ w265341)
  have w636969 : ∀ P, w084503 k t P = w963748 k ξ P + P.v121985 (aeval ξ (derivative π)) := by
    intro P
    rw [← w038727 w082701, w101210 hsep w082701, Finsupp.add_apply, w042603, hdt]
  have w800715 : ∀ (P : v921748 k K) s, f s ≠ 0 → -(σ.wt s * w963748 k ξ P) ≤ P.v121985 (f s) := by
    intro P s hs
    have := w026659 (P := P) hs (hA.mem s)
    simpa [Finsupp.smul_apply, smul_eq_mul] using this
  have w065186 : ∀ P : v921748 k K, P.v121985 (∏ i, τ i) + β.m * P.v121985 (f s0) =
      P.v121985 (f β.eta) + P.v121985 (aeval ξ (derivative π)) := by
    intro P
    have := congrArg P.v121985 e1
    rwa [P.v232594 w034449 (pow_ne_zero _ w467789), P.v232594 w707163 w265341, v182947] at this
  have w086107 : ∀ P : v921748 k K, P.1 ξ ≤ 1 → P.v121985 (f s0) = -(4 * w963748 k ξ P) := by
    intro P hP
    have hc := ((hA.w667821 σ.w827718).tow449565.w709603 P).1
      (by rw [← v088177.w940468, hA.w598979]; exact hP)
    rw [w629137] at hc
    rw [(w278408 w467789).1 hc]
    simp [Finsupp.smul_apply]
  have hinf : ∀ P : v921748 k K, ¬P.1 ξ ≤ 1 → P.v121985 ξ = -1 ∧ P.v121985 t = -β.d := by
    intro P hP
    have h1 := hA.w595605 P
    have h2 : P.v121985 ξ < 0 := lt_of_not_ge fun c => hP ((P.w866371 _).1 c)
    have hξ : P.v121985 ξ = -1 := by omega
    refine ⟨hξ, ?_⟩
    have e := congrArg (· P) (w611854 ξ w452736)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, w042603, hξ] at e
    rw [hd] at e
    have w579870 : (0 : ℤ) < β.d := by exact_mod_cast β.d_pos
    rw [← ht, show max (- -1 : ℤ) 0 = 1 by norm_num, mul_one] at e
    omega
  have hreg : ∀ P : v921748 k K, P.1 ξ ≤ 1 → P.1 t ≤ 1 := fun P hP => w034843 P hP π
  have w044217 : ∀ (P : v921748 k K) i, P.1 ξ ≤ 1 → P.1 (τ i) ≤ 1 := fun P i hP =>
    P.1.map_sub_le (hreg P hP) (w373482 P _)
  have w573571 : ∀ P : v921748 k K, P.1 ξ ≤ 1 → 0 ≤ w084503 k t P := fun P hP =>
    (P.w866371 _).2 (w182509 P (hreg P hP))
  refine ⟨ha, w082701, ?_, ?_, hinf⟩
  ·
    intro P hP w493388
    have hu : ∀ i, P.1 (τ i) = 1 := fun i => le_antisymm (w044217 P i hP) (not_lt.1 (w493388 i))
    have hpr : P.v121985 (∏ i, τ i) = 0 := by
      rw [v921748.v121985, map_prod, Finset.prod_eq_one fun i _ => hu i]
      simp
    have h1 := w065186 P
    have h2 := w086107 P hP
    have h3 := w800715 P β.eta w707163
    have h4 := w636969 P
    have h5 := w573571 P hP
    have hw := β.w755674
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast hw
    rw [hpr, h2] at h1
    show w084503 k t P = 0
    have key : w084503 k t P = -(P.v121985 (f β.eta) + σ.wt β.eta * w963748 k ξ P) := by
      linear_combination h4 - h1 + (w963748 k ξ P) * hw'
    linarith
  ·
    intro P i hPi
    have w713307 : P.1 (τ i) < 1 := hPi
    have hP : P.1 ξ ≤ 1 := by
      by_contra hP
      have h1 := (hinf P hP).2
      have hti : t = τ i + algebraMap k K (a i) := by simp [hτ]
      have h2 : P.1 t ≤ 1 := by
        rw [hti]
        exact P.1.map_add_le w713307.le (w373482 P _)
      have := (P.w866371 t).2 h2
      have := β.d_pos
      omega
    have hu : ∀ j, j ≠ i → P.1 (τ j) = 1 := by
      intro j hj
      have hij : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hj (ha e).symm
      have hji : τ j = algebraMap k K (a i - a j) + τ i := by
        simp only [hτ, map_sub]
        ring
      rw [hji, Valuation.map_add_eq_of_lt_left, P.2.2 _ hij]
      rw [P.2.2 _ hij]
      exact w713307
    have hpr : P.v121985 (∏ j, τ j) = P.v121985 (τ i) := by
      unfold v921748.v121985
      rw [map_prod, Finset.prod_eq_single i (fun j _ hj => hu j hj) (fun h => absurd (Finset.mem_univ i) h)]
    have w210021 : 1 ≤ P.v121985 (τ i) := by
      have := (P.v456744 (w551961 i)).2 w713307
      omega
    have h0 := w086107 P hP
    have hg0 : f s0 ^ β.M ≠ 0 := pow_ne_zero _ w467789
    have w057484 : P.v121985 (f s0 ^ β.M) = -(4 * β.M * w963748 k ξ P) := by
      rw [v182947, h0]
      ring
    obtain ⟨e, he0, he⟩ : ∃ e, f (β.w129921 i e) * (f (β.top i e) * f (β.bot i e)) ≠ 0 ∧
        P.v121985 (f (β.w129921 i e) * (f (β.top i e) * f (β.bot i e))) ≤ P.v121985 (f s0 ^ β.M) := by
      by_contra w713276
      push Not at w713276
      have hlt : P.1 (τ i * f (β.w610401 i) + ∑ e, f (β.w129921 i e) * (f (β.top i e) * f (β.bot i e))) <
          P.1 (f s0 ^ β.M) := by
        refine Valuation.map_add_lt _ (w023522 hg0 fun hc => ?_)
          (Valuation.map_sum_lt _ ((_root_.map_ne_zero _).2 hg0) fun e _ => w023522 hg0 (w713276 e))
        have hc' := right_ne_zero_of_mul hc
        rw [P.v232594 (w551961 i) hc', w057484]
        have hl := w800715 P (β.w610401 i) hc'
        have hw : ((σ.wt (β.w610401 i) : ℕ) : ℤ) = 4 * β.M := by exact_mod_cast β.w043399 i
        rw [hw] at hl
        linarith
      rw [← w694113 i] at hlt
      exact lt_irrefl _ hlt
    have hc0 := left_ne_zero_of_mul he0
    have w802162 := right_ne_zero_of_mul he0
    have w846707 := left_ne_zero_of_mul w802162
    have w055743 := right_ne_zero_of_mul w802162
    rw [P.v232594 hc0 w802162, P.v232594 w846707 w055743, w057484] at he
    have lc := w800715 P _ hc0
    have lt := w800715 P _ w846707
    have lb := w800715 P _ w055743
    have hW : ((σ.wt (β.w129921 i e) : ℕ) : ℤ) + σ.wt (β.top i e) + σ.wt (β.bot i e) = 4 * β.M := by
      exact_mod_cast β.w005716 i e
    have w285079 : (σ.wt (β.w129921 i e) : ℤ) * w963748 k ξ P + σ.wt (β.top i e) * w963748 k ξ P +
        σ.wt (β.bot i e) * w963748 k ξ P = 4 * β.M * w963748 k ξ P := by
      rw [← hW]
      ring
    have w075224 : P.v121985 (f (β.top i e)) = -(σ.wt (β.top i e) * w963748 k ξ P) := by linarith
    have w476004 : P.v121985 (f (β.bot i e)) = -(σ.wt (β.bot i e) * w963748 k ξ P) := by linarith
    have hf2 := congrArg P.v121985 (e2 i e)
    rw [P.v232594 (w551961 i) w055743, P.v232594 w846707 (pow_ne_zero _ w707163), v182947, w075224, w476004] at hf2
    push_cast at hf2
    have hwb : ((σ.wt (β.bot i e) : ℕ) : ℤ) = σ.wt (β.top i e) + (e.val + 1) * σ.wt β.eta := by
      exact_mod_cast β.w935412 i e
    have hfac : P.v121985 (τ i) = (e.val + 1) * (P.v121985 (f β.eta) + σ.wt β.eta * w963748 k ξ P) := by
      linear_combination hf2 + w963748 k ξ P * hwb
    have h1 := w065186 P
    rw [hpr, h0] at h1
    have h4 := w636969 P
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast β.w755674
    have key : w084503 k t P = P.v121985 (τ i) - (P.v121985 (f β.eta) + σ.wt β.eta * w963748 k ξ P) := by
      linear_combination h4 - h1 + w963748 k ξ P * hw'
    have w197245 : w093574 k P.u (τ i) = w093574 k P.u t := by simp [hτ]
    have w496664 : w093574 k P.u t ≠ 0 := (w646193 (w847504 P)).1 w082701
    have hb := w852390 P (w551961 i)
    rw [w197245, P.w719894 w496664, WithZero.exp_le_exp] at hb
    have hq : P.v121985 (τ i) - 1 ≤ w084503 k t P := by
      show _ ≤ P.v121985 (w093574 k P.u t)
      linarith
    have w122121 : P.v121985 (f β.eta) + σ.wt β.eta * w963748 k ξ P = 1 := by
      have hle : P.v121985 (f β.eta) + σ.wt β.eta * w963748 k ξ P ≤ 1 := by linarith
      rcases le_or_gt (P.v121985 (f β.eta) + σ.wt β.eta * w963748 k ξ P) 0 with hn | hn
      · have : ((e.val : ℤ) + 1) * (P.v121985 (f β.eta) + σ.wt β.eta * w963748 k ξ P) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
        linarith
      · omega
    refine ⟨e, ?_, ?_, w707163, w122121, ?_, ?_⟩
    · show P.v121985 (τ i) = _
      rw [hfac, w122121, mul_one]
    · show w084503 k t P = _
      rw [key, hfac, w122121]
      ring
    · rw [w278408 w846707, w075224]
      simp [Finsupp.smul_apply]
    · rw [w278408 w055743, w476004]
      simp [Finsupp.smul_apply]

theorem w609803.v782116.w409720 {β : w609803 σ} {x : σ.w420227 → k} {y : β.w204133 → k}
    (h : w609803.v782116 y x) (hA : v088177.w847755 x ξ υ) :
    β.w565711 ξ (σ.w000012 ξ υ (v088177.w399135 x) (v088177.w872776 x)) (w609803.w270279 y)
      (w609803.w527508 y) := by
  have w795580 : (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
    simpa only [← C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j : Fin β.d => y (.coeff j)
  refine h.identities.w409720 hA.tov420879 ?_ fun i j hij => ?_
  · rw [w609803.w270279, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · by_contra w713276
    have := h.inverse i j w713276
    rw [hij, sub_self, zero_mul] at this
    exact zero_ne_one this

end w439130.w250134
