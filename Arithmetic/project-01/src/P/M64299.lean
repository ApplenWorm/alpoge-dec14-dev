import P.M25132
import P.M01580
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w091329
open Filter w955610 E291425 ENNReal Polynomial
noncomputable section

theorem w817314 {ι : Type} [Fintype ι] (σ : w816080) (s : ι → σ.Q) (h : ∀ a ∈ v343061 s, σ.v721114 a) (h0 : ∀ i, s i ≠ 0)
    (i : ι) : σ.w338154 {q | (σ.w736026 q).valuation (s i) ≠ w874281 (σ.w736026 q) s} ≤ σ.w868153 s := by
  have h1 := σ.w886436 s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.w338154 _), ← σ.w041572 (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.w450563 _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.w430459 _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.w736026 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.w736026 q).valuation).2 (h0 j))
  have := (σ.w840212 q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.w736026 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.w736026 q).valuation (σ.w041711 q))] at this

theorem w311716 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : Ω) : w874281 O ![1, a] = max 1 (O.valuation a) := by
  simp [w874281, Finset.univ_fin2]

theorem v074849 : ∃ (σ : w816080) (T : σ.Q), σ.v721114 T ∧ σ.w868153 ![1, T] = 1 ∧ Transcendental w687479 T := by
  have hh : ∀ n : ℕ, v818239 ![1, ((n + 1 : ℕ) : w687479)] = Real.log (n + 1 : ℕ) := fun n => by
    obtain ⟨K⟩ : Nonempty v896959 := ⟨v896959.gen fun _ : Unit => 1⟩
    have h1 := (w466653 K fun j => algebraMap ℚ K.F (![1, ((n + 1 : ℕ) : ℚ)] j)).trans (w540021 (algebraMap ℚ K.F) _)
    rw [w168457, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight,
      Rat.logHeight₁_natCast] at h1
    refine Eq.trans (congrArg v818239 (funext fun j => ?_)) h1
    fin_cases j <;> simp
  obtain ⟨σ, n, w513829, hn⟩ : ∃ (σ : w816080) (n : σ.I → ℕ), (∀ i, Real.log (n i + 1 : ℕ) = σ.J i) ∧
      ∀ c, ∀ᶠ i in σ.U, c < n i := ⟨⟨ℕ, hyperfilter ℕ, fun n => Real.log (n + 1 : ℕ), (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mono_left Nat.hyperfilter_le_atTop⟩, id,
    fun _ => rfl, fun c => Nat.hyperfilter_le_atTop (eventually_gt_atTop c)⟩
  obtain ⟨T, r⟩ : ∃ T : σ.Q, ∀ᶠ i in σ.U, σ.rep T i = ((n i + 1 : ℕ) : w687479) :=
    ⟨_, σ.w992459 fun i => ((n i + 1 : ℕ) : w687479)⟩
  have g : σ.w868153 ![1, T] = 1 := (σ.w369019 ((r.and σ.w628979).mono fun i h => Eq.trans (congrArg v818239
    (funext fun j => by fin_cases j; exacts [h.2, h.1])) ((hh (n i)).trans (w513829 i)))).trans σ.w625267
  refine ⟨σ, T, ⟨⟨1, r.mono fun n h => ?_⟩, ?_, g.trans_ne one_ne_top⟩, g, fun h => ?_⟩
  · rw [h, ← map_natCast (algebraMap ℚ w687479), minpoly.eq_X_sub_C, natDegree_X_sub_C]
  · obtain ⟨c, hc⟩ := w137877 ⊥
    have := σ.v277031 (f := fun i => w618774 (σ.rep T i)) (g := σ.J) (C := c) zero_le_one le_rfl (r.mono fun n h => by
      rw [h, one_mul, zero_mul, zero_add]; exact hc _ (natCast_mem _ _))
    rwa [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one w687479 T
      (IsAlgClosed.degree_eq_one_of_irreducible w687479 (minpoly.irreducible h.isIntegral))
    have e := (r.and (σ.w704601 c)).mono fun _ h => h.1.symm.trans h.2
    obtain ⟨i, h1⟩ := e.exists
    obtain ⟨i', h2, h3⟩ := (e.and (hn (n i))).exists
    exact h3.ne (Nat.succ_injective (Nat.cast_injective (h1.trans h2.symm)))

section
variable {Ω : Type} [Field Ω] [Algebra w687479 Ω] {O : ValuationSubring Ω} (hO : Over w687479 O) {T : Ω}
include hO

theorem w494408 {c : w687479} (h : c ≠ 0) : O.valuation (algebraMap w687479 Ω c) = 1 := hO.w516769 h

theorem w153970 {a : w687479[X]} {m : ℕ} (h : a.natDegree ≤ m) : O.valuation (aeval T a) ≤ max 1 (O.valuation T) ^ m := by
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO _⟩)).trans ((pow_le_pow_left' (le_max_right 1 _) i).trans
    (pow_le_pow_right' (le_max_left _ _) ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans h)))

theorem w333017 (P : w687479) : O.valuation (aeval T (X - C P)) = max 1 (O.valuation T) ∨
    O.valuation (aeval T (X - C P)) < 1 ∧ max 1 (O.valuation T) = 1 := by
  rcases le_or_gt (O.valuation T) 1 with h | h
  · have := w153970 hO (T := T) (natDegree_X_sub_C_le P)
    rw [pow_one, max_eq_left h] at this
    rw [max_eq_left h]
    exact this.eq_or_lt.imp_right fun h => ⟨h, rfl⟩
  · rw [max_eq_right h.le, map_sub, aeval_X, aeval_C]
    exact .inl (O.valuation.map_sub_eq_of_lt_left ((O.valuation_le_one ⟨_, hO P⟩).trans_lt h))

theorem w541345 {P : w687479} (h : O.valuation (aeval T (X - C P)) < 1) (h1 : max 1 (O.valuation T) = 1) {a : w687479[X]}
    (h0 : a.eval P ≠ 0) : O.valuation (aeval T a) = 1 := by
  obtain ⟨b, e⟩ := X_sub_C_dvd_sub_C_eval (p := a) (a := P)
  have := w153970 hO (T := T) (le_refl b.natDegree)
  rw [h1, one_pow] at this
  rw [eq_add_of_sub_eq' e, map_add, aeval_C, O.valuation.map_add_eq_of_lt_left, w494408 hO h0]
  rw [w494408 hO h0, map_mul, map_mul]
  exact (mul_le_of_le_one_right' this).trans_lt h

end

theorem w633593 {σ : w816080} {T : σ.Q} (g1 : σ.w868153 ![1, T] = 1) {ι : Type} [Fintype ι] (a : ι → w687479[X]) {d : ℕ}
    (hd : ∀ i, (a i).natDegree ≤ d) : σ.w868153 (fun i => aeval T (a i)) ≤ d := by
  by_cases h : (fun i => aeval T (a i)) = 0
  · rw [h]; exact (σ.w130340 0).trans_le zero_le
  have := σ.w159508 _ ![1, T] h 1 d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, w311716]
    exact Finset.sup_le fun i _ => w153970 hO (hd i)
  rwa [Nat.cast_one, one_mul, g1, mul_one] at this

theorem v655071 {σ : w816080} {T : σ.Q} (hT : σ.v721114 T) (g1 : σ.w868153 ![1, T] = 1) (tr : Transcendental w687479 T)
    {B κ : Type} [Fintype B] [Fintype κ] {j : B → σ.Q} {u : B → κ → σ.Q} {m : ℕ} (hb : σ.w130151 j u m)
    {x : Fin 3 → w687479[X]} (x0 : ∀ i, x i ≠ 0) (w287158 : ∀ i, (x i).natDegree ≤ m) (β₀ : B) {c : w687479} (c0 : c ≠ 0)
    (w271445 : j β₀ * (aeval T (x 1) / aeval T (x 0) * (aeval T (x 2) / aeval T (x 0)) * algebraMap w687479 σ.Q c) = 1)
    (u0 : ∀ k, (∃ i, u β₀ k = aeval T (x i) / aeval T (x 0)) ∨ ∃ c ≠ 0, u β₀ k = algebraMap w687479 σ.Q c)
    (S : Finset w687479) (h : ∀ P ∈ S, (∀ i, (x i).eval P ≠ 0) ∧ ∃ (β : B) (a b : w687479[X]), a.eval P ≠ 0 ∧
      j β * aeval T ((X - C P) ^ 2 * b) = aeval T a) : S.card ≤ 4 * m := by
  classical
  have n0 : ∀ a : w687479[X], a ≠ 0 → aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  obtain ⟨E, hE⟩ := σ.v720589
  have w942729 : ∀ {ι : Type} (a : ι → w687479[X]), ∀ y ∈ v343061 fun i => aeval T (a i), σ.v721114 y := by
    have : ∀ a : w687479[X], aeval T a ∈ E := fun a => by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    rintro ι a _ ⟨i, k, rfl⟩
    exact (hE _).1 (div_mem (this _) (this _))
  have t0 : ![1, T] ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨ι', _, a', a1, a2, -⟩ := σ.w141509 ![1, T] (S.card * 2)
  let l : S → Fin 2 → w687479[X] := fun P => ![1, X - C P.1]
  have w702372 : ∀ P i, l P i ≠ 0 := fun P i => by fin_cases i; exacts [one_ne_zero, X_sub_C_ne_zero _]
  have A : ∀ O : ValuationSubring σ.Q, (∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)) →
      O.valuation (j β₀ / (∏ P ∈ S, aeval T (X - C P)) ^ 2) * w874281 O a' ≤ O.valuation (j β₀) ^ 1 * w874281 O a' ^ 0 :=
    fun O h => by
    rw [a1, w311716, map_div₀, map_pow, map_prod, Finset.prod_congr rfl h, Finset.prod_const, ← pow_mul, pow_one,
      pow_zero, mul_one, div_mul_cancel₀ _ (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')]
  have m1 := σ.w532125 a' (a2 t0) hb 1 0 0 (div_ne_zero (left_ne_zero_of_mul_eq_one w271445) (pow_ne_zero 2
    (Finset.prod_ne_zero_iff.2 fun P (_ : P ∈ S) => n0 _ (X_sub_C_ne_zero P)))) ∅
    ({q | ∃ i, (σ.w736026 q).valuation (aeval T (x i)) ≠ w874281 (σ.w736026 q) fun i => aeval T (x i)} ∪
      ⋃ P : S, {q | (σ.w736026 q).valuation (aeval T (l P 1)) ≠ w874281 (σ.w736026 q) fun i => aeval T (l P i)})
    (fun O hO => ?_) (fun q hq => ⟨β₀, fun k => ?_, A _ fun P hP => (w333017 (σ.w827284 q) P).resolve_right fun e => ?_⟩)
    fun _ h => h.elim
  · have w066881 := σ.w159508 ![1, T] a' t0 (S.card * 2) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
    have w894543 := (σ.w197649 _ (w942729 x) fun i => n0 _ (x0 i)).trans (mul_le_mul' le_rfl (w633593 g1 x w287158))
    have w258653 := σ.w200960 _ _ fun P : S => (w817314 σ _ (w942729 (l P)) (fun i => n0 _ (w702372 P i)) 1).trans
      (w633593 g1 (l P) (d := 1) fun i => by
        fin_cases i; exacts [natDegree_one.trans_le zero_le_one, natDegree_X_sub_C_le _])
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,    mul_one, g1, Fintype.card_coe,
      Fintype.card_fin] at m1 w066881 w894543 w258653
    have w743280 := w066881.trans (m1.trans (add_le_add le_rfl ((σ.w430459 _ _).trans (add_le_add w894543 w258653))))
    have : S.card * 2 ≤ m + (3 * m + S.card) := by exact_mod_cast w743280
    omega
  · by_cases e : ∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)
    · exact ⟨β₀, A O e⟩
    push Not at e
    obtain ⟨P, hP, e⟩ := e
    obtain ⟨e1, e2⟩ := (w333017 hO P).resolve_left e
    obtain ⟨h1, β, a, b, h2, h3⟩ := h P hP
    have w456038 := congrArg O.valuation w271445
    have w475049 := congrArg O.valuation h3
    have w303567 := w153970 hO (T := T) (le_refl b.natDegree)
    simp only [map_mul, map_div₀, map_one, w541345 hO e1 e2 (h1 _), w494408 hO c0, div_one, mul_one] at w456038
    rw [w541345 hO e1 e2 h2, map_mul, map_mul, map_mul, map_pow, map_pow, ← mul_assoc] at w475049
    rw [e2, one_pow] at w303567
    refine ⟨β, ?_⟩
    rw [a1, w311716, e2, one_pow, one_pow, mul_one, mul_one, pow_one, map_div₀, w456038, map_pow, map_prod,
      Finset.prod_eq_single_of_mem P hP fun P' _ n => w541345 hO e1 e2 (by simpa [sub_eq_zero] using n.symm),
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((_root_.map_ne_zero _).2 (n0 _ (X_sub_C_ne_zero P)))))]
    exact w475049.ge.trans (mul_le_of_le_one_right' w303567)
  · rcases u0 k with ⟨i, e⟩ | ⟨c, c0, e⟩
    · have v : ∀ i, (σ.w736026 q).valuation (aeval T (x i)) = _ := fun i => not_not.1 fun e => hq (.inl ⟨i, e⟩)
      rw [e, map_div₀, (v i).trans (v 0).symm, div_self ((_root_.map_ne_zero _).2 (n0 _ (x0 0)))]
    · rw [e, w494408 (σ.w827284 q) c0]
  · refine hq (.inr (Set.mem_iUnion.2 ⟨⟨P, hP⟩, (e.1.trans_le (le_trans (le_of_eq ?_) (Finset.le_sup
      (f := fun i => (σ.w736026 q).valuation (aeval T (l ⟨P, hP⟩ i))) (Finset.mem_univ 0)))).ne⟩))
    simp [l]

end
end w901613.w091329
