import P.M04602
import P.M39212
import P.M88122
import P.M11882
import P.M89658
import P.M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560
open NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)

namespace w826730
theorem v004010 {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem w267900 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem w349081 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    w155615 (fun α => if ∃ β, bot β = α then t else 1) (w025540 top bot (fun _ => t * N) w) =
      w025540 top bot (fun _ => N) (w155615 (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [w155615, w025540, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : v166225} {n : ℕ} {L : w140411 A n}
theorem w849280 (h : L.v502187) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + w993491 L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ w993491 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := w638772.w849280 h
  obtain ⟨w510753, -, w900502, -⟩ := w479627.w849280 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, w955980⟩ := un.range
  have w616537 := un.w456622.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, w894435, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, w806956, w305028⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have w383021 : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ w383021 hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ w383021
  have w455129 : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have w641148 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) w455129
  have w288486 : (1 : ℝ) ≤ L.ρ := w641148.trans (Nat.le_ceil _)
  have w468430 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.w727006.nonneg
  have w744651 := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [w140411.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans w455129) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans w455129)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) w455129, one 3]
  · have w308122 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.w392597 := by exact_mod_cast w510753
    have w265697 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.w392597 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         w383021 (by norm_num)) (by positivity)).trans w308122
    have w588463 : (1 : ℝ) ≤ L.S.w392597 := by exact_mod_cast L.S.one_le
    have w214124 : 0 ≤ L.S.c₀ * (L.S.w392597 : ℝ) ^ 3 := by positivity
    have w718683 : L.J ≤ L.top := by
      rw [w140411.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le w383021 (one_le_pow₀ w455129))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.w392597 : ℝ) ^ 2 by
        linarith [le_self_pow₀ w588463 two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left w265697 c0) (by positivity))).trans_eq (by ring)
    have t₂ : w993491 L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.w392597 : ℝ)    ^ 3)) := by
      rw [w993491]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left w308122
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) w308122 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have w456622 : 12 * L.S.w806956 ≤ L.S.w456622 := by
      have w109557 : 0 ≤ L.S.w806956 := le_trans (by positivity) w806956
      rw [v501792.w456622, le_div_iff₀ L.S.w890138, v501792.w894435]
      linarith [mul_le_of_le_one_right w109557 w305028, show 0 ≤ L.S.c₀ * (L.S.w392597 : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w w214124 (show 0 < 60 by norm_num), w w214124 (show 26 < 60 by norm_num),
        w w744651 (show 0 < 50 by norm_num),
      w w744651 (show 6 < 50 by norm_num), w w744651 (show 26 < 50 by norm_num),
          w w744651 (show 32 < 50 by norm_num)]
  · rw [w993491]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) w288486)))
end w826730
open w826730

theorem w386719 : w970065 := by
  intro w072617 house move w081356 metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c w024166 w654594 w441057
    w572015 obj rep w619630 hY w358007 ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, w638772.w626514 L K k := ⟨_, _, w638772.w849280 hN⟩
  obtain ⟨w510753, w806956, w900502, -⟩ := w479627.w849280 hN
  obtain ⟨space, root, one, total, w194281⟩ := w849280 hN
  obtain ⟨𝒬, w384668, many⟩ := hN.aux
  have M := w072617 L.S
  obtain ⟨h0, -, hT, -, -, -, -, w276988⟩ := un.height
  obtain ⟨-, -, -, x1, w955980⟩ := un.range
  have w616537 := un.w456622.2.2.1
  have w837908 := hN.w987722.1
  have w873955 := un.w286316.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.w883062.1
  have w942649 : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 w441057) (by linarith)
  have w125023 : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 w441057) (by linarith)
  have w002935 : L.S.w889322 Z (95 * L.π) := fun P hP =>
      ((w081356 Z _ L.x w024166).1 L.S w654594.w641148 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left w654594.card))
      zero_le_two) (Real.exp_pos _).le).trans un.w987722).trans (by linarith))⟩
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.v129527) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.w577488 _ 0, A.w179796, NNReal.coe_natCast]
  have w043798 : ∀ a : w354531, A.D (a • y) = A.D y := fun a => A.w316874 a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      w212787 f ((L.U : ℝ) ^ 13 * L.top + w993491 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ((A.v132842 q).v885041 ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.v129527, u = fun α => if ∃ β, bot β = α then (t i : A.v129527) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.v129527) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.w557519 P Z (w155615 u w) (w308158 o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.w557519 P Z (w025540 top bot (fun _ => N) (w155615 u w)) (w308158 o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP w654594.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := w619630 (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ w024166.1 o₁ o₂
      rw [hu, ← w349081 w572015.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP w654594.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (w155615 u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ w654594.order
      (le_of_add_le_left w654594.sum) w572015 obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : w354531), (N : ℝ) ≤ Real.exp Y →
        L.S.w710721 Z (w025540 top bot (fun _ => (N : A.v129527)) (w155615 u w))
        (w308158 o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.v132842 q).v885041 ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.v892529 N))
            ((A.v132842 q).v885041 ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨w943938, w054653⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have w560302 := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ w002935
        ⟨w943938.1, w943938.2.1.mono w510753, w943938.2.2.trans w806956⟩
        ⟨(obj.1.v481252 a).smul _, ((w352097.w028290 obj.2.1 a).smul _).mono w510753, by
          rw [scale, w043798]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans w806956⟩ w054653
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at w560302
      refine ((A.v132842 q).w453492 _ _).1.trans ((w560912.w473092 hm _ _).trans ?_)
      rw [w903466.v039638, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← w903466.v039638, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine w560302.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.w727006.w482450.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small w104601 => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => w043798 _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show w025540 top bot (fun _ => ((0 : ℕ) : A.v129527)) (w155615 u w) =
            w155615 u w by
          funext α l; simp [w025540]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans w104601)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.v129527)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f w903181 w305471 using steps
  have w391934 : 0 < L.U ^ 6 := pow_pos (by have := hN.w883062.1; omega) 6
  have w954694 := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.w727006.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos w391934 (by have := un.weight.2.2.2; omega)) w954694 obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ w391934))).1
  have d1 := A.w943592
  obtain ⟨q, hq, small⟩ := v004010 (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.v345744 q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (w903181 i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have w744651 := h0.trans hT
        linarith [A.w285291 (w954694.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast w358007)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + w993491 L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (w000981 (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left w900502 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (w903181 i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (w384668 q hq).1, (w384668 q hq).2, w267900 sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    w305471 i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (w903181 i).1 q)
                           (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.v132842 q).b ((m : ℝ≥0) • y') ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) - w530770 ((m : ℝ≥0) • y).w219048
      ((m : ℝ≥0) • y').w219048 ≤ _ :=
    L.S.w727006.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 w391934
  rw [← w560912.w352774 ((m : ℝ≥0) • y'), (A.v132842 q).w110835, w560912.w352774, w560912.w500733,
      w560912.w500733, w335579, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : w225675 y'.w219048 ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w603083 _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712)

namespace w473098

theorem w693725 {A : v166225} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.v132842 q).v885041 ((m : ℝ≥0) • x)) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.v132842 q).w453492 _ _).1.trans ?_
  rw [w560912.w500733, w560912.w500733, w903466.v039638, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (w560912.w473092 (A.v132842 q).w136977 x y) (Nat.cast_nonneg m)

theorem w831889 {A : v166225} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast]

theorem w496188 {A : v166225} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [w831889 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul w578897 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem w405602 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.w485201 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.w078410 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.w456294.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.w078410 45)) hK.w456294.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have w911673 := hK.w456294.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end w473098

open w473098 in
theorem w270583 : w853339 := by
  intro w411657 w732037 w806775 w889512 w676694 w400779 w164790 A n K hK σ _ _ _ Z z α γ a y hc
    w663348 hcard w713276 w799798 w328243 w181829 hrp w425870
  have hM := w411657 K.S
  have w908846 := (w889512 K).1 σ
  have w046396 := (w676694 K hK).2 Z z hc hcard
  have hL := w806775 K hK Z (K.w581994 σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, w642093, -, -⟩ := w732037 (F := A.F) 0 0
  have w578897 : 1 ≤ K.k := le_trans (hK.w078410 122) hK.nodes.1
  have w053627 : 2 ≤ K.k := by
    have := hK.w695891 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have w942730 : (0 : ℝ) < K.k := by exact_mod_cast w578897
  have he1 : 1 ≤ K.w485201 60 := hK.w829988 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.w987722.1.le (hK.v523752 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.w695891 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have w977455 : K.S.w889322 Z ((10 : ℕ) * K.π) := w046396.1 w663348 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have w440724 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have w800749 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have w729679 : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have w385303 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.w922789) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.w922789 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast w729679 v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.w922789) ≤ Real.exp K.w922789 * Real.exp (z γ + K.w922789) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.w922789) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 w328243
  choose g hg using fun v => w046396.2.1 α γ (N v) w713276 (w385303 v)
  obtain ⟨C, w088767, w423081⟩ := w164790 K hK Z (K.w581994 σ) (K.w581994 σ) α γ a y N g
    (fun v => w038678 (w137006 α γ (N v))) hloc w713276 w425870 w800749 w729679 w181829 hrp w908846.frame
    fun v => ⟨le_trans (hg v) hπ, w908846.add α γ (N v) w713276 w799798⟩
  obtain ⟨G, w468081, w692203⟩ := K.S.w727006.w482450.step C w053627 w440724
  rw [w088767] at w468081
  have w150613 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.w456294.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.w078410 45)) hK.w456294.1)
    exact_mod_cast this
  have w880922 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have w892596 := hM.of_prime w468081 w880922
  have hX :
      2 * (K.k * A.D y + w993491 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have w341762 := hK.w578368
    have h1 : K.k * A.D y + w993491 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left w181829.2.2 w942730.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have w615223 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have w739633 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.w189020 (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.w456622.2.2
      have hη := hK.w224968
      have hμ := hK.w837146
      have w760471 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at w739633
      nlinarith [mul_le_mul_of_nonneg_right w615223 w341762.le]
    rw [div_le_iff₀ w880922, mul_div_assoc', le_div_iff₀ (by positivity)]
    have w215903 : (1 : ℝ) ≤ K.k := by exact_mod_cast w578897
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.w837146 w215903
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono w892596 hX fun P _ hP m hm w430291 => ?_
  have w094685 : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have w463900 : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w094685.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have w437225 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.w922789) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := w046396.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) w713276 w437225
  refine ⟨g', hg', ?_⟩
  have hy : K.w765278 Z (K.w581994 σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.w485201 60) 100 1 :=
    hL.w456294 a y (K.w485201 60) 100 w181829 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.v129527) ≠ (N v : A.v129527) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [w440724 v]
  have w045678 : w168457 (0 : A.v129527) ≤ 3 * K.J := by
    have := w642093 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.w705503]
  have h0 := w423081 0 w045678 (by simpa using hsN 0 le_rfl)
  have w555552 :
      w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.v129527)) (K.w581994 σ) = K.w581994 σ := by
    funext β l
    simp [w025540]
  rw [w555552] at h0
  have d0 := w400779 K hK Z _ _ _ _ _ _ _ 100 99 1 2 w977455 hy h0 (by norm_num) (by norm_num) hcc
  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • C.v892529 0) ≤ 4 * K.w485201 60 := by
    refine w496188 w578897 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have w350018 : w168457 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.v129527) ≤ 3 * K.J := by
    have := w642093 _ _ w463900 hu.le
    linarith [hK.w705503]
  have hU := w423081 _ w350018 (hsN _ (by positivity))
  have hgy := hL.carry Z (w038678 (w137006 α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (w908846.add α γ _ w713276 w799798) hy
  have d1 := w400779 K hK Z _ _ _ _ _ _ _ 99 99 1 2 w977455 hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.tow058570.w527087 g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.v892529 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.v129527)) ≤ 4 * K.w485201 60 := by
    refine w496188 w578897 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have w247376 : g' • (A.v132842 P.1).v885041 ((m : ℝ≥0) • y) = (A.v132842 P.1).v885041 ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.w504797 P.1 g' ((m : ℝ≥0) • y) 0 v887503.o).1]
    exact congrArg _ (A.tow058570.w527087 g' _ y)
  have w424931 := (w692203 P.1 m).trans (w405602 hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.v129527) = ((P.1 : ℕ) : A.v129527) ^ m := by push_cast; rfl
  have e1 := (w693725 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have w694113 := (w693725 P.1 m y _).trans (mul_le_mul_of_nonneg_left w160042 (Nat.cast_nonneg m))
  rw [dist_comm] at w694113 w424931
  rw [hcast] at e1
  have w620640 := mul_le_mul_of_nonneg_left (hK.w059576 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have w049095 : 0 ≤ (m : ℝ) * K.w485201 60 := mul_nonneg (Nat.cast_nonneg m) (hK.w317451 60).le
  rw [w247376]
  calc _ ≤ _ := dist_triangle4 _
        ((A.v132842 P.1).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.v892529 (((P.1 : ℕ) : A.v129527) ^ m)))
        ((A.v132842 P.1).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.v892529 0)) _
    _ ≤ m * (4 * K.w485201 60) + m * K.w485201 60 + m * (4 * K.w485201 60) := add_le_add (add_le_add e1 w424931) w694113
    _ ≤ m * K.w485201 59 := by linarith

end w439130.w906888.w682013.v992012

end

end
