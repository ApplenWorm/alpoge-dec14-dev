import P.M66521
import Mathlib.NumberTheory.Primorial
import P.M90637
import P.M13302
import P.M56039

section

noncomputable section
namespace w403962.w820376.w552837
open NumberField w820376.w057328 Real

theorem w105172 (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) : log (w322274.v131027.v485645 (some q) x)
    =
    -(padicValRat q x * log (q : ℕ)) := by
  rw [w322274.v131027.w160900.1, w322274.w440787, Option.elim, padicNorm.eq_zpow_of_nonzero
      hx]
  push_cast
  rw [log_zpow, Int.cast_neg, neg_mul]

theorem w351001 (q : Nat.Primes) : 0 < log (q : ℕ) := log_pos (Nat.one_lt_cast.2 q.2.one_lt)

theorem w919790 (q : Nat.Primes) {x : ℚ} (h : w322274.v131027.v485645 (some q) x ≤ 1) : 0 ≤
    padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have := log_nonpos ((w322274.v131027.v485645 _).nonneg x) h
    rw [w105172 q hx, neg_nonpos] at this
    exact_mod_cast nonneg_of_mul_nonneg_left this (w351001 q)

theorem w562421 (q : Nat.Primes) (n : ℤ) : w322274.v131027.v485645 (some q) n ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [w322274.v131027.w160900.1, w322274.w440787, Option.elim]
  exact_mod_cast padicNorm.of_int n

theorem w890174 (q : Nat.Primes) (n : ℕ) : w322274.v131027.v485645 (some q) n ≤ 1 :=
    by exact_mod_cast w562421 q n

theorem w668298 (n : ℕ) : w322274.v131027.v485645 none n = n :=
    by simp [w322274.v131027.w160900.1, w322274.w440787]

theorem w338128 (w : AbsoluteValue ℚ ℝ) {u x : ℚ} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0)
    (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀,
      map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
        log_one] <;>
    push_cast <;> linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : v963597 σ r} (ε : Fin s ≃ σ)
  {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}

theorem w196662 (w552858 : 𝓛.w588642 x V A) (w : AbsoluteValue ℚ ℝ) (w568087 : w289150 σ s 𝓛.s r)
    (u : Bool × Bool → ℚˣ) (D l' : ℕ)
    {W : ℕ} (w803705 : w568087.w225876 W) (hu : ∀ b, w (u (b, w568087.real)) ≤ 1)
    (hw : if w568087.real then w 2 = 2 else IsNonarchimedean w)
    (hk : w568087.kind = 1 → w (w568087.e w568087.i₀) = 1 ∧ ∀ l, w (w568087.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, w568087.real) : ℚ) ^ (-w568087.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, w568087.real) : ℚ) ^ (w568087.e l + if w568087.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id w568087.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (w568087.B j) = 0) →
      ∀ l, w (u (true, w568087.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ a, ∃ ρ : ℚ, w (u (false, w568087.real) * ρ) ≤ 1 ∧ (w568087.kind ≠ 1 → ρ = 0) ∧ ∀ l,
        w ((C * V) a l / x l - ρ * w568087.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : w289150 σ s 𝓛.s r, κ.v703907 (w426520 ε x V A ν) W ∧
      (∀ i, w (v687809 u κ.real (κ.v493246 (w426520 ε x V A ν) i)) ≤ 1) ∧
      log (w (v687809 u κ.real (κ.w464261 (w426520 ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, w568087.real))) +
          (w568087.v798554 D W - if w568087.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, w568087.real))) := by
  have x0 := w552858.ne_zero
  have hV : ∀ a b, (w426520 ε x V A ν).x (.inl (ε b)) * (w426520 ε x V A ν).V (.inl (ε b)) a =
      if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((w552858.dual _ _).trans (by simp))
  have base : w568087.v929462 (w426520 ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (w568087.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (w426520 ε x V A ν).ν l a + ∑ k, (w426520 ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [w426520, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := w553231 w w568087 (w426520 ε x V A ν) ε
      (u (false, w568087.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right
          (x0 _)) l
  refine ⟨{w568087 with τ := τ}, ⟨w803705, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (w289150.w878818 {w568087 with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, w803245⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (w803245 l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, w426520, mul_div_assoc]
  have w570589 : (w289150.w049674 {w568087 with τ := τ} (s + r) : ℝ) * l' = if w568087.kind =
      1 then (l' : ℝ) else 0 := by
    simp [w289150.w049674]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, w568087.real)).ne_zero
  have a₆ := w.pos (u (true, w568087.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV w803705 hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (w568087.v798554 D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← w570589, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [w289150.w464261]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α := ℝ) l')

omit [DecidableEq σ] in
theorem w138073 (s' W : ℕ) : {κ : w289150 σ s s' r | κ.w225876 W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod
    (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
    (Fin s' → σ ⊕ Fin r)))).image fun y =>
        ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩,
          ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

theorem w941083 (y : ℚ) : (Function.support
    fun w => log (w322274.v131027.v485645 w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · simpa only [w322274.v131027.w160900.1] using (w322274.v131027.w160900.2.2 y h).1

theorem v547703 (T : Finset Nat.Primes) (k : Nat.Primes → ℕ) (hk : ∀ q ∉ T, k q = 0) : ∃ U :
    ℕ, U ≠ 0 ∧ log U = ∑ q ∈ T, k q * log (q : ℕ) ∧ ∀ q, -log (w322274.v131027.v485645 (some q) U)
        =
        k q * log (q : ℕ) := by
  classical
  refine ⟨∏ q ∈ T, (q : ℕ) ^ k q, Finset.prod_ne_zero_iff.2 fun q _ => pow_ne_zero _ q.2.ne_zero,
      ?_, fun q => ?_⟩
  · push_cast
    rw [log_prod fun q _ => pow_ne_zero _ (Nat.cast_ne_zero.2 q.2.ne_zero)]
    simp only [log_pow]
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have ne : ∀ q' : Nat.Primes, ((q' : ℕ) : ℚ) ≠ 0 := fun q' => Nat.cast_ne_zero.2 q'.2.ne_zero
    push_cast
    rw [map_prod, log_prod
        fun q' _ => ((w322274.v131027.v485645 _).pos (pow_ne_zero _ (ne q'))).ne']
    simp only [map_pow, log_pow, w105172 q (ne _), padicValRat.of_nat]
    rw [Finset.sum_eq_single q (fun q' _ h => ?_) fun h => by simp [hk q h]]
    · simp
    · have : Fact (q' : ℕ).Prime := ⟨q'.2⟩
      simp [padicValNat_primes fun e => h (Subtype.ext e).symm]

theorem w902056 : w242641 := by
  classical
  rintro - - σ _ _ r r' s K k D W l' 𝓛 ε x V A ν J Λ hr hK hk w970660 w102958 hl w552858
      ⟨-, -, m₀, m₁, m0, m1, hΛ, hB⟩ w513829 hH
    ⟨S, o, o', w927073, hG, ho⟩ z
  choose B hB using hB
  have x0 := w552858.ne_zero
  have w205606 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr ε, Fintype.card_fin, Fintype.card_fin]
  have w492572 : 0 < W := lt_of_lt_of_le (by positivity) (hl.trans (w970660.trans w102958))
  have w352017 : (1 : ℝ) ≤ W := Nat.one_le_cast.2 w492572
  obtain ⟨n, hn⟩ : ∃ n : Option Nat.Primes → ℝ, ∀ w, n w = ∑ l, |log (w322274.v131027.v485645 w (x
      l))| :=
      ⟨_, fun _ => rfl⟩
  have n0 : ∀ w, 0 ≤ n w := fun w => hn w ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w110838 : ∀ w l, |log (w322274.v131027.v485645 w (x l))| ≤ n w := fun w l =>
    hn w ▸ Finset.single_le_sum (f :=
        fun l => |log (w322274.v131027.v485645 w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)
  have w584844 : ∀ T : Finset (Option Nat.Primes), ∑ w ∈ T, n w ≤ 2 * (K * J) := fun T => by
    simp only [hn]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun l _ => ?_).trans
        ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left hH zero_le_two))
    have := (w322274.v131027.w160900.2.2 _ (x0 l)).2.2
    simp only [← w322274.v131027.w160900.1] at this
    rw [finsum_eq_sum_of_support_subset (s := T ∪ (w941083 (x l)).toFinset) _ fun w h => by
      simpa using Or.inr (by simpa using h)] at this
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
        abs_nonneg _).trans
      (this.trans_eq (by simp [w351061.ht]))
  obtain ⟨N, hN⟩ : ∃ N : Nat.Primes → ℕ, ∀ q, N q = ∑ l, (padicValRat q (x l)).natAbs :=
      ⟨_, fun _ => rfl⟩
  have nN : ∀ q, n (some q) = N q * log (q : ℕ) := fun q => by
    simp only [hn, hN, w105172 q (x0 _), abs_neg, abs_mul, abs_of_pos (w351001 q),
      Nat.cast_sum, Finset.sum_mul, Nat.cast_natAbs, Int.cast_abs]
  have fin : {q | N q ≠ 0}.Finite :=
    ((Set.finite_iUnion fun l => w941083 (x l)).preimage
        (Option.some_injective _).injOn).subset fun q h => by
      obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((hn _).symm.trans_ne ((nN q).trans_ne
            (mul_ne_zero (Nat.cast_ne_zero.2 h) (w351001 q).ne')))
      exact Set.mem_iUnion.2 ⟨l, abs_ne_zero.1 h⟩
  obtain ⟨U, w647341, hU₁, hU⟩ := v547703 fin.toFinset
      (fun q => if N q = 0 then 0 else N q / W + 1) fun q h =>
    if_pos (by simpa using h)
  obtain ⟨M, M0, M₁, M₂, M₃⟩ : ∃ M : ℕ, M ≠ 0 ∧ 0 < log M ∧ n none ≤ W * log M ∧ W * log M ≤
      n none + 2 * W := by
    have e1 : 1 ≤ exp (n none / W) := one_le_exp (div_nonneg (n0 _) W.cast_nonneg)
    have e2 := Nat.le_ceil (exp (n none / W))
    have w694113 := Nat.ceil_lt_add_one (exp_pos (n none / W)).le
    refine ⟨⌈exp (n none / W)⌉₊ + 1, Nat.succ_ne_zero _, log_pos (by push_cast; linarith), ?_, ?_⟩
    · rw [← div_le_iff₀' (by linarith), le_log_iff_exp_le (by positivity)]
      push_cast
      linarith
    · rw [← le_div_iff₀' (by linarith), add_div, mul_div_cancel_right₀ _ (by linarith),
          log_le_iff_le_exp (by positivity),
        exp_add]
      push_cast
      nlinarith [add_one_le_exp (2 : ℝ)]
  let u : Bool × Bool → ℚˣ := fun b => if b.2 then
      (Units.mk0 ((if b.1 then m₁ else M : ℕ) : ℚ) (by split_ifs <;> positivity))⁻¹
    else Units.mk0 ((if b.1 then m₀ else U : ℕ) : ℚ) (by split_ifs <;> positivity)
  have u₁ : (u (false, false) : ℚ) = U := rfl
  have w188269 : (u (true, false) : ℚ) = m₀ := rfl
  have u₃ : (u (false, true) : ℚ) = (M : ℚ)⁻¹ := rfl
  have u₄ : (u (true, true) : ℚ) = (m₁ : ℚ)⁻¹ := rfl
  clear_value u
  let τ₀ : Fin (s + r) ≃ σ ⊕ Fin r := finSumFinEquiv.symm.trans (ε.sumCongr (Equiv.refl _))
  have P0 : (primorial W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (primorial_pos W).ne'
  have pole : ∀ e : σ ⊕ Fin r → ℤ, (∀ l, (e l).natAbs ≤ W) → ((W + ∑ l, (e l).natAbs : ℕ) : ℝ) ≤
      (K + 1) * W := fun e h => by
    have := (Finset.sum_le_card_nsmul _ _ W fun l _ => h l).trans (Nat.mul_le_mul_right W w205606)
    exact_mod_cast (by linarith : W + ∑ l, (e l).natAbs ≤ (K + 1) * W)
  have w407988 : (0 : ℝ) ≤ D - l' := sub_nonneg.2 (Nat.cast_le.2 w970660)
  have K0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have key : ∀ w, ∃ κ : w289150 σ s 𝓛.s r, κ.v703907 z W ∧
      (∀ i, w322274.v131027.v485645 w (v687809 u κ.real (κ.v493246 z i)) ≤ 1) ∧ log
          (w322274.v131027.v485645 w
        (v687809 u κ.real (κ.w464261 z D W l'))) + l' * w.elim o' (fun q => o q * log (q : ℕ)) ≤
            D * log (w322274.v131027.v485645 w (∏ l, x l)) - l' * log (w322274.v131027.v485645 w
                (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w322274.v131027.v485645 w m₀) - (K + 1)
              * W * log
              (w322274.v131027.v485645 w (primorial W)) +
          (D - l' + 2 * K + 2) * n w + w.elim J fun _ => 0 := by
    rintro (_ | q)
    · have inv : ∀ m : ℕ, log (w322274.v131027.v485645 none (m : ℚ)⁻¹) = -log m := fun m => by
        rw [map_inv₀, w668298, log_inv]
      choose e e₁ e₂ using fun l => w338128 (w322274.v131027.v485645 none)
          (inv_ne_zero (Nat.cast_ne_zero.2 M0)) (x0 l)
        (by rwa [inv, neg_neg]) (by rw [inv, neg_neg]; exact (w110838 _ l).trans M₂)
      obtain ⟨κ, κ₁, κ₂, κ₃⟩ := w196662 ε w552858 (w322274.v131027.v485645 none)
          ⟨2, true, e, .inr ⟨0, hr⟩, τ₀, B none⟩ u D l'
        ⟨e₁, nofun, nofun⟩ (by
          rintro (_ | _) <;> simp only [u₃, u₄, map_inv₀, w668298] <;>
            exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (by omega))) (w668298 2) nofun
                (fun l => u₃ ▸ e₂ l)
        ⟨(hB none).1, fun b y h l => by
          have := (hB none).2 b y h l
          rw [← w322274.v131027.w160900.1, map_mul, w668298] at this
          rw [u₄, map_mul, map_inv₀, w668298, inv_mul_le_iff₀ (by positivity), mul_one]
          exact le_of_mul_le_mul_left this (by positivity)⟩ (O := o') fun C C0 h => by
          refine ((ho C C0).2 fun a l => ?_).trans_eq (by rw [w322274.v131027.w160900.1]; rfl)
          obtain ⟨ρ, -, h₁, h₂⟩ := h a
          have := h₂ l
          rw [h₁ nofun, zero_mul, sub_zero, w322274.v131027.w160900.1, w322274.w440787,
              Option.elim] at this
          exact_mod_cast this
      refine ⟨κ, κ₁, κ₂, κ₃.trans ?_⟩
      have h₁ := mul_le_mul_of_nonneg_right (pole e e₁) M₁.le
      have h₂ : log (primorial W) ≤ W * 2 := (log_le_log (Nat.cast_pos.2 (primorial_pos W))
        (Nat.cast_le.2 (primorial_le_four_pow W))).trans (by
          rw [Nat.cast_pow, log_pow, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
          exact mul_le_mul_of_nonneg_left (by push_cast; linarith [log_two_lt_d9]) W.cast_nonneg)
      have h₃ : ((Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) ≤ K * (W + 1) := by
        exact_mod_cast Nat.mul_le_mul w205606 (Nat.succ_le_succ w102958)
      rw [log_mul (by positivity) (by positivity)] at hΛ
      have w702372 : 0 ≤ log m₀ + log m₁ := add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
      have h₄ := mul_le_mul h₃ hΛ w702372 (by positivity)
      have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ (K + 1) * W)
      have h₆ := mul_le_mul_of_nonneg_left M₃ (by positivity : (0 : ℝ) ≤ K + 1)
      have w459173 := w702372.trans hΛ
      have h₇ : 0 ≤ (K + 1) * (6 * W ^ 2 + 14 * W + 8) + (W + 1) *
          (8 * (K + 1) * W + 7 * K + 8) * Λ := by positivity
      have h₈ := mul_nonneg (by linarith : (0 : ℝ) ≤ D - l' + K + 1) (n0 none)
      change _ + (((W + ∑ l, (e l).natAbs : ℕ) : ℝ) - 0) * _ ≤ _ + J
      rw [u₃, u₄, inv, inv, w668298, w668298]
      push_cast at w513829
      linarith
    · have lq := w351001 q
      have hP : log (w322274.v131027.v485645 (some q) (primorial W)) ≤ 0 :=
          log_nonpos ((w322274.v131027.v485645 _).nonneg _) (w890174 q _)
      have hP' := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (K + 1) * W) hP
      have main := fun (kind : Fin 3) e i₀ w803705 hk hx
          (hq : kind = 1 → -log (w322274.v131027.v485645 (some q) U) = log (q : ℕ) ∧ e = fun l =>
              padicValRat q (x l)) =>
        w196662 ε w552858 (w322274.v131027.v485645 (some q)) ⟨kind, false, e, i₀, τ₀, B (some q)⟩
            u D l' (W := W) w803705
          (by rintro (_ | _) <;> simp only [u₁, w188269, w890174])
              (w322274.v131027.w160900.2.1 q) hk hx
          ⟨(hB _).1,
              fun b y h l => by rw [w188269, w322274.v131027.w160900.1]; exact (hB _).2 b y h l⟩
              (O := o q * log (q : ℕ)) fun C C0 h => by
            rw [w105172 q C0, neg_neg]
            refine mul_le_mul_of_nonneg_right ((ho C C0).1 q fun a => ?_) lq.le
            obtain ⟨ρ, h₀, h₁, h₂⟩ := h a
            by_cases hk : kind = 1
            · obtain ⟨h₃, rfl⟩ := hq hk
              refine ⟨ρ, w919790 q (le_of_eq_of_le ?_ h₀), fun l => w919790 q (h₂ l)⟩
              have q0 : ((q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.2.ne_zero
              have e : w322274.v131027.v485645 (some q) (q : ℕ) = w322274.v131027.v485645 (some
                  q) U :=
                log_injOn_pos ((w322274.v131027.v485645 _).pos q0) ((w322274.v131027.v485645
                    _).pos (Nat.cast_ne_zero.2 w647341)) (by
                  rw [w105172 q q0, padicValRat.self q.2.one_lt, Int.cast_one, one_mul,
                      neg_eq_iff_eq_neg, h₃])
              rw [map_mul, map_mul, u₁, e]
            · exact ⟨0, by simp, fun l => w919790 q (by simpa [h₁ hk] using h₂ l)⟩
      simp only [u₁, w188269] at main
      clear ho hB hG w927073 hH w513829 hΛ hl w584844 hn hU₁ fin M₁ M₂ M₃ u₃ u₄ hK hk w205606 w970660 w102958
      have exact : ∀ e : σ ⊕ Fin r → ℤ, (∀ l, log (w322274.v131027.v485645 (some q) (x l)) =
          e l * log (w322274.v131027.v485645 (some q) U)) → ∀ l, w322274.v131027.v485645 (some
              q) (x l / 1 * (U : ℚ) ^ (-e l)) ≤ 1 ∧
              w322274.v131027.v485645 (some q) (1 / x l * (U : ℚ) ^ (e l + 0)) ≤ 1 :=
                  fun e h l => by
        have p₁ := (w322274.v131027.v485645 (some q)).pos (x0 l)
        have p₂ := (w322274.v131027.v485645 (some q)).pos (Nat.cast_ne_zero.2 w647341)
        constructor
            <;> rw [← log_nonpos_iff ((w322274.v131027.v485645 _).nonneg _), map_mul, map_zpow₀,
                map_div₀,
          map_one, log_mul (by positivity) (by positivity), log_zpow,
              log_div (by positivity) (by positivity), log_one, h] <;> simp
      have w062544 := hU q
      have w770535 := nN q
      have h₈ := mul_nonneg w407988 (n0 (some q))
      have h₉ := mul_nonneg K0 (n0 (some q))
      by_cases h0 : N q = 0
      · obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 0 0 (.inr ⟨0, hr⟩)
            ⟨fun _ => w492572.le, fun _ => rfl, nofun⟩ nofun (exact 0 fun l => by
          have := w110838 (some q) l
          rw [w770535, h0] at this
          simpa [-log_eq_zero] using this) nofun
        refine ⟨κ, κ₁, κ₂, κ₃.trans ?_⟩
        change _ + (((0 : ℕ) : ℝ) - 0) * _ ≤ _ + 0
        push_cast
        linarith [n0 (some q)]
      rw [if_neg h0] at w062544
      by_cases h1 : N q < W ∧ W < q
      · rw [Nat.div_eq_of_lt h1.1, zero_add, Nat.cast_one, one_mul] at w062544
        obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hN q).symm.trans_ne h0)
        have le : ∀ l, (padicValRat q (x l)).natAbs ≤ W := fun l => (Finset.single_le_sum
          (f := fun l => (padicValRat q (x l)).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)).trans (hN q ▸ h1.1.le)
        obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 1 (fun l => padicValRat q (x l)) i₀
            ⟨le, nofun, fun _ => Int.natAbs_ne_zero.1 hi⟩ (fun _ => ⟨by
          have : Fact (q : ℕ).Prime := ⟨q.2⟩
          rw [w322274.v131027.w160900.1, w322274.w440787, Option.elim,
              (padicNorm.int_eq_one_iff _).2 fun h =>
            Int.natAbs_ne_zero.1 hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
                ((le _).trans_lt h1.2)), Rat.cast_one], fun _ => w562421 q _⟩)
          (exact _ fun l => by rw [w105172 q (x0 l), ← w062544]; ring) fun _ => ⟨w062544, rfl⟩
        refine ⟨κ, κ₁, κ₂, κ₃.trans ?_⟩
        change _ + (((D + 2 * ∑ l, (padicValRat q (x l)).natAbs : ℕ) : ℝ) - l') * _ ≤ _ + 0
        have := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left lq.le
          (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h0))).trans w770535.ge) w407988
        rw [← hN, w062544, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
        linarith
      · have w456038 : (N q : ℝ) ≤ W * (N q / W + 1 : ℕ) := by
          exact_mod_cast (Nat.lt_mul_div_succ _ w492572).le
        choose e e₁ e₂ using fun l => w338128 (w322274.v131027.v485645 (some q)) (W := W)
            (Nat.cast_ne_zero.2 w647341) (x0 l)
          (by rw [w062544]; positivity) (by
            rw [w062544, ← mul_assoc]
            exact (w110838 _ l).trans (w770535.trans_le (mul_le_mul_of_nonneg_right w456038 lq.le)))
        obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 2 e (.inr ⟨0, hr⟩) ⟨e₁, nofun, nofun⟩ nofun e₂ nofun
        refine ⟨κ, κ₁, κ₂, κ₃.trans ?_⟩
        change _ + (((W + ∑ l, (e l).natAbs : ℕ) : ℝ) - 0) * _ ≤ _ + 0
        have h₁ := mul_le_mul_of_nonneg_right (pole e e₁)
            (by positivity : 0 ≤ (N q / W + 1 : ℕ) * log (q : ℕ))
        have h₂ : W * ((N q / W + 1 : ℕ) * log (q : ℕ)) ≤
            2 * n (some q) - W * log (w322274.v131027.v485645 (some q) (primorial W)) := by
          rcases lt_or_ge (N q) W with h | h
          · have : Fact (q : ℕ).Prime := ⟨q.2⟩
            have h₃ : (1 : ℝ) ≤ padicValRat q (primorial W) := by
              exact_mod_cast one_le_padicValNat_of_dvd (primorial_pos W).ne'
                (Finset.dvd_prod_of_mem _
                    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), q.2⟩))
            rw [Nat.div_eq_of_lt h, zero_add, Nat.cast_one, one_mul, w105172 q P0]
            linarith [n0 (some q), mul_le_mul_of_nonneg_right h₃
                (by positivity : 0 ≤ W * log (q : ℕ))]
          · have h₃ : (W : ℝ) * (N q / W + 1 : ℕ) ≤ 2 * N q := by
              exact_mod_cast (by linarith [Nat.mul_div_le (N q) W] : W * (N q / W + 1) ≤ 2 * N q)
            linarith [mul_le_mul_of_nonneg_right h₃ lq.le,
                mul_nonpos_of_nonneg_of_nonpos W.cast_nonneg hP]
        rw [w062544]
        linarith [mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K + 1)]
  choose κ κ₁ κ₂ κ₃ using key
  clear ho hB hH hn w110838 pole hU hK w205606 w102958 τ₀ w552858 hr hN
  obtain ⟨e, he⟩ := w322274.v786994.w745143
  have w153466 : 8 * (1 + Λ) ≤ J ∧ 0 ≤ Λ := by
    have w459173 : 0 ≤ Λ := le_trans (by exact_mod_cast log_natCast_nonneg (m₀ * m₁)) hΛ
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) w513829, w459173⟩
    exact_mod_cast (Nat.le_mul_of_pos_right _ (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have w847787 : 0 ≤ J := by linarith
  have w525168 := mul_nonneg K0 w847787
  refine ⟨u, fun _ => κ none, fun w => κ (some (e w)), ?_, ?_, fun w i => ?_, fun w i => ?_, ?_⟩
  · rw [log_mul (by positivity) (by positivity)] at hΛ
    rintro ⟨_ | _, _ | _⟩
    · refine u₁ ▸ (w487073.w352205 ℚ U w647341).1.trans
        (hU₁.trans_le ((Finset.sum_le_sum (g := fun q => 2 * n (some q)) fun q _ => ?_).trans ?_))
      · rw [nN, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (w351001 q).le
        have := Nat.div_le_self (N q) W
        exact_mod_cast (by split_ifs <;> omega : (if N q = 0 then 0 else N q / W + 1) ≤ 2 * N q)
      · have := w584844 (fin.toFinset.map Function.Embedding.some)
        rw [Finset.sum_map] at this
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left this zero_le_two).trans (by linarith)
    · have := w584844 {none}
      rw [Finset.sum_singleton] at this
      refine u₃ ▸ (w487073.w352205 ℚ M M0).2.trans
          (le_of_mul_le_mul_left (a := (W : ℝ)) ?_ (by linarith))
      linarith [mul_le_mul_of_nonneg_right w352017 w525168,
          mul_le_mul_of_nonneg_left (by linarith : 2 ≤ J) W.cast_nonneg]
    · exact w188269 ▸ (w487073.w352205 ℚ m₀ m0.ne').1.trans (by linarith [log_natCast_nonneg m₁])
    · exact u₄ ▸ (w487073.w352205 ℚ m₁ m1.ne').2.trans (by linarith [log_natCast_nonneg m₀])
  · rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact κ₁ _
  · exact ((Rat.infinitePlace_apply w _).trans
      (by rw [w322274.v131027.w160900.1, Rat.cast_abs]; rfl)).trans_le
        (κ₂ none i)
  · exact (((he w).2 _).trans (w322274.v131027.w160900.1 _ _).symm).trans_le (κ₂ _ i)
  clear κ₂ hU₁ fin u₁ w188269 u₃ u₄ M₁ M₂ M₃ nN w513829 hΛ n0 w153466
  obtain ⟨β, hβ⟩ : ∃ β : w289150 σ s 𝓛.s r → ℚ, β = fun κ => v687809 u κ.real (κ.w464261 z D W l') :=
      ⟨_, rfl⟩
  simp only [← congrFun hβ] at κ₃ ⊢
  have fβ : (Function.support fun w => log (w322274.v131027.v485645 w (β (κ w)))).Finite :=
    ((w138073 𝓛.s W).biUnion fun κ' _ => w941083 (β κ')).subset fun w h =>
        Set.mem_biUnion (κ₁ w).1 h
  obtain ⟨T, hT⟩ := (((((fβ.union (w941083 (∏ l, x l))).union
    (w941083 (∏ i, x (.inl i)))).union (w941083 m₀)).union
    (w941083 (primorial W))).union (Finset.insertNone S).finite_toSet).exists_finset_coe
  have sub := hT.ge
  simp only [Set.le_eq_subset, Set.union_subset_iff] at sub
  obtain ⟨⟨⟨⟨⟨s₁, s₂⟩, s₃⟩, s₄⟩, s₅⟩, s₆⟩ := sub
  have zero : ∀ y : ℚ, y ≠ 0 → (Function.support
      fun w => log (w322274.v131027.v485645 w y)) ⊆ T → ∑ w ∈ T,
      log (w322274.v131027.v485645 w y) = 0 :=
    fun y h h' => (finsum_eq_sum_of_support_subset _ h').symm.trans
        (by simpa only [w322274.v131027.w160900.1] using
              (w322274.v131027.w160900.2.2 y h).2.1)
  have elim : ∀ (a : ℝ) (f : Nat.Primes → ℝ), (∀ q ∉ S, f q = 0) → ∑ w ∈ T, w.elim a f =
      a + ∑ q ∈ S, f q := fun a f h => by
    rw [← Finset.sum_subset (Finset.coe_subset.1 s₆), Finset.sum_insertNone]
    · rfl
    · rintro (_ | q) - hq
      exacts [absurd Finset.none_mem_insertNone hq, h q fun h =>
          hq (Finset.some_mem_insertNone.2 h)]
  have total := Finset.sum_le_sum fun w (_ : w ∈ T) => κ₃ w
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    zero _ (Finset.prod_ne_zero_iff.2 fun l _ => x0 l) s₂,
    zero _ (Finset.prod_ne_zero_iff.2 fun l _ => x0 _) s₃, zero _ (Nat.cast_ne_zero.2 m0.ne') s₄,
    zero _ P0 s₅, elim _ _ fun q h => mul_eq_zero_of_left (w927073 q h) _, elim _ _ fun _ _ => rfl,
    Finset.sum_const_zero] at total
  have ord : w403962.w136331 β (fun _ => κ none) (fun w => κ (some (e w))) = -∑ w ∈ T,
      log (w322274.v131027.v485645 w (β (κ w))) := by
    rw [w403962.w136331, ← finsum_eq_sum_of_support_subset _ s₁,
      finsum_option (f := fun w => log (w322274.v131027.v485645 w (β (κ w))))
      (fβ.preimage (Option.some_injective _).injOn), ← finsum_comp_equiv e, Fintype.sum_unique,
      InfinitePlace.mult, if_pos (show (default : InfinitePlace ℚ).IsReal from
      Rat.isReal_infinitePlace), Nat.cast_one, one_mul, Rat.infinitePlace_apply, Rat.cast_abs]
    simp only [(he _).2, w322274.v131027.w160900.1]
    rfl
  have h₁ : 2 * (K * (D - l') + 4 * (K + 1) ^ 2) * J ≤ l' * (J / k) := by
    have : (2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) : ℝ) ≤ l' := by
      rw [← Nat.cast_sub w970660]; exact_mod_cast hl
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right this w847787]
  rw [ord]
  linarith [mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α := ℝ) l'), mul_nonneg K0 w525168,
    mul_le_mul_of_nonneg_left (w584844 T) (by linarith : (0 : ℝ) ≤ D - l' + 2 * K + 2)]

end w403962.w820376.w552837
