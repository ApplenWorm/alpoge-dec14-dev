module
public import P.M78015
public import P.M87597
public import P.M32656
public import P.M98194
public import P.M34109
public import P.M18020
import all P.M14001
import all P.M97143

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p} {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p}
  {m : v167553 p → Fin r → Fin r → w012249 p} {R : v167553 p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {W : Sub p} {i y : ℕ} {τ w : ℍ}

theorem w883676 (X : w892617 p) {K : ℝ} (h : #{A | A ∈ W ∧ A.det = X.det} ≤ K) :
    (#{z : SL(2, ZMod p) × SL(2, ZMod p) | z.1.1 * X * (z.2⁻¹).1 ∈ W} : ℝ) ≤
      Fintype.card SL(2, ZMod p) ^ 2 * (2 * K / p ^ 3 + if X = 0 then 1 else 0) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have K0 := (Nat.cast_nonneg _).trans h
  split_ifs with e
  · exact (Nat.cast_le.2 (card_le_univ _)).trans (le_of_eq_of_le (by rw [Fintype.card_prod, Nat.cast_mul, sq]) (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))))
  refine le_trans ?_ ((sum_le_card_nsmul {A | A ∈ W ∧ A.det = X.det} (fun A => (#{z : SL(2, ZMod p) × SL(2, ZMod p) |
    z.1.1 * X * (z.2⁻¹).1 = A} : ℝ)) _ fun A _ => (le_div_iff₀ (by positivity)).2 (v892529 e A).2).trans
    ((nsmul_eq_mul _ _).trans_le ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))))
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (card_le_card fun z a => ?_) card_biUnion_le
  exact mem_biUnion.2 ⟨z.1.1 * X * (z.2⁻¹).1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2, by
    rw [det_mul, det_mul, z.1.2, (z.2⁻¹).2, one_mul, mul_one]⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

theorem w315740 (g u : SL(2, ZMod p)) : u.1 * w059429 ψ (g * u, 1) = w059429 ψ (g, 1) := by
  rw [w059429, w059429, v167553.w282707, v167553.w948840, ← Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, mul_inv_cancel_left]

variable (H : w778826 (i, y) N₀ m₀ c F) (w223984 : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.w231743 (i, y))
include H w223984 hy hψ

omit H in
theorem w587803 : 1 ≤ √y ∧ √y ≤ p := ⟨le_sqrt_of_sq_le (by exact_mod_cast w223984), sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
  exact_mod_cast hy.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by rcases hψ.2 with a | a <;> have := a.1 <;> omega))⟩⟩

theorem w537554 {k : ℕ} (hk : 1 ≤ k) {x : ℕ × ℕ × ℕ} (hx : x ∈ w927908 k) :
    ((24 * w566972 c (w059429 ψ) !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℝ) ≤ 48 * N₀ * Fintype.card SL(2, ZMod p) ^ 2 *
      (4 / p ^ (4 - i) * exp (-(k : ℝ) / √y) + 4 * y / p ^ 4 * exp (-(k : ℝ) / (p * (p / √y))) + 2 * y / p ^ 3 *
        (if p ∣ k then exp (-(k : ℝ) / (p * (p / √y))) else 0) +
        2 * if p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 then exp (-(k : ℝ) / p ^ 2) else 0) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  obtain ⟨s1, s2⟩ := w587803 w223984 hy hψ
  have z : v040221 p (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = 0 ↔ p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two, ZMod.natCast_eq_zero_iff]; tauto
  have d : (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate.det = k := by simp [← (mem_filter.1 hx).2.1, mul_comm]
  simp only [w566972, ← z]
  generalize (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = X at d
  have r := fun z => w718827 H ((w573963 hψ).1 z) (X := X) (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun z _ => (r z).1))]
  push_cast
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => (r z).2) (by norm_num)).trans ?_
  simp only [w059429, w699068, ← mul_sum, w172153 (U := ψ), d, Int.cast_natCast]
  have c1 := w883676 (v040221 p X) ((le_div_iff₀ (by positivity)).2 (w287117 _ (.inr (v400669 hψ).1)))
  have c2 := w883676 (W := v747052 ψ) (v040221 p X) (K := p ^ (4 - i) * (2 / p + if p ∣ k then 1 else 0)) (by
    rw [← show finrank (ZMod p) (v747052 ψ) = 4 - i by rw [w124147 ψ, hψ.1]]
    split_ifs with e
    · exact (w364080 _ _).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
    · exact ((le_div_iff₀ (by positivity)).2 (w287117 _ (.inl (by
        rwa [w461327.H.w019863, d, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff])))).trans_eq (by ring))
  rw [hψ.1] at c1
  have w450000 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e1 : exp (-(2 * π / √y * k)) ≤ exp (-(k : ℝ) / √y) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have e2 : exp (-(2 * π * √y / p ^ 2 * k)) ≤ exp (-(k : ℝ) / (p * (p / √y))) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have w694113 : exp (-(k : ℝ) / √y) ≤ exp (-(k : ℝ) / p ^ 2) := exp_le_exp.2 (by field_simp; nlinarith)
  have w033666 : y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y))) ≤ exp (-(k : ℝ) / p ^ 2) := (mul_le_of_le_one_left (exp_pos _).le
    (div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity))).trans (exp_le_exp.2 (by field_simp; linarith))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul e1 c1 (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul e2 c2 (by positivity) (by positivity)) (by positivity))) (by positivity))
    (by norm_num)).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (add_le_add_right (show (if v040221 p X = 0 then 1 else 0) *
      (exp (-(k : ℝ) / √y) + y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y)))) ≤ _ by split_ifs <;> linarith) _) (by positivity)))
  generalize exp (-(k : ℝ) / √y) = u
  generalize exp (-(k : ℝ) / (p * (p / √y))) = v
  rcases (hψ.2.imp And.left And.left : i = 3 ∨ i = 2) with rfl | rfl <;> split_ifs <;> field_simp <;> ring

theorem v094816 (hp : 37 ≤ p) (h : w699184 c m₀ N₀ (i, y) A r b β n m R) (hτ : w135607 τ) (hw : w135607 w) :
    log⁺ ‖∏ z, R (w059429 ψ z) τ w‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (10 ^ 10 * N₀ * log p ^ 3) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  obtain ⟨s1, s2⟩ := w587803 w223984 hy hψ
  have O := w573963 hψ
  choose L₀ l₀ w407711 using fun z => w385006 0 c N₀ (w059429 ψ z)
  choose L₁ l₁ hu₁ using fun z => w868919 H hy (O.1 z)
  have q : ∀ {L : SL(2, ZMod p) × SL(2, ZMod p) → ℂ} {e : ℕ}, (∀ z, ‖L z‖ ≤ p ^ e) →
      log⁺ ‖∏ z, L z‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (e * log p) := fun a => by
    rw [norm_prod]
    exact (posLog_prod _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) (a z)).trans_eq
      (by simp [posLog_pow, log_of_nat_eq_posLog, sq]))
  rw [h.prod_eq w793698.1 H O w407711 hu₁ fun _ => H.w701426, norm_mul, norm_mul, norm_prod (Icc 1 m₀)]
  refine (posLog_mul.trans (add_le_add (posLog_mul.trans (add_le_add (q l₀) (q l₁))) ((posLog_prod _ _).trans (sum_le_sum fun k hk =>
    (congrArg _ (norm_prod _ _)).trans_le ((posLog_prod _ _).trans (sum_le_sum fun x hx => ((congrArg _ (norm_pow _ _)).trans
    (posLog_pow _ _)).trans_le (mul_le_mul_of_nonneg_right (w537554 H w223984 hy hψ (mem_Icc.1 hk).1 hx) (w185195 x)))))))).trans ?_
  have w747348 : 1 ≤ p / √y := (one_le_div (by positivity)).2 s2
  have w583709 : p / √y ≤ p := div_le_self (by positivity) s1
  have w553964 : ∀ b : ℝ, 1 ≤ b → b ≤ p * p → 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) ≤ b ^ 2 * (6 * 10 ^ 6 * log p) := fun b u v => by
    have := log_le_log (by positivity) (show 2 * b ≤ p ^ 3 by nlinarith)
    rw [log_pow] at this
    push_cast at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg b)]
  have w253539 : (0 : ℝ) < y := Nat.cast_pos.2 w223984
  have t1 := mul_le_mul_of_nonneg_left ((w776867 hτ hw s1 m₀).trans ((w553964 _ s1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right
    ((sq_sqrt w253539.le).trans_le (show (y : ℝ) ≤ p ^ (4 - i) by exact_mod_cast hy)) (by positivity)))) (show 0 ≤ 4 / (p : ℝ) ^ (4 - i) by positivity)
  have t2 := mul_le_mul_of_nonneg_left ((w776867 hτ hw (b := p * (p / √y)) (by nlinarith) m₀).trans (w553964 _ (by nlinarith) (by gcongr)))
    (show 0 ≤ 4 * y / (p : ℝ) ^ 4 by positivity)
  have w823203 := mul_le_mul_of_nonneg_left ((w105560 hτ hw hL w747348 m₀).trans (mul_le_mul_of_nonneg_left (w553964 _ w747348 (by nlinarith))
    (by positivity))) (show 0 ≤ 2 * y / (p : ℝ) ^ 3 by positivity)
  have t := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (t1.trans_eq (c := 24 * 10 ^ 6 * log p) (by field_simp; ring))
    (t2.trans_eq (c := 24 * 10 ^ 6 * log p) (by rw [mul_pow, div_pow, sq_sqrt w253539.le]; field_simp; ring)))
    (w823203.trans_eq (c := 72 * 10 ^ 6 * log p ^ 2) (by rw [div_pow, sq_sqrt w253539.le]; field_simp; ring)))
    (mul_le_mul_of_nonneg_left (v779542 (p := p) hτ hw m₀) two_pos.le))
    (show 0 ≤ 48 * N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 by positivity)
  refine (add_le_add_right (le_of_eq_of_le ?_ t) _).trans ?_
  · simp only [mul_sum (Icc 1 m₀), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp only [mul_zero, add_zero, sum_filter, mul_sum, ← sum_add_distrib] <;>
      exact sum_congr rfl fun x _ => by unfold v236714; split_ifs <;> ring
  · have g : (0 : ℝ) ≤ N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 := by positivity
    push_cast
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hL three_ne_zero) g, mul_le_mul_of_nonneg_left hL g,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2 ≤ 3 by omega)) g]

omit H w223984 hy in
theorem v832321 (h : w699184 c m₀ N₀ (i, y) A r b β n m R) (τ : ℍ) :
    (IsBoundedAtImInfty fun z => R ψ τ z * ModularForm.discriminant z ^ (10 ^ 8 * N₀)) ∧
      IsBoundedAtImInfty fun z => R ψ z τ * ModularForm.discriminant z ^ (10 ^ 8 * N₀) := by
  have k := fun j => w935909.v890667 (a := 10 ^ 8 * N₀) (h.expansion j) (h.pole.trans_eq (by ring))
  simp only [h.w150139 hψ, sum_mul]
  exact ⟨IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j') _).congr_left fun z => (mul_assoc _ _ _).symm,
    IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j) ((n : ℂ)⁻¹ * m ψ j j' * b j' τ)).congr_left fun z => by ring⟩

theorem size (hp : 37 ≤ p) (h : w699184 c m₀ N₀ (i, y) A r b β n m R) (τ₁ τ₂ : ℍ) :
    log ‖R ψ τ₁ τ₂‖ ≤ 10 ^ 30 * N₀ * (log⁺ ‖w949631 τ₁‖ + log⁺ ‖w949631 τ₂‖ + log p ^ 3) := by
  have O := (w573963 hψ).1
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  obtain ⟨w, hw, h1⟩ := v418865 hp (fun g => R (w059429 ψ (g, 1)) τ₁) _ (fun g => ⟨(w778843 h (O _) τ₁).2.mul (hΔ.pow _),
    (v832321 (O _) h τ₁).1⟩) fun g γ z => by
      have := (h.w163620 _ 1 γ τ₁ z (O (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ, 1))).1
      rwa [show γ.1.map ((↑) : ℤ → ZMod p) * w059429 ψ _ = _ from w315740 g (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)] at this
  obtain ⟨v, w573381, h2⟩ := v418865 hp (fun k z => ∏ g, R (w059429 ψ (g, k)) z w) (10 ^ 8 * N₀ * Fintype.card SL(2, ZMod p))
    (fun k => ⟨(w392829 fun g _ => (w778843 h (O _) w).1).mul (hΔ.pow _),
      (IsBigO.finsetProd (s := univ) fun g _ => (v832321 (O (g, k)) h w).2).congr (fun z => by
        rw [prod_mul_distrib, prod_const, ← pow_mul, card_univ]) (by simp)⟩)
    fun k γ z => prod_congr rfl fun g _ => (h.w163620 _ γ 1 z w (O _)).2.trans (congrArg (R · z w) (v167553.w432082 _ _ _))
  have h3 := v094816 H w223984 hy hψ hp h w573381 hw
  rw [Fintype.prod_prod_type_right] at h3
  replace h1 := h1 τ₂
  replace h2 := h2 τ₁
  rw [show w059429 ψ (1, 1) = ψ by simp [w059429]] at h1
  have w400965 : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  push_cast at h1 h2
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  refine (le_max_right 0 _).trans (le_of_mul_le_mul_left (show G * G * log⁺ _ ≤ _ from ?_) (mul_pos w400965 w400965))
  have g : (0 : ℝ) ≤ G * G * N₀ := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 w400965.le, mul_nonneg g (posLog_nonneg (x := ‖w949631 τ₁‖)),
    mul_nonneg g (posLog_nonneg (x := ‖w949631 τ₂‖)), mul_nonneg g (pow_nonneg (log_natCast_nonneg p) 3)]

omit H w223984 hy hψ in
theorem w048042 (hI : w461327.w914032) : w860681 := fun p _ i y hp w223984 hy => by
  obtain ⟨N, m₀, c, F, h0, h1, h2⟩ := hI p i y hp w223984 hy
  have H := w405383 h0 h1 h2
  have ht : (i, y) ≠ 0 := fun e => absurd (Prod.mk.inj e).2 (by omega)
  have E := w062040 p _ _ _ c F hp ht H
  obtain ⟨r, b, β, n, m, R, h⟩ := w823173 p _ _ _ c F _ hp ht H (fun ψ a => Fin.forall_fin_two.2 ⟨w236418 (E ψ a).2 H w223984 hy a,
    (E ψ a).1.trans_le (w236418 (E _ a.v179057).2 H w223984 hy a.v179057)⟩) le_rfl
  exact ⟨N, _, r, b, β, n, m, R, h.toCore, fun U τ₁ τ₂ a => w635440 H a w223984 hy τ₁ τ₂ _
    (h.w491430 w998910 H a τ₁ τ₂) (h.w702687 H hy (fun _ => H.w701426) a τ₁ τ₂),
    fun U τ₁ τ₂ a => size H w223984 hy a hp h τ₁ τ₂⟩

end w461327.E
