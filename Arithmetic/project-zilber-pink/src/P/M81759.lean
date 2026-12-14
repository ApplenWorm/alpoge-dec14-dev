module
public import P.M77087
public import P.M30952
public import P.M91272
public import P.M90708
public import P.M96174
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

attribute [-instance] w357961.w075803.instFactPrimeValNat_p

set_option maxHeartbeats 800000

theorem w178017.w174081 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : w178017) (ω : v052466) (S G L l η : ℝ) (q₁ w073512 : ℕ)
    [NeZero q₁] [NeZero w073512] (U : ℝ → ℝ≥0) (X : w131897 → ZMod q₁) (Y : w131897 → ZMod w073512)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w913560 ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ w073512) →
    (w073512 : ℝ) * S ^ 40 ≤ q₁ → w369767 (v908891 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : w131897 → ZMod (P : ℕ), w369767 (v908891 e₁ e₂) →
        w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.w173384 P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.w173384 P (g P) (fun ω => e₁ ω + 2 * e₂ ω))) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.w463243 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)))
      (Sum.elim (fun _ => w136914 (v156606 X fun ω => 6 * w136914 Y ω)) (fun _ => w136914 (v156606 X fun ω => 2 * w136914 Y ω)))
      (l * L ^ c) (650 / S) := by
  refine ⟨c₀ + 40, ?_⟩
  intro w ω S G L l η q₁ w073512 _ _ U X Y f g hreg hL2 w702144 w011886 hLc w147088 w285604 w726199 w813203 w802636 w458178 w807206 w667311 w572634
    hq₁ w715305 w994738 hXY w262958 w721042 hfg w070144
  obtain ⟨w088852, w903318, w817782, w528228⟩ := id hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w308160 : 0 < l := by linarith
  have w831488 : 1 ≤ L := by linarith
  have w947350 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have w683911 : L ≤ S := by linarith
  have w224482 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have w003059 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have w604852 : S ≤ l := w003059.trans w285604
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.w654244
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have w787851 : Real.log l ≤ L := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(w572634 P₀ hP₀).2]
    exact (Real.log_le_log w308160 h1).trans (w011886 P₀ hP₀)
  have w779806 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (w011886 P hP).trans w683911
  have hn3 : ∀ v : Fin 3, w074350 v ≤ 6 := by
    intro v; fin_cases v <;> simp [w074350]
  have w058702 : ∀ P : Nat.Primes, ∃ E₆ E' : w131897 → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → w369767 (v908891 E₆ E') ∧
      Indep E' (v908891 (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) E₆) ∧
      v780494 (fun ω => E₆ ω ≠ w398963 ((P : ℕ) ^ 1) (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) ω) +
        v780494 (fun ω => E' ω ≠ w398963 ((P : ℕ) ^ 1) (w136914 Y) ω) + 12 * (w073512 : ℝ) / q₁ ≤ v918804 S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have w134757 := (w572634 P hP).1
      have hp0 : (0 : ℝ) ≤ ((P : ℕ) ^ 1 : ℕ) := by positivity
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have w264636 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have w739633 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have w094430 : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have w438286 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have w021124 : (P : ℕ) ^ 1 ≤ w073512 := by
        have h1 := w715305 P hP
        have h2 : (P : ℝ) ≤ w073512 := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨w270243, A', hu, hi, w911673, h'⟩ := w316524 hXY ((P : ℕ) ^ 1) w438286 w021124
      have w593925 : (0 : ℝ) < w073512 := by
        have : (0 : ℕ) < w073512 := Nat.pos_of_ne_zero (NeZero.ne w073512)
        exact_mod_cast this
      refine ⟨w270243, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at w911673 h'
      exact w171399.w460979 w088852 w094430 w593925 w911673 h' (hq₁ P hP) (w715305 P hP) w994738
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using w058702
  have w725189 : w263960 ω S 1 fun (_ : Nat.Primes) (_ : Unit) => w710744 U :=
    w588881.w394413 (γ := fun _ => U) hS1 hS1 w779806 fun _ _ => ⟨w262958, fun μ => by exact_mod_cast w721042 μ⟩
  have w833458 : ∀ v : Fin 3, ∃ (y : w.A.M.F) (w600593 : Nat.Primes → ℝ),
      IsRat w.d y (20 * √L * √(1 + Real.log (√L * S)) + 2) (l * L ^ c₀) ∧ (∀ P, 0 ≤ w600593 P) ∧
      ∑ P ∈ ω.S, ω.w P * w600593 P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → w131897 → ZMod ((P : ℕ) ^ 1),
        w098394 (v918804 S) E (fun _ => w136914 (v156606 X fun ω => ((w074350 v : ℕ) : ℤ) * w136914 Y ω)) →
        dist (w.A.w420401 P y) (w.v896483 P 1 (fun (_ : Unit) => w710744 U) E) ≤ w600593 P := by
    intro v
    have hV := w070144 (fun _ => v156606 X fun ω => ((w074350 v : ℕ) : ℤ) * w136914 Y ω)
      (w588881.w866054 (w588881.w418397 hXY _))
    have ht : w733139 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U)
        (fun _ => w136914 (v156606 X fun ω => ((w074350 v : ℕ) : ℤ) * w136914 Y ω)) :=
      w588881.w979383 w725189 (fun _ => w588881.w677651 hXY.1 _) fun P hP =>
        ⟨_, w588881.w806608 hXY (hE P hP).1 (hE P hP).2.2 (w074350 v) (hn3 v)⟩
    have w254702 : ∀ P ∈ ω.S, ∀ E : Unit → w131897 → ZMod ((P : ℕ) ^ 1), (w369767 fun o α => E α o) →
        w225675 (w.v896483 P 1 ((fun (_ : Nat.Primes) (_ : Unit) => w710744 U) P) E) ≤ √L := by
      intro P hP E w904687
      have h := w.w555798 P (w572634 P hP).1 (fun _ => w228168 w262958 ⟨1, w721042⟩) (ϱ := 1)
        (fun _ μ _ => by simp [w710744, w721042 μ]) w904687
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (w011886 P hP)
    have hν : 1 ≤ √L := Real.one_le_sqrt.mpr w831488
    have w494274 : √L ≤ S ^ 2 := by
      have h1 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.v311397 hreg ht he hν w494274 w254702
  choose y w600593 hyR w029106 hfe hfd using w833458
  obtain ⟨w513716, hR'⟩ := w171399.w374996 (S := S) hL2 hS1 w702144
  set R' : ℝ := 20 * √L * √(1 + Real.log (√L * S)) + 2 with w670018
  have w352298 : ∀ v, IsRat w.d (l.toNNReal • y v) (l * R') (l * (l * L ^ c₀)) := by
    intro v
    have h := IsRat.w687812 (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ w308160.le] at h
  obtain ⟨w557112, hap, hH, hp, hoff, w774704⟩ := w588881.w391953
  have w315607 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans w903318
  have w005050 : 100 ≤ G := by linarith
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans w903318)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have w137266 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have w040100 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) w308160.le
    push_cast
    nlinarith
  have w593899 : L ^ c₀ ≤ l := (pow_le_pow_right₀ w831488 (by omega : c₀ ≤ c₀ + 40)).trans (hLc.trans w604852)
  have hB : ∑ _v : Fin 3, l * (l * L ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * L ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w593899 w308160.le) w308160.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have w417284 : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ w417284 (by norm_num)).trans w528228
  obtain ⟨w₀, hw₀, hM⟩ := w841915 w.w727006 ω w005050 hδ hδ1 (fun v => w588881.w436603 (w074350 v))
    w557112 hap hH hp hoff (by norm_num) w137266 w774704 w352298 hρ hB hΛ
  have hyw : IsRat w.d (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * L ^ (c₀ + 40)) := by
    have h := IsRat.w687812 hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (w171399.w813744 hL2 w667311 w787851 w513716 hR')⟩
  have w829611 := w171399.w296589 (l := l) w088852 w683911 (by linarith) hR'
  have w657882 : ∀ τ, v918804 S ≤ τ → ∀ P ∈ ω.S,
      w098394 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
        (Sum.elim (fun (_ : Unit) => w136914 (v156606 X fun ω => 6 * w136914 Y ω))
          (fun (_ : Unit) => w136914 (v156606 X fun ω => 2 * w136914 Y ω))) := by
    intro τ hτ P hP
    have h := (w588881.w488488 hXY (w572634 P hP).1 (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat] at h
    exact h
  have hst : w263960 ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using w779806 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact w228168 (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact w228168 (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, w710744] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : w733139 ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)))
      (Sum.elim (fun (_ : Unit) => w136914 (v156606 X fun ω => 6 * w136914 Y ω))
        (fun (_ : Unit) => w136914 (v156606 X fun ω => 2 * w136914 Y ω))) :=
    w588881.w979383 hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · exact w588881.w677651 hXY.1 6
      · exact w588881.w677651 hXY.1 2) fun P hP => ⟨_, w657882 _ le_rfl P hP⟩
  have w682388 : v918804 S ≤ 4 * v918804 S := by
    have : 0 ≤ v918804 S := by unfold v918804; positivity
    linarith
  have w112245 : ∑ P ∈ ω.S, ω.w P * ∑ v, w600593 v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * w600593 v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have w740289 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h1 : S ^ 60 = S ^ 2 * S ^ 58 := by ring
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := w285604
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ w308160]
    have w376869 : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have w004267 : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have w337904 : ω.w953472 (S⁻¹ ^ 9) fun P => dist (w.A.w420401 P (l⁻¹.toNNReal • w₀))
      (w.v896483 P 1 (Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))) ≤
        ∑ v, w600593 v P + S⁻¹ ^ 2 := by
    refine v052466.w953472.mono ω hM le_rfl fun P hP hQ => ?_
    have h := w171399.w686783 w (w572634 P hP).1 w667311 w262958 w721042 (hfg P hP).1 (hfg P hP).2.1 (hfg P hP).2.2.1
      (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => w600593 v P)
      (fun v => hfd v P hP _ (w588881.w806608 hXY (hE P hP).1 (hE P hP).2.2 (w074350 v) (hn3 v))) hQ
    linarith
  have hfin := w.w890109 hreg ht hyw w829611
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
    (fun P hP => w657882 _ w682388 P hP) (g := fun P => ∑ v, w600593 v P)
    (fun P => Finset.sum_nonneg fun v _ => w029106 v P) he w112245 w337904
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end w883580
