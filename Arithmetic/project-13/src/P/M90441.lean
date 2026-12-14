import P.M85750

noncomputable section
namespace w439130.w906888.w735106
open NumberField Module
open w439130.E.w735106 (w093005 w885182 w455204)

namespace w821328

theorem w050999 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem w110082 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have w966046 : 0 < X := by nlinarith
  have h1 := w050999 X (2 * a) w966046 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem w103960 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have w966046 : 0 < X := by nlinarith
  have w190203 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log w190203 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := w110082 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem w154297 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ w836812 F) :
    Real.log (3 + v200100 F) ≤ 4 * (1 + Real.log (finrank ℚ F) + w836812 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + v200100 F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) := by
    unfold v200100
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have w463900 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + v200100 F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) :=
        Real.log_le_log (by unfold v200100; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + w836812 F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + w836812 F) := by linarith

end w821328

end w439130.w906888.w735106

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w582906 w455204 w885182 w927159 w029735 w529005)

private theorem w275035 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < w582906 n k := by
  unfold w582906
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem w502009 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    w029735 n k * (w885182 k * J) = (1 / (w582906 n k : ℝ) + w455204 k) * J := by
  have hs : (w885182 k : ℝ) ≠ 0 := by
    unfold w885182
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold w029735
  field_simp

private theorem w597004 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (w582906 n k : ℝ) ≤ w529005 n k q J * Real.log q := by
  have hr := w275035 (n := n) hk
  have h := Nat.le_ceil (J / ((w582906 n k : ℝ) * Real.log q))
  unfold w529005
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem w582365 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (w513829 : 0 < J)
    (hq : Real.log q ≤ w455204 k * J) : w529005 n k q J * Real.log q ≤ (1 / (w582906 n k : ℝ) + w455204 k) * J := by
  have hr := w275035 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg w513829.le (mul_pos hr hL).le)
  unfold w529005
  have e : J / ((w582906 n k : ℝ) * Real.log q) * Real.log q = 1 / (w582906 n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem w915336 {F : Type} [Field F] [NumberField F] : w168457 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [w168457, h]

theorem w709340 : w289893 := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c w513829 hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := w275035 (n := n) hk
  have w974735 := w582365 (n := n) hk hL w513829 hq
  have w800715 := w597004 (n := n) hk hL J
  have w890153 : (0 : ℝ) ≤ w885182 k * J := by positivity
  have hT := w502009 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (w529005 n k q J * w927159 n k τ l : ℕ) * Real.log q ≤ (w927159 n k τ l * w029735 n k) * (w885182 k * J)
    push_cast
    rw [mul_assoc (w927159 n k τ l : ℝ) (w029735 n k), hT]
    have : (0 : ℝ) ≤ w927159 n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (w168457 (z l) - ((w529005 n k q J * w927159 n k τ l : ℕ) : ℝ) * Real.log q) ≤ w885182 k * J
    have w528198 : (w582906 n k : ℝ) * τ l ≤ w927159 n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ w927159 n k τ l * (J / (w582906 n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (w927159 n k τ l : ℝ) * (J / (w582906 n k : ℝ)) ≤ w927159 n k τ l * (w529005 n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left w800715 (Nat.cast_nonneg _)
    have hneg : w168457 (z l) - ((w529005 n k q J * w927159 n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (w168457 (z l) - ((w529005 n k q J * w927159 n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (w529005 n k q J : ℝ) * Real.log q ≤ w029735 n k * (w885182 k * J)
    rw [hT]
    exact w974735
  · show (Q' : ℝ) * (w168457 (1 : 𝓞 F) - (w529005 n k q J : ℝ) * Real.log q) ≤ w885182 k * J
    rw [w915336]
    have : 0 ≤ (w529005 n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (w529005 n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end w439130.w906888.w735106

end

end

noncomputable section
namespace w439130.w906888.w735106
open MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w147868 w455204 w927159 w885182 w029735 w232697 w529005 w582906 w110935)

private lemma w418167 (hH : w291650) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ w986759 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (w986759 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold w986759
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma w591748 (hH : w291650) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
    w168457 ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [w168457, hh, max_eq_right h1, Real.log_pow]

private lemma w717753 {ι : Type} (w : ι → ℕ) (l : ι) : w110935 w (X l : MvPolynomial ι ℤ) = w l := by
  simp [w110935, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w709842 : w827347 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c w513829 hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < w885182 k := by simp only [w885182]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := w418167 hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have w938938 : w168457 (z (u j)) = Real.log (house (z (u j) : F)) := by rw [w168457, max_eq_right h1]
  have w250135 : (w986759 q (z (u j)) : ℝ) * Real.log q ≤ w168457 (z (u j)) := by
    rw [w938938, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : w168457 (z (u j)) - w986759 q (z (u j)) * Real.log q < Real.log q := by
    rw [w938938]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨w147078, w551961, w682388⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [w859413, w716883, w232697, w696057, w147868, w699046, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (w885182 k : ℝ)) * (w885182 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (w168457 (z (u j)) - w986759 q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ w885182 k * J := hQ
  · simp only [w859413, w716883, w232697, w696057, w147868, w699046, Matrix.cons_val_one,
        Matrix.cons_val_zero, w717753]
    have hR : (0 : ℝ) < w582906 n k := by simp only [w582906]; push_cast; positivity
    have w061138 : J / (w582906 n k * Real.log q) ≤ w529005 n k q J := Nat.le_ceil _
    have w629535 : (w529005 n k q J : ℝ) < J / (w582906 n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
    have w528198 : (w582906 n k : ℝ) * τ (u j) ≤ w927159 n k τ (u j) := Nat.le_ceil _
    have w157548 : J / (w582906 n k * Real.log q) * Real.log q = J / w582906 n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (w927159 n k τ (u j) : ℝ) * w029735 n k * (w885182 k * J) =
          w927159 n k τ (u j) * (J / w582906 n k + w455204 k * J) := by
        unfold w029735; field_simp
      have hb : (w529005 n k q J : ℝ) * Real.log q ≤ J / w582906 n k + w455204 k * J := by
        have := mul_lt_mul_of_pos_right w629535 hlq
        rw [add_mul, w157548, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (w529005 n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [w591748 hH hq.one_lt.le]
      have w845335 : τ (u j) * J ≤ w927159 n k τ (u j) * (w529005 n k q J * Real.log q) := by
        have h3 : J / w582906 n k ≤ w529005 n k q J * Real.log q := by
          rw [← w157548]; exact mul_le_mul_of_nonneg_right w061138 hlq.le
        have h4 : τ (u j) * J = (w582906 n k * τ (u j)) * (J / w582906 n k) := by field_simp
        rw [h4]
        exact mul_le_mul w528198 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (w986759 q (z (u j)) : ℝ) * Real.log q - ((w529005 n k q J * w927159 n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((w986759 q (z (u j)) : ℝ) * Real.log
            q - ((w529005 n k q J * w927159 n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ w885182 k * J := by positivity

end w439130.w906888.w735106

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w455204 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

private theorem w191123 (F : Type) [Field F] [NumberField F] : 0 ≤ v200100 F := by
  unfold v200100; positivity

private theorem w457247 (hH : w291650) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ w986759 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (w986759 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ w986759 q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (w986759 q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem w255018 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : w168457 y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [w439130.v896959.w168457]
  linarith

private theorem w965740 {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem w115441 : w280023 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c w513829 hq w097668 _ w669174 hz w766263 w035530 j a ha
  set x := z (u j)
  set i := w986759 q x
  have hx : x ≠ 0 := (w766263 j).1
  have hk : (0 : ℝ) < w885182 k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold w885182; push_cast; positivity
  have w142431 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := w191123 F
  have hB : (1 : ℝ) ≤ 3 + v200100 F := by linarith
  obtain ⟨w751579, w788307⟩ := w457247 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (w859413 (s := s) n k q J τ z u (w147868 j () 2) : ℝ) = i + 1 := by
      show ((w986759 q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have w240723 : w716883 (s := s) n k τ u (w147868 j () 2) * (w885182 k * J) = (1 / 4 + w455204 k) * J := by
      show (1 / 4 + w455204 k) / (w885182 k : ℝ) * (w885182 k * J) = _
      field_simp
    rw [hden, w240723]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ w168457 x := by
        rw [← Real.log_pow]
        simp only [w439130.v896959.w168457]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (w751579.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ w513829.le
      nlinarith
    · refine w965740 ?_ w669174
      have hnum : w696057 (s := s) n k q J z u c (w147868 j () 2) =
          (q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine w255018 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ v200100 F * w (x : F) :=
            w035530 j w
        _ ≤ v200100 F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ v200100 F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left w788307.le hr0
        _ ≤ (3 + v200100 F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (w859413 (s := s) n k q J τ z u (w147868 j () 3) : ℝ) = w529005 n k q J + 1 := by
      show ((w529005 n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have w240723 : w716883 (s := s) n k τ u (w147868 j () 3) * (w885182 k * J) =
        (1 / (w582906 n k : ℝ) + 2 * w455204 k) * J := by
      show (1 / (w582906 n k : ℝ) + 2 * w455204 k) / (w885182 k : ℝ) * (w885182 k * J) = _
      field_simp
    rw [hden, w240723]
    constructor
    · have hr : (0 : ℝ) < w582906 n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold w582906; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg w513829.le (mul_pos hr w142431).le)
      have h1 : (w529005 n k q J : ℝ) * Real.log q < J / w582906 n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc w142431
        have h3 : J / ((w582906 n k : ℝ) * Real.log q) * Real.log q = J / w582906 n k := by
          field_simp
        unfold w529005; nlinarith
      have h4 : J / (w582906 n k : ℝ) = 1 / w582906 n k * J := by ring
      nlinarith
    · refine w965740 ?_ w669174
      have hnum : w696057 (s := s) n k q J z u c (w147868 j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((w529005 n k q J : ℝ) + 1) = ((w529005 n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine w255018 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (w766263 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          v200100 F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact w035530 j w
      have w759487 : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (w529005 n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have w728137 : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (w529005 n k q J + 1) * (3 * ‖e (x : F)‖) + v200100 F * ‖e (x : F)‖ := by
        rw [← norm_mul, w759487]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (w529005 n k q J + i + 1) =
            (q : ℝ) ^ (w529005 n k q J + 1) * (q : ℝ) ^ i := by ring
        have w190203 : (0 : ℝ) ≤ (q : ℝ) ^ (w529005 n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (w751579.trans hbx) w190203
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (w529005 n k q J + 1) * 3 + v200100 F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (w529005 n k q J + 1) * 3 + v200100 F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have w094685 : (1 : ℝ) ≤ (q : ℝ) ^ (w529005 n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end w439130.w906888.w735106

end

end
