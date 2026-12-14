import P.M78262

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

namespace w282232

private theorem w960837 {K : Type} [Field K] {W : w058570 K} (g : w328301) (x : W.M.F) : w225675 (g • x) =
    w225675 x := by
  rw [w225675, w225675, ← dist_smul g x 0, w834850]

private theorem w303328 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {y : M.F} {R : ℝ}
    (hR : 0 ≤ R)
    (h : w322661 y 1 R) : w904492.w327685 y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg,
        Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def v259673 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (w573381 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, w904492.w327685 (z a) (R a)) : w904492.v999155 M k where
  g a := w837720 K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [w837720, Matrix.det_fin_two]
  w560302 a b h e := h (w573381 (by simpa [w837720] using e.symm))
  z := z
  R := R
  int := hz

private theorem w068215 {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a =>
        ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem w786293 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (w573381 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, w904492.w327685 (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (v259673 v w573381 z R hz).w932892 ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [v259673, w904492.v999155.v957874, w837720, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n k : ℕ} {lam η : ℝ}

private theorem w880528 (S : w379801 w103826 n lam η) {v : Fin k → ℕ}
    (w573381 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → w103826.M.F)
    (R : Fin k → ℕ)
    (hz : ∀ a, w904492.w327685 (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0)
    (y : Fin k → S.W.M.F) :
    dist ((v259673 v w573381 z R hz).v892529 (((0 : ℤ) : AlgebraicClosure (ZMod p)),
        ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.v133105 (w512847 p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.v133105 (y a)) := by
  set D := v259673 v w573381 z R hz
  have hQ : D.w932892 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    w786293 v w573381 z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = w904492.w004295 ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) :=
      fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, v259673, w904492.w004295, w837720]
  have e : D.v892529 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      w512847 p (fun a => (v a : ℤ)) D.z 0 := by
    rw [w994040 p w573381 w103826.mass D hg, ← D.w775319 hQ, Int.cast_one]
  rw [e, w379801.v133105, ← w342852 p w573381]
  exact w511303 p w573381 _ _ 0

private def w444893 {A : v746865} {k : ℕ} (E : w904492.v999155 A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = w837720 ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.w152852 (E.z a))
    (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : v746865.w494126 A k where
  tov999155 := E
  w858857 a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem w559988 {A : v746865} {d : v622112 A} {C : ℝ} (hA : d.w339979 C) {k R₀ : ℕ}
    (hk : 0 < k)
    (E : v746865.w494126 A k) (w479898 : E.w932892 (v385319 (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).v463997 = μ) (w989617 : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.v892529 (v385319 (0, 1))).w219048 (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.v892529 (v385319 (0, 1))).v463997 = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : v385319 (0, 1) ≠ 0 := w479898.1
  have w492462 : (E.w492462 : ℝ) = k * R₀ := by
    simp [w904492.v999155.w492462, hR]
  have fib := E.w775319 w479898
  have mean : ((k : ℝ≥0)⁻¹ • E.v892529 (v385319 (0, 1))).v463997 = μ := by
    rw [w560912.w064075, ← fib, w904492.v999155.w818702 _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : w032032 ((k : ℝ≥0)⁻¹ • E.v892529 (v385319 (0, 1))) R₀ := by
    have := (w565168.w165265 (E.w093978 ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [w492462]
    push_cast
    field_simp
  have fin := (v746865.w893040 E.tov999155 E.fin (v385319 (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.w219048 hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have w846707 : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.w688688 E (0, 1) (isCoprime_zero_left.2 isUnit_one) w479898
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.v892529 (v385319 (0, 1))) = (k : ℝ)⁻¹ * d.D (E.v892529 (v385319 (0, 1))) := by
    simpa using d.w179796 (k : ℝ≥0)⁻¹ 0 (E.v892529 (v385319 (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [w846707, w492462] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem w275205 {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (w573381 : Function.Injective v)
    (w961853 : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (w463900 : 2 * Real.log V ≤ ε * w716020 C₀ J)
    (hε : 0 ≤ ε) :
    w953472 ((k * k + k) * ε) fun p : w353565 C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a,
          ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have w701534 : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * w716020 C₀ J :=
      fun m hm h =>
    le_trans (by gcongr) w463900
  have pair : ∀ a b : Fin k, w953472 ε fun p : w353565 C₀ J => a ≠ b →
      ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact w953472.v586705 hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (w573381 (by exact_mod_cast e))
    refine (w953472.w162647 hm (w701534 _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast w961853 a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast w961853 b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, w953472 ε fun p : w353565 C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := w961853 a; omega
    refine w953472.w162647 hm (w701534 _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((w953472.w104199 fun a => w953472.w104199 (pair a)).v873474 (w953472.w104199 one)).mono
      (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem v630472 {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem w871998 {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (w513829 : 1 ≤ J)
    (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg w513829).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem w447727 {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t)
    (w344057 : t ^ 6 ≤ l)
    (w450000 : 0 ≤ k) (hk : k ≤ 2 * l) (w669257 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2)
    (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have w702372 : 0 ≤ l := le_trans (by positivity) w344057
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) w450000
        refine mul_le_mul_of_nonneg_right
            (mul_le_mul hk (pow_le_pow_left₀ w669257 hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem w216896 {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (w344057 : t ^ 6 ≤ l) (w568345 : 10 ^ 6 ≤ l)
    (w446294 : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (w450000 : 0 ≤ k) (hk : k ≤ 2 * l) (w669257 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have w702372 : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) w344057
  have w942730 : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR w669257 (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have w285968 : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := w446294
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem w690882 {t l J N : ℝ} (w344057 : t ≤ l) (w568345 : 10 ^ 6 ≤ l) (w446294 : l ^ 20 ≤ J)
    (w479897 : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have w702372 : 0 < l := by linarith
  have w585370 : 1 ≤ J := (one_le_pow₀ (by linarith)).trans w446294
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have w463900 : Real.log J ≤ l := w479897.trans w344057
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right w463900 (pow_nonneg w702372.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := w446294
    _ ≤ J ^ 9 := le_self_pow₀ w585370 (by norm_num)
    _ ≤ N := hN

private theorem w134043 {l k : ℝ} (w568345 : 10 ^ 6 ≤ l) (w450000 : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have w702372 : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 w702372
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ w702372 (by norm_num)]; linarith
  have w349351 : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ w702372]; linarith
  have w336853 : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 =
        l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem w685912 {nu r Y w459300 Ψ l t k : ℝ} (w966905 : 0 ≤ nu) (w575353 : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (w568345 : 10 ^ 6 ≤ l) (w748634 : 4 ≤ t)
    (w354342 : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : w459300 ≤ Y) : w459300 ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have w702372 : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) w702372 hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ w702372]
    nlinarith [pow_le_pow_left₀ w575353 r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end w282232

theorem w269987 (w085638 : w462640) (w352537 : w826989)
    (w549977 : w794693)
    (w796676 : w548929) : w282232 := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, w240261, -⟩ := w549977 hs
  have w673434 : (10 : ℝ) ^ 6 ≤ v594492 s := (w439130.w181769.w056155 le_rfl).trans ok.1
  have w789970 : 57 ≤ w439130.w181769.v080436.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have w344057 : v594492 s ^ 57 ≤ s.lam := ok.w358736 w789970
  have w446294 : s.lam ^ 530 ≤ s.J := ok.w008682 w439130.w181769.v080436.w093699
  have w479897 : Real.log s.J ≤ v594492 s := ok.2.2.2
  have hC : 198 * C ≤ v594492 s :=
    (w439130.w181769.w668024 (by linarith only [(inferInstance : w439130.w181769.w488775 C).le,
                                   (w439130.w181769.v080436.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ v594492 s := le_trans (by norm_num) w673434
  have w954714 : v594492 s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans w344057
  have w562294 : v594492 s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans w344057
  have w786489 : v594492 s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans w954714
  have t11 : 11 * v594492 s ≤ s.lam := by nlinarith only [w786489, w673434, t1]
  have w568345 : (10 : ℝ) ^ 6 ≤ s.lam := w673434.trans w562294
  have w702372 : 0 < s.lam := by linarith only [w568345]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [w568345]
  have w153494 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans w446294
  have w585370 : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans w153494
  have w424531 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans w153494
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [w568345]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans w153494
  have w236583 : s.J ≤ s.J ^ 10 := le_self_pow₀ w585370 (by norm_num)
  have w669257 : 0 ≤ R := v155653.IsRat.w046131 st.rat
  obtain ⟨w, w745500, w848202, w125640, w598256, w352493⟩ :=
      st.rat.v189190 hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have w422126 : w904492.w327685 w R₀ := hR₀ ▸ w282232.w303328 (by linarith only [w669257]) w848202
  have w314851 : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [w669257])
  set g := (c.box i).g
  have w501155 : ∀ t, w904492.w327685 (g t • w) R₀ := fun t =>
    w438137.1 ((w840213 (g t) (δ := 1)).2 (w438137.2 w422126))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have w794563 : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one w702372.le).le.trans (by linarith only [l1])
  have w450000 : 0 < k := by exact_mod_cast w702372.trans_le w794563
  have w815056 : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have w457787 : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans w236583)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at w815056
      push_cast at w815056
      linarith only [w815056, pow_pos (by linarith only [w585370] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, w573381, w109029, w081051, w120792, w354342⟩ :=
      w085638 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := w225675 w) w450000 m0 w501155 (fun t => w282232.w960837 _ _)
  have w296646 : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.w560302 hab (by simp [w109029, w837720, h])
  have w158186 : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero w450000.ne' m0.ne')
  set Z := w282232.w444893 E v (k * m') w109029 (fun a => by rw [w081051]; exact w745500.v481252 _)
      (fun a => (w573381 a).2) w158186 with w508491
  have w479898 : Z.w932892 (v385319 (0, 1)) := ⟨by simp [v385319], fun a => by
    have := (w573381 a).1
    simp [Z, w282232.w444893, w904492.v999155.v957874, w109029, w837720, v385319]
    omega⟩
  have w682158 : 2 ≤ s.lam * v594492 s ^ 2 :=
    le_trans (by linarith only [w568345]) (le_mul_of_one_le_right w702372.le (one_le_pow₀ t1))
  have w870891 : (R₀ : ℝ) ≤ 3 * s.lam * v594492 s ^ 2 := by linarith only [w314851, hR, w682158]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact w457787
  have hX := w282232.w216896 t1 w954714 w568345 w153494 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) w870891
  have w764872 := w282232.w871998 (by positivity) hX w585370 w479897
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    w282232.w447727 C0 hC t1 w954714 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) w870891 w764872
  have w480155 : (Z.w492462 : ℝ) = k * R₀ := by simp [w904492.v999155.w492462, Z, w282232.w444893, w120792]
  obtain ⟨w617307, mean'⟩ := w282232.w559988 hA w450000 Z w479898 (fun a => w120792 a) (B := B) (L := s.lam ^ 4)
      (μ := w.v463997)
    (fun a => by show d.D (E.z a) ≤ B; rw [w081051]; exact (d.w316874 _ w745500).trans_le w125640)
    (fun a => by show (E.z a).v463997 = w.v463997; rw [w081051]; exact (w099116 _ _).2)
        (by linarith only [w352493]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.v892529 (v385319 (0, 1)) with hy
  have w181890 : (Z.w492462 : ℝ) ≤ s.lam ^ 5 := by
    rw [w480155]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * v594492 s ^ 2) :=
          mul_le_mul hku w870891 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * v594492 s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [w568345]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have w700731 : Real.log (2 * Z.H * Z.w492462) ≤ s.lam ^ 5 := by
    rw [w480155]
    exact w764872.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have w881833 : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [w081051]; exact (d.w316874 _ w745500).trans_le w125640
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ w585370 (by norm_num)
  have w423081 := w439130.w181769.w412563.1 (w439130.w181769.w396236 (C₀ := 10) hA le_rfl 5
    (w439130.w181769.v836415 (by intro _ _; omega))) s ok Z w181890 w700731 w881833
  have w683593 := w439130.w181769.w412563.1 (w439130.w181769.w082124 (C₀ := 10) le_rfl) s ok
  have w087302 : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (w573381 a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans w457787
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, w568345]
      _ = s.J ^ 11 := by ring
  have w685533 : 2 * Real.log (s.J ^ 11) ≤ s.w109547 7 * w716020 10 s.J :=
    w282232.w690882 w562294 w568345 w153494 w479897 w683593
  have w605118 := w282232.w275205 (C₀ := 10) (J := s.J) w296646 (fun a => (w573381 a).1) w087302 w685533
    (by unfold Sc.w109547; exact pow_nonneg (inv_nonneg.2 w702372.le) _)
  have good := (st.good.v873474 w423081).v873474 w605118
  have hε : ς + s.w109547 5 + (k * k + k) * s.w109547 7 ≤ ς + 2 * s.w109547 3 := by
    have := w282232.w134043 w568345 (Nat.cast_nonneg k) hku
    unfold Sc.w109547
    linarith only [this]
  set Q : w353565 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ w652623 (T.low p) c I δ (uo p) with hQ
  set w115439 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • w512847 (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with w427218

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.v565840.v892529 ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 :=
          ⟨_, rfl⟩
  have w100907 : Ψ ≤ w225675 w ^ 2 - w225675 ((k : ℝ≥0)⁻¹ • E.v565840.v892529 (0, 1)) ^ 2 + 4 * w225675 w ^ 2 / k := by
    rw [hΨ]; exact w354342
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have w962925 : s.w109547 5 ≤ 1 / 2 := by
    unfold Sc.w109547
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), w568345]
  have w828569 : 0 ≤ s.w109547 5 := by unfold Sc.w109547; exact pow_nonneg (inv_nonneg.2 w702372.le) _
  have w786746 : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast w450000)
  have w456038 : (1 : ℝ) ≤ k := by exact_mod_cast w450000
  have w616971 : ∀ p : w353565 10 s.J, ((dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)) ≤ e ∧
      w652623 (T.low p) c I δ (uo p)) ∧
      (∀ E' : w904492.v999155 (A.res p.1).M k, Z.w540751 p.1 E' → ∀ x : ℤ × ℤ, E'.w932892 (x.1, x.2) →
        dist (A.w420401 p.1 (Z.v892529 (v385319 x))) (E'.v892529 (x.1, x.2)) ≤ s.w109547 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.w420401 p.1 y.w219048) ((𝒮 p).v133105 (w115439 p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      w282232.w068215 (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := w282232.v259673 (M := (A.res P).M) v hc (fun a => A.w420401 P (E.z a)) E.R
      (fun a => v746865.w267651 _ (E.int a)) with w745764
    have w418967 : Z.w540751 P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have w413722 : dist (A.w420401 P w) ((𝒮 p).v133105 (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.w420401 P u) _).trans
          (add_le_add ((w586893 P w u).trans (by linarith only [w598256])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.w420401 P y.w219048) (A.w420401 P y) ≤ 2 := by
        refine (w586893 P _ _).trans ?_
        rw [show y.w219048 = y.v933416 (-y.v463997) from rfl, w560912.w287306 (w280452 A),
            abs_neg, mean']
        linarith only [w352493]
      have w338928 : E'.w932892 (((0 : ℤ) : AlgebraicClosure (ZMod P)),
          ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        w282232.w786293 _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' w418967 (0, 1) w338928
      have f2 := w282232.w880528 (𝒮 p) hc (fun a => A.w420401 P (E.z a)) E.R
        (fun a => v746865.w267651 _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have w207706 : ∑ a, dist (A.w420401 P (E.z a)) ((𝒮 p).v133105 (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.w420401 P (E.z a)) ((𝒮 p).v133105 (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [w081051, w484024, w379801.w787094, _root_.dist_smul]
          exact w413722
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.w420401 P y) ((𝒮 p).v133105 (w115439 p)) ≤ s.w109547 5 + (2 + e) := by
        simp only [w427218, hq, ↓reduceIte]
        rw [w379801.w460046, hy, v746865.w817772, w903466.v039638]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans w207706))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [w456038])]
        linarith only [this, mul_nonneg (sub_nonneg.2 w456038) w828569]
      linarith only [dist_triangle (A.w420401 P y.w219048) (A.w420401 P y) ((𝒮 p).v133105 (w115439 p)), e1, e2, w962925]
    · have w376869 : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, w568345]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ w585370 (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, w815056]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : w637941 P) ≠ ((v a : ℕ) : w637941 P)) →
          dist (A.w420401 P ((k : ℝ≥0)⁻¹ • E.v565840.v892529 ((x : ℚ), 1)))
              ((k : ℝ≥0)⁻¹ • E'.v565840.v892529 ((x : w637941 P), 1)) ≤
            s.w109547 5 := fun x hx => by
        have w087411 : E.w932892 ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [w904492.v999155.v957874, w109029] at h
          simp [w837720] at h
          have : x = v a := by exact_mod_cast
                                 (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have w461796 : E'.w932892 ((((x : ℤ)) : AlgebraicClosure (ZMod P)),
            ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          w282232.w786293 _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' w418967 ((x : ℤ), 1) w461796
        have w895333 := w461796
        rw [Int.cast_natCast, Int.cast_one] at w895333
        simp only [v385319, Int.cast_natCast, Int.cast_one] at f
        rw [E.w775319 w087411, E'.w775319 w895333, v746865.w817772, w903466.v039638]
        exact (mul_le_of_le_one_left dist_nonneg w786746).trans f
      have mv := v155653.w245455 P (m := k * m' - 1) w376869 h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.v565840.v892529 (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.v565840.v892529 (x, 1))
        (fun a => ((v a : ℕ) : w637941 P)) hξ
      have w381964 := w282232.v630472 hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.v565840.v892529 (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have w998745 : dist (g P • A.w420401 P w) (A.w420401 P w) ≤ 3 * √Ψ + 2 * s.w109547 5 := by
        rw [hΨ, ← w381964]
        exact mv
      rw [← w379801.w739804 (𝒮 p), w379801.w787094]
      have t1 : dist (g P • (𝒮 p).v133105 (uo p)) (g P • A.w420401 P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact w413722
      linarith only [dist_triangle4 (g P • (𝒮 p).v133105 (uo p)) (g P • A.w420401 P w) (A.w420401 P w)
          ((𝒮 p).v133105 (uo p)),
        dist_comm (A.w420401 P w) ((𝒮 p).v133105 (uo p)), t1, w998745, w413722, w962925]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.v115716]⟩
  have w425939 : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := w240261 (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.v115716 n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have w423175 : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.v115716]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [w794563, w568345])
  have hlk : (s.w900349 : ℝ) ≤ k := by rw [Sc.w900349, Real.coe_toNNReal _ w702372.le]; exact w794563
  have w253514 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 :=
      fun a => (w087302 a).trans (pow_le_pow_right₀ w585370 (by norm_num))
  have w914168 : ∀ p, Q p → v050344 (w886509 I') (w115439 p) ∧ w652623 (T.low p) c I' (δ + 2) (w115439 p) := fun p hq => by
    simp only [w427218, hq, ↓reduceIte]
    have num := w352537 hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      w282232.w068215 (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact w796676 (T.low p) c i v num.1 num.2.1 w425939 w423175 le_rfl hmem
      ((st.fix p).mono (w114564.w945478 sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (w114564.w945478 sub))) h3 hlk
          w253514 hinj
  have hnorm : w225675 y.w219048 ^ 2 ≤ w225675 u ^ 2 - Ψ + 23 * s.lam * v594492 s ^ 2 := by
    have hy0 : w225675 y.w219048 ^ 2 ≤ w225675 y ^ 2 := by
      rw [w560912.w643623 (w280452 A)]
      linarith only [sq_nonneg y.v463997]
    have w550909 : v385319 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [v385319]
    have w716559 : y = (k : ℝ≥0)⁻¹ • E.v565840.v892529 (0, 1) := by
      rw [hy, w550909, E.w775319 (w550909 ▸ w479898)]
      rfl
    have hr : w225675 w ≤ w225675 u + 2 := by
      unfold w225675
      linarith only [dist_triangle w u 0, w598256]
    rw [← w716559] at w100907
    exact w282232.w685912 (w603083 u) (w603083 w) hr hu w794563 w568345
        (by linarith only [w673434]) w100907 hy0
  refine ⟨Ψ, y.w219048, w115439, ⟨w617307.mono (by linarith only [w314851]) le_rfl, fun j hj =>
      Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(w616971 p hp).2.1, (w914168 p (w616971 p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (w616971 p hp).2.2⟩
  by_cases hq : Q p
  · exact (w914168 p hq).1
  · simp only [w427218, hq, ↓reduceIte]
    exact fun h _ => w834850 h

end w439130.E.w999802
