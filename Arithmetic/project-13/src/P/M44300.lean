import P.M33132
import P.M14948
import P.M83655
import P.M04107
import P.M79487
import P.M58209
import P.M46998
import P.M45145
import P.M24834
import P.M84622
import P.M60499
import P.M81933

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.w078010.w973124.w262670
open w351061 (ht)

private theorem w309533 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {w568087 : InfinitePlace F → v088177 ι}
    {κ₁ : FinitePlace F → v088177 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : w620987 K D W x J u w568087 κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (w568087 v).e l → v (x l) ≤ 1) ∧ ((w568087 v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact w613892 v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem w255544 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {w568087 : InfinitePlace F → v088177 ι}
    {κ₁ : FinitePlace F → v088177 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : w620987 K D W x J u w568087 κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact w613892 w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact w613892 w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem w330358 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem w427829 : w014904 := by
  intro F ι φ _ _ _ _ K D W x J u w568087 κ₁ S sh a b l₁ e t hx hK ha hb
  have key := w542207 (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using w309533 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using w255544 hx hK w l₁)
  rw [key, w330358]
  exact le_of_eq (by ring)

end w439130.w078010

end

namespace w439130.w078010

theorem w961345 : w973124 :=
  w561290 w557665 w055131 w709685 w429348 w378684
    (w709396 w041618 w469595 w096368 w679656
        w585012 w417282
      w085064 w533987 w494754 w175614 w234154
      (fun _ => w167294) (fun _ => w738485) w206525 w606321 w851720
          w427829)

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.w906888.w487073 w439130.v274497 w439130.One
open w351061 (ht)

namespace w678471

theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w186525 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤
    v319926 c := by
  unfold v319926
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => w552000 (c i)]

theorem w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w666759 {σ : Type} {r : ℕ} {𝓛 : v963597 σ r} {g g' : ℕ} (h : g ≤ g') (hL : 𝓛.v074912 g) :
    𝓛.v074912 g' :=
  ⟨hL.1.trans h, fun i => w586498 h (hL.2.1 i), fun i => w586498 h (hL.2.2 i)⟩

theorem w418349 {F : Type} [Field F] [NumberField F] {s : ℕ} (t : Fin s → F) (i : Fin s)
    (w846707 : t i = 0)
    {g : ℕ} (hg : 1 ≤ g) {h : ℝ} (hh : 0 ≤ h) : w739731 g h t := by
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact hg, fun α => ?_, by simpa using w846707⟩
  classical
  rw [coeff_X]
  split_ifs
  · simpa [ht, Height.logHeight₁_one] using hh
  · simpa [ht, Height.logHeight₁_zero] using hh

theorem w152924 {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F)
    {G X : ℝ} (hX : 0 ≤ X)
    (hG : w360535 x V G) (hfin : ∀ w, w868657 w x (V 0))
    (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1 := by
  obtain ⟨S, o, o', -, hsum, hC⟩ := hG
  set N : ℕ := ⌈Real.exp X⌉₊ with w902749
  have w603626 : 1 ≤ Real.exp X := Real.one_le_exp hX
  have w727727 : Real.exp X ≤ N := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N := w603626.trans w727727
  have w757804 : (N : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have w539228 : ∀ w ∈ S, o w ≤ 0 := by
    intro w _
    have := (hC 1 (by simp)).1 w (fun a => by rw [Fin.eq_zero a, Matrix.one_mul]; exact hfin w)
    simpa using this
  have hNF : (N : F) ≠ 0 := by exact_mod_cast
                                 (show N ≠ 0 by exact_mod_cast (show (0 : ℝ) < N by linarith).ne')
  have w896121 : ∀ w : InfinitePlace F, o' w ≤ Real.log N := by
    intro w
    have w557112 : (Matrix.of fun _ _ => (N : F)⁻¹ : Matrix (Fin 1) (Fin 1) F).det = (N : F)⁻¹ := by
      rw [Matrix.det_unique]; rfl
    have key := (hC (Matrix.of fun _ _ => (N : F)⁻¹) (by rw [w557112]; exact inv_ne_zero hNF)).2 w
        (fun a l => by
      rw [Fin.eq_zero a, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, mul_div_assoc,
          map_mul, map_inv₀,
        InfinitePlace.map_natCast]
      calc (N : ℝ)⁻¹ * w (V 0 l / x l) ≤ (N : ℝ)⁻¹ * Real.exp X := by gcongr; exact hinf w l
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith))
    rwa [w557112, map_inv₀, InfinitePlace.map_natCast, Real.log_inv, neg_neg] at key
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum' : (finrank ℚ F : ℝ) * G ≤ finrank ℚ F * Real.log N := by
    calc (finrank ℚ F : ℝ) * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w := hsum
      _ ≤ 0 + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log N := by
          gcongr with w
          · exact Finset.sum_nonpos w539228
          · exact w896121 w
      _ = finrank ℚ F * Real.log N := by
          rw [zero_add, ← Finset.sum_mul]; congr 1; exact_mod_cast InfinitePlace.sum_mult_eq
  have w495959 : G ≤ Real.log N := le_of_mul_le_mul_left hsum' hpos
  have w463900 : Real.log N ≤ X + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

theorem w504042 (d : ℕ) : 4 * (d ^ 2 + 1) ≤ w006416 d ∧ d + 1 ≤ w006416 d := by
  have h1 : (d + 3) ^ 6 ≤ w006416 d := Nat.pow_le_pow_left (Nat.self_le_factorial _) 6
  constructor
  · calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 2 * (d + 3) ^ 4 := by
          have : 4 ≤ (d + 3) ^ 4 := le_trans (by norm_num)
              (Nat.pow_le_pow_left (show 3 ≤ d + 3 by omega) 4)
          have hd : d ^ 2 + 1 ≤ (d + 3) ^ 2 := by ring_nf; omega
          calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 4 * (d + 3) ^ 2 := Nat.mul_le_mul this hd
            _ = _ := by ring
      _ = (d + 3) ^ 6 := by ring
      _ ≤ _ := h1
  · calc d + 1 ≤ (d + 3) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := h1

theorem w219277 (d L : ℕ) : w006416 d ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) := by
  have hx : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have h1 : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) := by
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hx.le _
      _ = _ := by rw [← pow_mul]
  have h2 : 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (L + 4 * (d + 3)) := by
    have w376869 : 8 ≤ 2 ^ (2 * (d + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hx.le hx.le
    calc 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (2 * (d + 3)) * 2 ^ (2 * (d + 3)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = 2 ^ (4 * (d + 3)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc w006416 d = (d + 3).factorial ^ 6 := rfl
    _ ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

theorem w542427 (d L : ℕ) : 2 * 2 ^ 2 ^ (L + 4 * (d + 3)) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  set A := 2 ^ (L + 4 * (d + 3)) with hA
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : A + 2 ≤ 2 ^ (L + 8 * (d + 3)) := by
    calc A + 2 ≤ 2 * A := by omega
      _ = 2 ^ (L + 4 * (d + 3) + 1) := by rw [hA, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * 2 ^ A + 1 ≤ 2 ^ (A + 2) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hle

theorem w822916 (K k L : ℕ) {s s' : ℕ} (h : s ≤ s') : w281435 K k L s ≤
    w281435 K k L s' := by
  unfold w281435
  gcongr

theorem w376118 (K k L s : ℕ) : k * (K + 1) ≤ w281435 (K ^ 3) k L s := by
  unfold w281435
  have h1 : K + 1 ≤ (K ^ 3 + 1) ^ 7 := by
    calc K + 1 ≤ K ^ 3 + 1 := by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · exact Nat.add_le_add_right (Nat.le_self_pow (by norm_num) K) 1
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc k * (K + 1) ≤ 1 * k * (K ^ 3 + 1) ^ 7 * 1 * 1 := by rw [one_mul, mul_one, mul_one]; gcongr
    _ ≤ _ := by gcongr <;> omega

theorem w688946 {S : ℕ} (hS : 4 ≤ S) : 2 * S ≤ S ^ 3 := by
  have : 2 ≤ S * S := by nlinarith
  calc 2 * S ≤ S * S * S := Nat.mul_le_mul_right S this
    _ = S ^ 3 := by ring

theorem w084024 {ι : Type} [Fintype ι] (h : ι → ℝ) {S d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (w224482 : 4 * (d ^ 2 + 1) ≤ S)
    (hcard : Fintype.card ι ≤ 2 * S) (hl : ∀ l, h l ≤ S * d ^ 2 * (H + 1) + S) : ∑ l, h l ≤
        ((S ^ 3 : ℕ) : ℝ) * H := by
  have hS : (4 : ℝ) * ((d : ℝ) ^ 2 + 1) ≤ S := by exact_mod_cast w224482
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have w152520 : 0 ≤ H := by linarith
  have h1 : (S : ℝ) * d ^ 2 ≤ S * d ^ 2 * H := le_mul_of_one_le_right (by positivity) hH
  have h2 : (S : ℝ) ≤ S * H := le_mul_of_one_le_right hS0 hH
  have hT : (S : ℝ) * d ^ 2 * (H + 1) + S ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by linarith
  have w404670 : (0 : ℝ) ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by positivity
  calc ∑ l, h l ≤ ∑ _l : ι, ((S : ℝ) * d ^ 2 * (H + 1) + S) := Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card ι : ℝ) * ((S : ℝ) * d ^ 2 * (H + 1) + S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * S) * (2 * S * ((d : ℝ) ^ 2 + 1) * H) :=
        mul_le_mul hc hT (by positivity) (by positivity)
    _ = (S : ℝ) * S * (4 * ((d : ℝ) ^ 2 + 1)) * H := by ring
    _ ≤ (S : ℝ) * S * S * H := by gcongr
    _ = _ := by push_cast; ring

theorem w465302 {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E)
    (hg : ((1 : ℕ) : ℝ) * E - S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M)
    (hH : (M : ℝ) + 1 ≤ H) : False := by
  have hM' : (2 * ((n : ℝ) + 2)) * ((S : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hg
  have w117673 : H / (n + 2) = 2 * (H / (2 * (n + 2))) := by field_simp
  have hle : H / (2 * (n + 2)) ≤ S + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

end w678471

open w678471 in
theorem w653428 : w678471 := by
  intro w862524 w479239 w703352 w180920 w962639 w618489 w350212 w939350 k F _ _ _ _ _ d n L x₀ 𝓛 c hd hx0 hx1 hsize w659003 hs hL
      w647923 M g w619423
  have hM : M = w281435 (w006416 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d := rfl
  have hg : g = v538031 d 3 (2 ^ 2 ^ (L + 8 * (d + 3))) := rfl
  clear_value M g
  obtain ⟨w224482, hSd⟩ := w504042 d
  have hg1 : 1 ≤ g := hg ▸
    Nat.one_le_two_pow.trans (((w479239 d).2.2 (w522146 d) (w479239 d).1).1 0 (9 ^ 3) _ _
        (Nat.zero_le _) le_rfl)
  have w420040 : 1 ≤ v319926 c := w186525 c
  by_cases hz : ∃ i, w913974 k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact w418349 (w913974 k d x₀ ∘ 𝓛.e) i hi hg1
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  push Not at hz
  have w229907 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have w310665 : 2 ^ 2 ^ (L + 4 * (d + 3)) ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨v, w573381⟩ := w703352 k d 𝓛 c (w913974 k d x₀) w659003
  obtain ⟨N, ξ, hN, hξ, w169087⟩ := w350212 d
  have w886785 := w219277 d L
  generalize w006416 d = S at *
  rcases w180920 d k d (2 ^ 2 ^ (L + 8 * (d + 3))) N 𝓛 c (w913974 k d x₀) v ξ le_rfl
    (w666759 (w229907.trans w310665) hsize) w659003 w573381
    (fun i => w586498 (w886785.trans w310665) (hξ i)) with hrel | w833760
  · rw [hg]; exact hrel
  exfalso
  obtain ⟨r, w172253, c', x, V, A, f, hr, hsr, -, hsize', hc', w552858, -, hf, hP⟩ :=
    w962639 k d (2 ^ 2 ^ (L + 4 * (d + 3))) S N 𝓛 c (w913974 k d x₀) v ξ (by omega) w886785
      (w666759 w229907 hsize) w659003 w573381 hξ hz
  have w361782 : 𝓛.s ≤ d := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have w432643 : w281435 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ M :=
      hM ▸ w822916 _ _ _ w361782
  have w529567 : ((2 ^ 2 ^ w281435 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s : ℕ) : ℝ) *
      (v319926 c' + w067547 (2 ^ w281435 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s) k) ≤
          ht x₀ := by
    rw [hc']
    refine le_trans ?_ w619423
    have h1 := ((w862524 k).2 (2 ^ w281435 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s)).1
    have w462571 : 2 ^ 2 ^ w281435 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ 2 ^ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) w432643)
    have w890153 := ((w862524 k).2 _).2.2 _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) w432643)
    exact mul_le_mul (by exact_mod_cast w462571) (by linarith) (by linarith) (Nat.cast_nonneg _)
  have w513829 : (M : ℝ) + 1 ≤ ht x₀ := by
    have w628122 := ((w862524 k).2 (2 ^ M)).1
    have w221135 : M + 1 ≤ 2 ^ 2 ^ M :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
    have hc1 : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by exact_mod_cast w221135
    push_cast at hc1
    have : ((2 ^ 2 ^ M : ℕ) : ℝ) * 1 ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) *
        (v319926 c + w067547 (2 ^ M) k) := by
      gcongr; linarith
    push_cast at this w619423
    linarith
  have w181255 : 𝓛.s + r ≤ 2 * S := by omega
  have w774791 : 𝓛.s + r ≤ S ^ 3 := w181255.trans (w688946 (by omega))
  have hsum : ∑ l, ht (x l) ≤ ((S ^ 3 : ℕ) : ℝ) * ht x₀ := by
    refine w084024 _ (by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith) w224482
        (by simpa using w181255) fun l => ?_
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    exact (w618489 k F d x₀ hd).2 _ P hPb
  have w053627 : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  obtain ⟨u, hu0, w942800, w573938⟩ := w939350 k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r w172253 c' x V A
    (ht x₀) (by omega) w053627 hs hr w774791 (w666759 (w542427 d L) hsize') w552858 w529567 hsum
  set v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l with hv₁
  have hli : LinearIndependent k v₁.row := by
    rw [linearIndependent_unique_iff]
    obtain ⟨j₀, w095346⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    intro h0
    have h1 := congrFun h0 (𝓛.e j₀)
    simp [v₁, Matrix.row, w573381.1] at h1
    exact w095346 h1
  have w646888 : w419946 ξ (w913974 k d x₀) v₁ := by
    intro c₀
    obtain ⟨γ, hγ, w730233⟩ := w833760 (fun j => c₀ 0 * u j)
    refine ⟨γ, fun l => ⟨(hγ l).1, ?_⟩, w730233⟩
    rw [(hγ l).2, Fin.sum_univ_one]
    simp only [v₁, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have w908846 : ∀ i, Matrix.vecMul u V (f i) = ∑ l,
      aeval (w913974 k d x₀) (pderiv l (ξ i)) * v₁ 0 l := by
    intro i
    simp only [Matrix.vecMul, dotProduct, (hf i).2, v₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : 0 ≤ ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) := by
    have := (M.cast_nonneg : (0 : ℝ) ≤ M)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have w510611 := w152924 _ _ hX (w169087 k F x₀ 1 v₁ hd hx0 hx1 hli w646888) (fun w => by
    obtain ⟨c₀, hc₀, hl⟩ := w942800 w
    refine ⟨c₀, hc₀, fun i => ?_⟩
    have h := hl (f i)
    rw [(hf i).1, w908846 i] at h
    exact h) (fun w i => by
    have h := w573938 w (f i)
    rw [(hf i).1, w908846 i] at h
    exact h)
  have w433931 : 2 * (n + 2) * (S + 1) ≤ M := hM ▸ w376118 S (2 * (n + 2)) _ d
  exact w465302 w647923 w510611 w433931 w513829

end w439130.w078010

end

namespace w439130.w078010
open w439130.V.v817492

theorem w404645 : w401232 := by
  intro w727006 d b
  have h := ((w727006 d).2.2 (w522146 d) (w727006 d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end w439130.w078010

namespace w439130.w078010
open w439130.V.v817492

theorem w525980 : w215125 := by
  intro w727006 d b b' h
  exact ((w727006 d).1.1.iterate (9 ^ 3)) h

end w439130.w078010

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.w906888 w439130.v274497
open w351061 (ht w647290)

private theorem w441119 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem w749507 : w085940 := by
  intro F _ _ n x₀ Y w597482 w573381
  have hS : 0 ≤ w647290 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (w293640 x₀) (div_nonneg (w441119 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (w647290 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (w647290 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold w481695 w836812
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end w439130.w078010

end
