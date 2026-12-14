import P.M25305

section

noncomputable section
namespace w403962.w820376.v625783
open Polynomial NumberField IsDedekindDomain w820376.w552837

namespace w492667

theorem w240158 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    w481404 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * w481404 t (v b) f := by
  simp only [w481404, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem w542740 {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem w810618 {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : w145273 d s e x₀ v x V) (a : Fin s)
    (hC : w868657 q x ((C * V) a)) :
    ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (w481404 (w759676.w913974 d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have w908846 : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [w908846, w240158]
  by_cases h0 : MvPolynomial.eval (w759676.w913974 d x₀) f = 0
  · simp [w481404, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * w481404 (w759676.w913974 d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := w542740 (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := w542740 hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem w076531 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L}
    (hy : y ≠ 0)
    (hz : z ≠ 0) : w759676.w397832 w q (y * z) = w759676.w397832 w q y +
        w759676.w397832 w q z := by
  unfold w759676.w397832 w759676.w481559
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem w985309 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : w759676.v367619 w q) :
    w759676.w481559 w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have w713276 : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log w713276 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold w759676.w481559
  omega

theorem w845231 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : w759676.v367619 w q) (s : ℕ) :
    w759676.w397832 w q ((q : L) ^ s) = s := by
  have h : (w759676.w481559 w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (w985309 hw)
  have hp : w759676.w481559 w ((q : L) ^ s) = s * w759676.w481559 w (q : L) := by
    unfold w759676.w481559
    rw [map_pow, WithZero.log_pow]
    ring
  unfold w759676.w397832
  rw [hp]
  push_cast
  field_simp

end w492667

open w492667 in
theorem w000355 : w492667 := by
  intro _ w432643 w572634 w886360 F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw w646646 hC w119982
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := w506582 x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, w691869, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (w506582 x₀ ψ (C * v)).det ≠ 0 := by
    rw [w432643]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) w646646
  have w557112 : N.det = (q : L) ^ s * (w506582 x₀ ψ (C * v)).det := by
    rw [hN, w432643, w432643, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      w759676.w173320 (w759676.w397832 w q) (ψ a' x₀) - K - 0 ≤
          w759676.w397832 w q (N a a') := by
    intro a a' w713276
    have w784412 : w552837.v739766 x₀ ((C' * v) a) ≠ 0 := fun h0 => w713276 (by simp [hN, w506582, h0])
    have w908846 : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := w691869 (C' a)
    rw [← w908846] at hγ
    have hb := (w572634 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ w784412
      (w810618 hG a (w119982 a))).1
    simpa [hN, w506582] using hb
  have w137697 := w886360 L w q s N
      (fun a' => w759676.w173320 (w759676.w397832 w q) (ψ a' x₀) - K)
          (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [w557112]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [w557112, w076531 w q (pow_ne_zero _ hq) hD0, w492667.w845231 hw] at w137697
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w137697
  linarith

end w403962.w820376.v625783
