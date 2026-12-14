import P.M89961
import P.M80410
import P.M68125
import P.M60646

noncomputable section
namespace w439130.w660845
open Polynomial w357961.w560388.w846893
open w357961.w080701 (w702044)
open D (w101995 w330585 w519127 w184290 w933866 w074208 w647319 w267009 w314397 w282860)

namespace w819819

theorem w014367 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * (w169090 a N + 1 + 2 * N * (v989661 a N + 1)) + 2 * N * (w169090 a N + 1 + v989661 a N) ≤ w117922 a N ∧ 30 * a * N ^ 2 ≤ w117922 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [w169090, w355979, v989661, w117922, show M + 2 - 1 = M + 1 from rfl]
  constructor <;> ring_nf <;> omega

theorem w419725 (p : ℕ) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    p * (2 * N * (v989661 a N + 1)) ≤ w355979 a N * (2 * N * w601201 p a N + 2 * N * w456038 p N) := by
  have hk : p ≤ 8 * N * w456038 p N := by
    have h1 := Nat.div_add_mod (p + 8 * N - 1) (8 * N)
    have h2 := Nat.mod_lt (p + 8 * N - 1) (show 0 < 8 * N by omega)
    unfold w456038
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize w456038 p (M + 1) = k at hk ⊢
  have h2 : p * (2 * a * M + 1) ≤ w355979 a (M + 1) * k :=
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (8 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold w355979; ring
  have h3 := Nat.mul_le_mul_left (2 * (M + 1)) h2
  simp only [v989661, w601201, Nat.add_sub_cancel]
  nlinarith [h3]

end w819819

open w819819 in
theorem w474829 : w819819 := by
  intro h5 w911673 h7 w376869 hL w004267 w675665 hP hF hW a N l p _ hp G m0 ζ hG
  have ha : 1 ≤ a := hG.data.a1
  have hN : 2 ≤ N := hG.data.N2
  have w687945 : 30 * a * N ^ 2 < p := (w014367 ha hN).2.trans_lt hp
  obtain ⟨w246726, w064738, w000881, w579418, w795580, w640775⟩ := hW p (w702044 p) a N G m0 ζ
  replace w795580 := w795580 ha (by omega)
  obtain ⟨C0, w819175, hc0, hc1⟩ := h7 p (w702044 p) a N G hG.shape
  obtain ⟨b, w776756⟩ := w376869 p (w702044 p) a N l _ C0 hG.data hG.w403806 w819175
  have hdl := hG.data.R 1 (one_dvd _) (one_dvd _)
  have hdisc : (w225675 (G.map (mapRingHom w933866)) (derivative (G.map (mapRingHom w933866)))).eval
    (w267009 ζ (0, 0) / w267009 ζ (2, 0) ^ (2 * N)) ≠ 0 := hG.w739387
  generalize w225675 (G.map (mapRingHom w933866)) (derivative (G.map (mapRingHom w933866))) = Δ at w776756 hdl hdisc
  generalize G.map (mapRingHom w933866) = w929335 at w776756 w819175 hc0 hc1
  have w547309 := hc0 ▸ w579418 (hG.rel 0) 0 (by norm_num)
  have w537358 := hc1 ▸ w579418 (hG.rel 0) 1 (by norm_num)
  have hx : w267009 ζ (0, 0) ≠ 0 := hG.x0
  have hw : w267009 ζ (2, 0) ≠ 0 := hG.w579066
  obtain ⟨w812317, w731111, w474007, w663607, w167635⟩ := hL p (w702044 p) a N w929335 b Δ C0 w776756 w819175
  obtain ⟨hat, hg⟩ := w167635 _ w547309 hw hdisc
  obtain ⟨q, qs, w020806, R, R', w188411, w898539, w713276⟩ := h5 (w702044 p) p a N _ b _ _ w776756 w687945 _ _
    (MvPolynomial.eval (w267009 ζ) (lead p (2 * N) 0) / w267009 ζ (2, 0) ^ (p * (2 * N + 1))) hat hdisc
  have w561511 : w943200 p a N Δ 0 R R' :=
    ⟨(D.w863053 (w702044 p) a).2.2.1 _ _ _ (by omega) w898539.1, (D.w863053 (w702044 p) a).2.2.1 _ _ _ (by omega) w898539.2⟩
  obtain ⟨q', w939531, w558500, ρ, -, w247127, w187560, w850106, w392929, d1, d2, d3⟩ := w911673 (w702044 p) p a N _ b _ _ w776756 w687945 q qs w020806 R R' w188411 w561511
  obtain ⟨w261472, w996371, w526729⟩ := w004267 p (w702044 p) a N w929335 b Δ C0 w776756 w819175 w687945 q' w939531 w558500 ρ R R' w898539 w247127 w187560 w850106 w392929 d1 d2 d3
  have w759951 := w526729 _ w547309 w537358 hw w713276
  have hg0 : w519127 p (w702044 p) (w330585 (w702044 p) (w857822 a N w929335)) ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨w594103, α, β, w157548, hα, hβ⟩ := w675665 p (w702044 p) a N (w355979 a N) (a * N * (N - 1)) (v989661 a N + 1) Δ w776756.ne w776756.w305798
  have e1 : 2 * N * (a * (N - 1)) + w831172 a N 1 = 2 * N * (a * N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [w831172, Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  obtain ⟨V, A, w465394, w926895, hV, w770294, w833412, hA, w076856, w400209⟩ := hP p (w702044 p) (w831172 a N) _ _ _ _ (w355979 a N) _ _ _ _ _ rfl hg0 w812317
    w731111 (e1 ▸ w474007) (e1 ▸ w663607) w261472 w594103 w996371 (w419725 p ha hN)
  have e2 : w355979 a N * (2 * N * w601201 p a N) + 2 * p * (2 * N * (a * (N - 1))) = p * (2 * N * v989661 a N) := by
    unfold v989661 w601201; ring
  rw [e2] at hV hA w076856 w400209
  obtain ⟨u, hu⟩ : ∃ u, w355979 a N * Δ.natDegree = u + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (by unfold w355979; positivity) (by omega))
  obtain ⟨v, w573381⟩ : ∃ v, w355979 a N * (a * N * (N - 1)) = u + 1 + v :=
    Nat.exists_eq_add_of_le (hu ▸ Nat.mul_le_mul_left _ w776756.w305798)
  have w257914 : w169090 a N = u + 1 + v + v989661 a N := by unfold w169090; rw [w573381]
  have w694113 : p * w355979 a N * (2 * N * Δ.natDegree) = p * (2 * N * (u + 1)) := by rw [← hu]; ring
  rw [w694113] at hA w076856 w400209
  rw [w573381, hu, show u + 1 + v + (v989661 a N + 1) - (u + 1) = v + v989661 a N + 1 by omega] at hα
  rw [w573381] at hβ w157548
  rw [show p * (2 * N * (u + 1)) + p * (2 * N * v989661 a N) - p * (2 * N * (v989661 a N + 1)) = p * (2 * N * u) from
    Nat.sub_eq_of_eq_add (by ring)] at hA
  have w070626 := w314397 hα p
  have w627885 : (α ^ p * A + β ^ p * V).IsWeightedHomogeneous (w499190 (w831172 a N) p) (p * (2 * N * w169090 a N)) := by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · convert w070626.mul hA using 1
      rw [w257914]; ring
    · convert (w314397 hβ p).mul hV using 1
      rw [w257914]; ring
  have w788995 : MvPolynomial.X (2, 0) ^ (p * (2 * N * (v989661 a N + 1))) * (α ^ p * A + β ^ p * V) =
      V * (MvPolynomial.X (0, 0) ^ p) ^ (w169090 a N + 1) + -(α ^ p * w465394) * w330585 (w702044 p) (w857822 a N w929335) ^ p +
        -(α ^ p * w926895) * w352017 p a N w929335 C0 := by
    have h := congrArg (· ^ p) w157548
    simp only [add_pow_char, mul_pow, ← pow_mul] at h
    rw [mul_comm (w355979 a N) p, mul_comm (2 * N * (v989661 a N + 1)) p, mul_comm _ p] at h
    rw [← pow_mul, w257914, add_assoc (u + 1 + v), h]
    linear_combination (-α ^ p) * w833412
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w473490 : ∀ (e : ℕ) (E : w101995 (w702044 p)), E.IsWeightedHomogeneous (w499190 (w831172 a N) p) e →
      e ≤ p * (2 * N * (w169090 a N + 1 + v989661 a N)) →
      w647319 (w702044 p) E ∈ w271546 p w184290 (w702044 p) 1 ((2 * N * (w169090 a N + 1 + v989661 a N) : ℕ) : ℝ) := by
    intro e E hE he
    refine w282860 (w795580 e E hE).2 ?_
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have hE : ∀ {E : w101995 (w702044 p)} {j : ℕ}, E.IsWeightedHomogeneous (w499190 (w831172 a N) p)
      (p * (2 * N * (u + 1)) + p * (2 * N * v989661 a N) - j) →
      w647319 (w702044 p) (-(α ^ p * E)) ∈ w271546 p w184290 (w702044 p) 1 ((2 * N * (w169090 a N + 1 + v989661 a N) : ℕ) : ℝ) := by
    intro E j hE
    rw [map_neg]
    refine neg_mem (w473490 _ _ (w070626.mul hE) ((Nat.add_le_add_left (Nat.sub_le _ _) _).trans (le_of_eq ?_)))
    rw [w257914]; ring
  have w513159 := w473490 _ _ w627885 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have heq := congrArg (w647319 (w702044 p)) w788995
  rw [← hc0, ← hc1] at heq
  simp only [map_add (w647319 (w702044 p)) (_ + _), map_add (w647319 (w702044 p)) (V * _), map_mul (w647319 (w702044 p)) (-_),
    map_mul (w647319 (w702044 p)) V, map_mul (w647319 (w702044 p)) (MvPolynomial.X _ ^ _), map_pow] at heq
  rw [w246726 0 (by norm_num), w246726 1 (by norm_num), ← w640775,
    show w647319 (w702044 p) (MvPolynomial.X (2, 0)) = MvPolynomial.X (w074208 2 0) by simp [w647319, D.w642895]] at heq
  have hk := (w014367 ha hN).1
  refine ⟨w647319 _ (α ^ p * A + β ^ p * V), w282860 w513159 (Nat.cast_le.2 (by omega)), ?_,
    hF p (w702044 p) (w439441 p (w702044 p) a N G m0) (w933866 m0) _ _ _ _ _ _ _ _ hG.m0' w064738 w513159
      (w473490 _ _ hV (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (hE w076856) (hE w400209) heq (by omega) hk, ?_⟩
  · refine w282860 (w795580 _ _ w627885).1 (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  · rw [w000881]
    intro h
    have h' := congrArg (MvPolynomial.eval (w267009 ζ)) w788995
    rw [map_mul, h, mul_zero] at h'
    simp only [map_add, map_mul, map_pow, w547309, w537358, MvPolynomial.eval_X, zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero, add_zero, w770294 _ w547309] at h'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ w759951)) (pow_ne_zero _ (pow_ne_zero _ hx)) h'.symm

end w439130.w660845
