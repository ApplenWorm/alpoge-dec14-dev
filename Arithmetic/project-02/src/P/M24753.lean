import P.M89658
import P.M46179
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField

private theorem w584702 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    w075803.v296260 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold w075803.v296260
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem w893902 (w254772 : w281456) {A : v166225} (W : Finset A.w682678)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.w682678) : Set A.w682678).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.w682678) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (w254772 A.F).1 q _
  unfold v166225.dim
  exact_mod_cast key

private theorem w300405 {t J : ℝ} (w513829 : 100 ≤ J) (w354342 : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have w281186 : 0 < J := by linarith
  have w049856 : 0 ≤ J⁻¹ := inv_nonneg.2 w281186.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) w513829
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le w354342 10
  have w694113 : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have w033666 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem w758356 {J : ℝ} (w513829 : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have w281186 : 0 < J := by linarith
  have w340300 : 2 ≤ √J := (Real.le_sqrt (by norm_num) w281186.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add w281186]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos w281186 5]

private theorem w266498 {t U n : ℝ} (hU : 100 ≤ U) (w525085 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have w313145 : 0 < U := by linarith
  have w721042 : 1 ≤ U := by linarith
  have w038255 : 1 ≤ t := (one_le_pow₀ w721042).trans hUt
  have w217079 : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨w313145.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ w721042 (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) w217079 (le_self_pow₀ w038255 (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) w217079 (le_self_pow₀ w038255 (by norm_num))
  have w694113 : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ w313145.le hsq w217079 (le_self_pow₀ w038255 (by norm_num))
  have w208056 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ w721042 (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos w313145 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right w208056 (by positivity)
      _ = U ^ 60 := by ring
  have w033666 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ w217079 (by positivity)]
    linarith
  have w574061 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem v050269 {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (w525085 : 10 * n ≤ U) (hUt : U ≤ t)
    (w336326 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (w513829 : 0 ≤ J) (hV : 1 ≤ V) (w333658 : 0 ≤ z)
    (w453528 : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have w313145 : 0 < U := by linarith
  have w038255 : 1 ≤ t := by linarith
  have w217079 : 0 < t := by linarith
  have w295866 : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have w513829 : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have w966046 : 0 ≤ X := by positivity
  have w597482 : 0 ≤ X / U ^ 3 := by positivity
  have w977415 : 3 ≤ √t := (Real.le_sqrt (by norm_num) w217079.le).2 (by linarith)
  have w737676 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 w977415
    linarith
  have w488771 : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ w336326 (by positivity)) w453528 w333658 (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have w502008 : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ w313145.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ w038255 (by norm_num)
  have w404854 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left w966046 (by positivity) w502008
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans w488771) w737676
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem w868056 : w955171 := by
  classical
  intro w254772 w991390 w664007 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z w512847
  dsimp only [w037123, w140411.h, w140411.ε]
  obtain ⟨-, -, w354342, ⟨w224432, -, -⟩, -, -, -, -, -, -, -, -⟩ := w664007 hpre
  obtain ⟨hzt, -, w453528⟩ := (w991390 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨w951890, -, w293824, w134693, hUt⟩ := hpre.par.w118401
  have w127002 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans w224432
  have w525085 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) w293824
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := w127002
  have w227398 : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have w011666 : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have w721042 : (1 : ℝ) ≤ U := by linarith
  have w787365 : 10 * (n : ℝ) ≤ U := by exact_mod_cast w525085
  have w670705 : (U : ℝ) ≤ t := (le_self_pow₀ w721042 (by norm_num)).trans hUt
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have hKW : E.w969710.v533259 n * 530 ≠ 0 := by unfold E.w969710.v533259; omega
  have htJ : t ≤ J := (le_self_pow₀ w038255 hKW).trans hpre.par.level.2.1
  have w502362 : (100 : ℝ) ≤ J := by linarith
  have w281186 : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have w621878 : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ w038255 (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ w038255
  have w084809 : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, w674138, w410011, -, hD, w188411⟩ := E.v208099.w740541.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.w641148 (fun _ => ⟨w084809, E.w730737.2.1 Z _ 0 w512847 ()⟩) (Real.rpow_nonneg w281186.le _) w621878 hst
  obtain ⟨w949891, w064939, hD'⟩ := S.w727006.box.ext y₀ _ w674138 w410011
  have w605702 : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.w236950 y₀, _, ⟨w949891, w064939, hD'.trans ?_⟩, ?_⟩
  · rw [w605702]
    have w333658 : 0 ≤ z := (sq_nonneg t).trans hzt
    have w749115 : ∑ α : Unit, w075803.v296260 n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := w584702 S₀.w963999 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 w333658
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (v050269 w011666 w787365 w670705 S₀.w963999
      (hpre.num.w927159.2.1.trans hpre.num.w927159.2.2.2) w281186.le hV1 w333658 w453528 w749115)
  · obtain ⟨B, w314780, hB⟩ := w188411
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP w982678 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.w943592
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            w893902 w254772 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right w314780 hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (w758356 (by linarith)) hdim
    · unfold w999350 w012146
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have w513522 : P.1 ∉ B := fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)
      have w121888 : E.w395727 ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (w300405 w502362 w354342)⟩
      have h1 : dist (A.A₀.w420401 P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ w513522 H w121888
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.w417174 * ∑ x, (a x : ℝ) :=
        S₀.w305471 P.1 hP₀ H a hH.1
      have w167635 : S.v749107 (fun _ _ => (1 : A.v129527)) a P H = S₀.ζ' P.1 H a := by
        have w841431 : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.v129527)) = 1 := by
          ext
          simp
        rw [v501792.v749107, w841431, (S.cont P hP).w515110.base H a hH.1, hpre.above.zeta]
      rw [v166225.w308168, w167635, w605702]
      have w860464 : dist (A.A₀.w420401 P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.w417174 ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.w417174.2
      have w262360 : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (w266498 w011666 w787365 hUt) w262360
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.w420401 P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [w860464, h2, hX, key, e, e', h3]

end w439130.w906888.w682013.v992012
