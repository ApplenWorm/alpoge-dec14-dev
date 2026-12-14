import P.M40802
import P.M91455
import P.M65278
import P.M65089
import P.M68867
import P.M13017
import P.M50376

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.W
theorem w028423 (e : ℕ) : w399838.w447439.w236842 (fun h : w792960 => h e) (e * w790398) := fun p S C => w625919 e p S C p.totalDegree le_rfl
theorem w964610 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e : ℕ} (_ : e ≤ w608293) : ∃ c : ℝ, |c| ≤ w399838.A 1 w608293 ∧ w399838.w447439.w236842 (fun h : w792960 => h e) c := ⟨_, by
  have : 0 ≤ w790398 ∧ w790398 ≤ (12 : ℕ) := by
    rw [w790398]; exact ⟨by positivity, by push_cast; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)]⟩
  rw [abs_of_nonneg (mul_nonneg e.cast_nonneg this.1)]
  exact (mul_le_mul_of_nonneg_left this.2 e.cast_nonneg).trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.2 (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)), w028423 e⟩
end w581521.W
namespace w581521.W
open Metric Complex
theorem w854291 : w399838.w447439.w236842 (fun h : w119352 => h) 1280 := by
  intro g r n hr hg w713276 w423081
  obtain ⟨h, hh, hgh⟩ := w661962 g r hg w713276
  have w143579 : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, w700477⟩ := w359969 h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have w921895 : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have w922698 : z₁ ∈ ball z₁ t := mem_ball_self ht
  have w660186 : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have w830699 : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((w143579 _ (hsub (w660186 u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := w655177 (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht w921895
    (fun u hu => (w830699 u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(w830699 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have w495259 := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) w700477 w922698 (w660186 u hu)
      rw [add_sub_cancel_left] at w495259
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := w495259
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have w102701 : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have w020452 : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (w660186 u hu), by linear_combination w020452⟩
  have hc := w940025 g h r _ n (h z₁) hgh w423081 w102701
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
end w581521.W
namespace w581521.W.w438850
open MvPolynomial Matrix
theorem w819938 (e : ℕ) : w399838.w447439.w236842 (fun h : w243048 => h e) (((e + 1) ^ (e + 1) + 3) * (2 * e + 10)) := by
  rintro A κ _ Y a b k Δ B hB h ⟨I, hI⟩ hi
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := w641148 h I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, w485701, w531433, w644158, -⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have w109557 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have w247127 : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have w187560 : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at w247127 w187560 ⊢
  obtain ⟨r1, r2⟩ := v952775 W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) w450000
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (w187560 _ d3) _) (w187560 _ (by omega)) (w187560 _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast w187560 (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  exact ⟨d, w485701, w249835.mono w531433 r1, w986837 w644158 r2⟩
theorem w552987 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e : ℕ} (_ : e ≤ w608293) : ∃ c ≤ w399838.A 5 w608293, w399838.w447439.w236842 (fun h : w243048 => h e) c := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, w819938 e⟩
end w581521.W.w438850
namespace w581521.W.w650980
open MvPolynomial Matrix Pointwise
open w810138.F (w340002)
theorem w823738 (e : ℕ) : w399838.w447439.w236842 (fun h : w471454 => h e) (3 * e + 4) := by
  classical
  intro κ t x Q f hx hf
  obtain ⟨l, s, a0, a1, a2, a3, w560602⟩ := v896483 x (fun i => (w041353 t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', w277002, w747348, w583709, w462446, w810668⟩ := v791119 ((w041353 x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 w560602
  have h1 : v657442 l * V x * Submodule.span w340002 (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span w340002 (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, v657442, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine w225901.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (w225901.2 (by simpa using a1)) le_rfl
    · exact w560602 i (Finset.mem_univ _)
  have h2 : ∀ z, v657442 z * Submodule.span w340002 (s' : Set ℂ) ≤ V x ^ Q * Submodule.span w340002 (s' : Set ℂ) →
      v657442 (l ^ Q * z) * Submodule.span w340002 ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span w340002 ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, w985628, w183530, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (v657442 l ^ Q), ← mul_pow]
    exact mul_le_mul' (v480059 h1 Q) le_rfl
  have w802905 : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (v841465 t) (Q * (e * Q))
  obtain ⟨G, w586492, g1, g2, w731638⟩ := fin w802905 (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) w277002)
    (by simpa using Finset.mul_mem_mul a3 w462446) (h2 _ (mul_le_mul' (w225901.2 w747348) le_rfl)) (by rw [mul_assoc]; exact h2 _ w810668)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have w570428 : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (w041353 t _ f).2 ⟨G, w586492, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, w731638⟩
  have w969539 := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at w969539
  refine w857491 (v841465 t) ?_ w969539
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring
theorem w928638 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e : ℕ} (_ : e ≤ w608293) : ∃ c ≤ w399838.A 3 w608293, w399838.w447439.w236842 (fun h : w471454 => h e) c := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, w823738 e⟩
end w581521.W.w650980
namespace w581521.W.w987878
open MvPolynomial MeasureTheory w933133
open w810138.F (w340002)
theorem w316517 (aut : w810138.F.w781405) (tb : w395854) (e : ℕ) {c : ℝ} (hc : w399838.w447439.w236842 (fun h : w792960 => h e) c) : w399838.w447439.w236842 (fun h : w926680.w895720 => h e) |c| := by
  intro t k B a ht hi hO hM
  have ht' : AlgebraicIndependent w340002 t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := w460463 aut t ht' k a hi
  have := w430135
  have := w335936 (Fin e) w340002
  obtain ⟨m1, -, w066881, -, w894543, w258653⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map w340002.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp w340002.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map w340002.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using w894543),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (w066881 m).map w340002.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine w500014 t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom w340002.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, w042049⟩ := w258653 z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (w944977 hG ψ p1 p2)⟩, (pow_one _).symm.trans w042049⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← w909641] at hy
    have h2 := (hG (map w340002.subtype (w308761 ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : w340002).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, w614932 (w066881 m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp w340002.subtype with hσ
  have w624511 : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine v054060 (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, w570428, w074350, w809400, -, w888237⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ w809400 hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have w539055 : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast w570428
  rw [← norm_pow, mul_assoc]
  refine (w941637.v485831 _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (w308761 ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) w624511
    fun y w223984 y2 => by
      obtain ⟨φ, hφ⟩ := w585816 aut (eval₂Hom w340002.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨w223984, h⟩))
      rw [eval_map, ← coe_eval₂Hom, w909641, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, w042049⟩ := w888237 z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← w909641, ← w909641]
        exact hφ _))
      have w182631 : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← w042049, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (w182631 ▸ w223984) (w182631 ▸ fun h => y2 (Or.inl h))) N
  have h3 := w708435 ((w074350 m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, w909641, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (w308761 ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (w092819 (w074350 m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left w570428 _)
  have w911673 := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 w911673 ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at w911673
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring
theorem w881773 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (aut : w810138.F.w781405) (tb : w395854) {e : ℕ} (l : e ≤ w608293) : ∃ c : ℝ, |c| ≤ w399838.A 1 w608293 ∧ w399838.w447439.w236842 (fun h : w926680.w895720 => h e) c :=
  let ⟨c, a, b⟩ := w964610 w774495 l; ⟨_, (abs_abs c).trans_le a, w316517 aut tb e b⟩
end w581521.W.w987878
namespace w581521.W.w004738
open MvPolynomial MeasureTheory
open w810138.F (w340002)
theorem w359945 (tb : w395854) {c : ℝ} (hc : w399838.w447439.w236842 (fun h : w119352 => h) c) (e : ℕ) : w399838.w447439.w236842 (fun h : w445754 => h e) (⌈|c|⌉₊ + 2 + (2 * e + 8)) := by
  classical
  intro t δ Q L f j hd hf σ
  by_cases w085608 : f = 0
  · exact ⟨∅, by simp, fun φ _ _ _ => by rw [w085608, div_zero, map_zero, norm_zero]; positivity⟩
  obtain ⟨F, D, f1, e0, e1, f2, w207706⟩ := v784864 (v777704 hd) hf w085608
  have tr := fun φ h => v159054 φ σ h f t
  generalize σ.toRingHom.comp w340002.subtype = σ' at tr
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have w702372 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  generalize w512847 : (Q + L + 2 : ℝ) = Z
  have w020316 : 2 ≤ Z := by linarith
  have w277309 : Q ≤ Z := by linarith
  have e2 : (map σ' D).totalDegree ≤ 12 * Q * Q := (Finset.sup_mono (support_map_subset _ _)).trans e1
  have w694113 : (map σ' F).totalDegree ≤ 2 * Q := (Finset.sup_mono (support_map_subset _ _)).trans f1
  refine ⟨_, le_trans (mul_le_mul' le_rfl (tb e (map σ' D) j (Z ^ (2 * e + 8))⁻¹
    ((map_ne_zero_iff _ (map_injective _ σ'.injective)).2 e0))) ?_, fun φ p1 p2 w042049 => ?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul w702372, ENNReal.ofReal_le_one]
    exact w232604 _ _ _ _ e w020316 q0 (Nat.cast_nonneg _) w277309 (by linarith) (by exact_mod_cast e2)
  have h1 := congrArg φ (v560712 (δ j) (fun o : Option (Fin e) => o.elim f t) (some j) none (δ j f) (fun o => by
    cases o with
    | none => simp
    | some i =>
      rw [Option.elim_some, hd j i]
      by_cases e : i = j
      · simp [e]
      · rw [if_neg (Ne.symm e), pderiv_X_of_ne (by simpa using e)]; simp) F)
  rw [f2, map_zero, map_zero, map_add, map_mul, tr φ p1, tr φ p1, ← pderiv_map, ← pderiv_map] at h1
  have h0 := (tr φ p1 F).symm
  rw [f2, map_zero] at h0
  generalize φ ∘ t = x at p2 w042049 h0 h1
  have hG := fun (s v : ℂ) => opt σ' (x + Pi.single j s) v F
  generalize optionEquivLeft w340002 (Fin e) F = q at hG w207706
  have hc' : ∀ m, Differentiable ℂ fun s : ℂ => (q.map (eval₂Hom σ' (x + Pi.single j s))).coeff m := fun m => by
    simp only [Polynomial.coeff_map]
    exact w402852 σ' x j (q.coeff m)
  have h3 : ∀ s ∈ Metric.ball (0 : ℂ) (Z ^ (2 * e + 8))⁻¹, eval₂Hom σ' (x + Pi.single j s) D ≠ 0 := fun s hs h =>
    w042049 ⟨p2, s, (mem_ball_zero_iff.1 hs).le, (eval_map σ' _ D).trans h⟩
  have h4 : ∀ χ : MvPolynomial (Fin e) w340002 →+* ℂ, χ D ≠ 0 → ((q.map χ).natDegree ≤ q.natDegree ∧ (q.map χ).coeff q.natDegree ≠ 0) ∧
      ∀ v, (q.map χ).eval v = 0 → v ≠ 0 ∧ (q.map χ).derivative.eval v ≠ 0 := fun χ h =>
    ⟨⟨Polynomial.natDegree_map_le, by rw [Polynomial.coeff_map]; exact (w207706 χ h).1⟩, (w207706 χ h).2⟩
  have h2 := w513605 hc (map σ' F) j x (Z ^ (2 * e + 8))⁻¹ (inv_pos.2 (pow_pos (two_pos.trans_le w020316) _)) (φ f) (φ (δ j f))
    _ q.natDegree hG hc' (fun s hs => h4 _ (h3 s hs)) h0 h1.symm
  rw [map_div₀]
  exact w006725 _ _ _ _ _ _ w020316 (Nat.cast_nonneg _) w277309 (by exact_mod_cast w694113) h2
theorem w132989 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (tb : w395854) {e : ℕ} (_ : e ≤ w608293) : ∃ c ≤ w399838.A 3 w608293, w399838.w447439.w236842 (fun h : w445754 => h e) c :=
  ⟨_, by rw [show ⌈|(1280 : ℝ)|⌉₊ = 1280 by norm_num]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, w359945 tb w854291 e⟩
end w581521.W.w004738
