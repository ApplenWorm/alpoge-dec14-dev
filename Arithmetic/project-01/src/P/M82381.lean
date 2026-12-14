import P.M75688
import P.M75857
import P.M86282
import P.M94629
import P.M70795
import P.M24090

namespace w595962

open w242173.K w242173.K.w561525 Matrix w807688 MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : w340002 →+* ℂ}

def w089635 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ V (Fin g) := .mk' w502884 w240570

noncomputable def w457869 (h : w421579 Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : v748001 g k (V (Fin g) ⧸ L.map (w089635 g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  w499241 := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (w089635 g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨w385834 Ω, h.w499379, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.w518426 _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem w884518.w919832 {F : V (Fin g) → ℂ} (hF : w884518 N Ω r F) (h : w421579 Ω) (hN : Even N) (M₀ : M ≠ 0)
    (hM : N * r ∣ M) (z : ∀ l : w529675 (Fin g) (N * M), F (v422919 M (up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.w163248 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨s, hs⟩ := v040221 (m := N * M) l
  obtain ⟨q, hq⟩ := hs 0
  rw [show up (0 : w529675 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have e : v422919 M l = v422919 M (up s) + (N : ℝ) • w502884 q := by
    rw [hq, v422919, v422919, w240570, w586524]
    push_cast
    match_scalars <;> field_simp
  exact mul_ne_zero (w714227 _) (e ▸ hl) ((congrFun (hF.period q) _).trans (z s))

theorem w571688 (h : w421579 Ω) (w568087 : κ ≠ 0) (alg : ∀ b, IsAlgebraic ℚ (w071700 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : w529675 (Fin g) N) : IsAlgebraic ℚ (v779970 N Ω (v422919 M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := w480518 h M₀ hM l b
  rw [q, mul_div_assoc, ← w368857]
  refine IsAlgebraic.mul (by simpa using w683075 (n * (1 / M ^ (2 : ℕ))))
    (w667191 (α := w529675 (Fin g) 2) (y := fun s => w071700 M Ω s / κ) (fun s => ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := w321539 h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (w252331 Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (w714227 _)).2 (w010727 h (t d)), mul_div_assoc]
    exact (w683075 _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (w071700 M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace v748001
variable {C : Type} [AddCommGroup C] {X : v748001 g k C ⊥}

theorem v907411.w192247 {F : V (Fin g) → ℂ} (h : X.v907411 F) (σ) : X.w290905 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := w181545 e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.w287657 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [w066929] at hz
  rw [w127752, w066929]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem w780163 (w568087 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (w071700 8 X.Ω b / κ)) {w : w529675 (Fin g) (16 * k * M) → w529675 (Fin g) (16 * k) → w340002}
    (hw : ∀ l b, v779970 (16 * k) X.Ω (v422919 M (up l)) b = κ * e (w l b)) {v : Fin m → _ → w340002}
    (span : Submodule.span w340002 (Set.range v) =
      Submodule.span w340002 ((fun b l => w l b) '' {b | w101243 X.map.ker ((16 : ℝ) • v749107 b)})) :
    ∃ ψ : Fin m → V (Fin g) → ℂ, X.w528823 ψ ∧ (∀ i l, ψ i (v422919 M (up l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.v907411 F) (h' : X.v907411 G) : X.v907411 (F + G) := ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.v907411 0 := by simpa using (w770401 (X := X)).smul 0
  have value {b} (hb : w101243 X.map.ker ((16 : ℝ) • v749107 b)) (x) : X.v414582 b x = v779970 (16 * k) X.Ω x b := by
    rw [v414582, ite_eq_left hb, w791820 X.w499241]
  have lift : ∀ u ∈ Submodule.span w340002 (Set.range v), ∃ F, X.v907411 F ∧ (∀ l, F (v422919 M (up l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (w415959 b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ w568087]
      · obtain ⟨l, hl⟩ := X.integral _ (w298080 hx (dvd_mul_left n M))
        obtain rfl : x = v422919 (M * n) l := by
          rw [v422919, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact w571688 X.w499241 w568087 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).w192247 σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : w101243 X.map.ker ((16 : ℝ) • v749107 b)
  swap
  · rw [v414582, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun w340002).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (w415959 b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ => add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).v262091.w919832 X.w499241 (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum, mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem w887255.w838394 {ψ : Fin m → V (Fin g) → ℂ} {f Λ} (h : X.w887255 ψ f Λ) (s : X.w528823 ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * w100696 g (16 * k) ∣ M) {v : Fin m → w529675 (Fin g) (16 * k * M) → w340002}
    (val : ∀ i l, ψ i (v422919 M (up l)) = e (v i l)) {S : Set ((Fin (w100696 g (16 * k)) → Fin m) → w340002)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span w340002 S) {y : Fin m → ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.w499241.w867373
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (w100696 g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := w884518.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).v262091) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.w919832 X.w499241 (Even.mul_right (by decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.w261796 s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := v834990.w354140 _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize w100696 g (16 * k) = d at *
    refine ne ((w357067.K.w672972.v249343 e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j, v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end v748001

end w595962
