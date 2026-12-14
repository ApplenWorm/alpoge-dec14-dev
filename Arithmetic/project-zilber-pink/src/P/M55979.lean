import P.M60696
import P.M96150
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)
open w810138.w954241
open w810138.w468798 (w949109)
open w228282.w642562.w641763 (w905812 w431217 w049437)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {κ κ' : ℝ} {a b c : w300491 g}
theorem w136838 (h : Eqv κ a b) : Eqv κ b a := fun x => (h x).symm
theorem w104452 (h : Eqv κ a b) (h' : Eqv κ' b c) (h0 : 0 ≤ κ) (h1 : 0 ≤ κ') : Eqv (κ * κ') a c := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 h1).trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 h0).trans_eq (by ring))⟩
theorem w554892 (h : Eqv κ a b) (ha : a ∈ w499241 g) (hb : b ∈ w499241 g) (e : κ ≤ κ') : Eqv κ' a b := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right e (w379476 a ha x)),
    (h x).2.trans (mul_le_mul_of_nonneg_right e (w379476 b hb x))⟩
theorem w195675 (w180622 : w231960) (h : Eqv κ a b) (ha : a ∈ w499241 g) (hb : b ∈ w499241 g) (h1 : 1 ≤ κ) (γ : w467740 g) :
    Eqv κ (v089970 γ.1 a) (v089970 γ.1 b) :=
  let ⟨_, _, E⟩ := w180622 g; (((E a ha).2.2.2 b hb).2 κ h1 h).2.2.2.1 γ
theorem w875781 (w079641 : v972529) (γ : w467740 g) (h : a ∈ w499241 g) : v089970 γ.1 a ∈ w499241 g ∧ v089970 γ⁻¹.1 (v089970 γ.1 a) = a := by
  have h1 := ((w079641 g).2.2.2 _ ((w079641 g).2.1 γ).1).2 a h
  have e : v886128 γ⁻¹.1 * v886128 γ.1 = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    ((congrArg (fun x : w467740 g => v886128 x.1) (inv_mul_cancel γ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one))
  rw [(w079641 g).1, (w079641 g).1, ← h1.2.2 _ ((w079641 g).2.1 γ⁻¹).1, e]
  exact ⟨h1.1, ((w079641 g).2.2.1 a).1⟩
end
theorem w006661 {m n E : Type} [Norm E] {A : Matrix m n E} {B B' : ℝ} (h : w488775 B A) (e : B ≤ B') : w488775 B' A :=
  fun p q => (h p q).trans e
theorem w533445 {R : Type} [Zero R] {m n : ℕ} {P : R → Prop} {A B : Matrix (Fin m) (Fin n) R} (h0 : P 0)
    (hA : ∀ a b, P (A a b)) (hB : ∀ a b, P (B a b)) (a b) : P (v381367 A B a b) := by
  simp only [v381367, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b
  exacts [hA a b, h0, h0, hB a b]
theorem w182839 (l1 : v804937) (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ w982834 g r, ∀ (lam B : ℝ)
    (γ : w467740 (g + r)), w419489 γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ w499241 (g + r) → w488775 B (w779923 (v089970 γ.1 T)) →
    w488775 (B ^ c) (w040329 (v089970 γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, H⟩ := w705532 l1 w894543 w258653 g r
  refine ⟨c, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := w117055 w079641 w066881 w894543 hγ hT
  have := (w875781 w079641 γ h3).1
  rw [up, a3 _ (w408640 _)] at this ⊢
  exact H _ a1 lam B h1 h2 (w219098 this) h4
theorem w480637 (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) : ∃ c : ℕ, ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : ∀ i : {X : ℝ // 2 ≤ X}, 2 ≤ i.1 := fun i => i.2
  have x := v505362.v011996 hB
  have w := x.pow hB c₁
  have y := (((v505362.const hB (c₂ : ℝ)).mul (((((x.add hB w).pow hB c₀).add hB (x.mul w))).add hB (v505362.const hB 1))).add hB
    ((v505362.const hB 4).mul ((w.add hB ((v505362.const hB 2).mul x)).add hB (v505362.const hB 2)))).add hB (v505362.const hB C)
  obtain ⟨c, hc⟩ := (v505362.const hB 2).mul (y.add hB (y.pow hB c₄))
  exact ⟨c, fun X Y hX e => e ▸ (le_abs_self _).trans (hc ⟨X, hX⟩)⟩
theorem w422105 {t : ℝ} {n : ℕ} (h : 2 * t ≤ n) : Real.exp t ≤ 2 ^ n := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
  calc Real.exp t ≤ Real.exp (n * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 ^ n := by rw [Real.exp_nat_mul]; gcongr; linarith
theorem w032607 {β : ℂ → w300491 (g + r)} {b : w300491 (g + r)} (lam : ℝ) (h : w113782 β b)
    (hβ : ∀ u ∈ v017302, up lam (β u) ∈ w499241 (g + r)) : up (lam + 1) b ∈ w499241 (g + r) ∧
      Tendsto (fun y : ℝ => w074208 (up (lam + 1) (β (y * I)))) atTop (𝓝 (w074208 (up (lam + 1) b))) := by
  refine ⟨w749539 h.1 fun x => ?_, ?_⟩
  · have c1 : Continuous fun T : w300491 (g + r) => x ⬝ᵥ (up lam T).map im *ᵥ x :=
      continuous_const.dotProduct (((continuous_id.add continuous_const).matrix_map continuous_im).matrix_mulVec
        continuous_const)
    refine ge_of_tendsto ((c1.tendsto b).comp h.2) ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact w219098 (hβ _ (by simpa [v017302] using hy)) x
  · have c1 : Continuous fun T : w300491 (g + r) => w074208 (up (lam + 1) T) :=
      continuous_pi fun p => (continuous_id.add continuous_const).matrix_elem p.1.1 p.1.2
    exact (c1.tendsto b).comp h.2

section
variable {d e : Type} [Fintype d] [Fintype e] {c₀ : ℕ} {X : ℝ} {h : MvPolynomial d ℤ} {S : Set (w052118 (w354531 g r) d e)}
  {Γ : Subgroup (w467740 (w354531 g r))} {ρ : Bool → Γ →* w467740 (g + r)} (w321856 : w775528 c₀ X h S Γ ρ)
include w321856
theorem w863286 (w021248 : w363719) {p} (hp : p ∈ S) (j : Bool) : w210497 j p.2.1 ∈ w982834 g r := by
  have := ((w021248 g r g r).1 _ _).1.1 ((w321856.w683382 p hp).2 ▸ (w321856.w683382 p hp).1)
  cases j
  exacts [this.1, this.2]
theorem w680749 (w021248 : w363719) (γ : Γ) : w419489 (g := g + g) (r := r + r) γ.1 := by
  obtain ⟨δ, h1, h2, -⟩ := (w021248 g r g r).2.1 _ _ ((w321856.grp γ).2.2 false) ((w321856.grp γ).2.2 true)
  rwa [show γ.1 = δ from Subtype.ext ((w321856.grp γ).1.trans h2.symm)]
theorem w638894 (w266215 : w468798.w490032) (γ : Γ) {p} (hp : p ∈ S) : sym (w177209 γ.1 p.2.1) = v089970 γ.1.1 (sym p.2.1) :=
  ((w266215 _ p.2.1).2 γ.1 ((w321856.w511153.mem p hp).2 _ γ.2)).2.1
theorem w372009 (w266215 : w468798.w490032) (w021248 : w363719) (γ : Γ) {p} (hp : p ∈ S) (j : Bool) :
    w210497 j (w177209 γ.1 p.2.1) = v089970 (ρ j γ).1 (w210497 j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (w021248 g r g r).2.1 _ _ ((w321856.grp γ).2.2 false) ((w321856.grp γ).2.2 true)
  have h2 := h _ (w863286 w321856 w021248 hp false) _ (w863286 w321856 w021248 hp true)
  rw [← (w321856.w683382 p hp).2, e, ← (w321856.grp γ).1, ← w638894 w321856 w266215 γ hp] at h2
  ext a b
  rw [w210497, h2, submatrix_apply, w304219]; cases j <;> rfl
theorem w467776 (j : Bool) (γ : Γ) : w217070 4 (ρ j γ).1 1 := by
  have := w545883 (w815024 j) (w321856.grp γ).2.1
  rwa [(w321856.grp γ).1, show (w496204 (ρ false γ).1 (ρ true γ).1).submatrix (Sum.map (w899098 j) (w899098 j)) (Sum.map (w899098 j) (w899098 j)) =
    (ρ j γ).1 by ext p q; rw [submatrix_apply, w682748]; cases j <;> rfl] at this
theorem w427864 (w894543 : w907858) (w021248 : w363719) {p} (hp : p ∈ S) {R : ℝ} (h1 : 1 ≤ R) (h2 : ‖p.1‖ ≤ Real.exp R) :
    up (g := g + g) (r := r + r) (X * R) (sym p.2.1) ∈ w499241 (w354531 g r) ∧ ∀ j, up (X * R) (w210497 j p.2.1) ∈ w499241 (g + r) := by
  refine ⟨(w171840 w894543 (w321856.w683382 p hp).1 _).2 ?_, fun j => (w171840 w894543 (w863286 w321856 w021248 hp j) _).2 (w321856.low p hp R h1 h2 j)⟩
  rw [(w321856.w683382 p hp).2, w783054 (w863286 w321856 w021248 hp false) (w863286 w321856 w021248 hp true), w766440 _ _ im rfl, ← w901574 (m := r),
    w089243, w832869]
  exact (w610094 (w321856.low p hp R h1 h2 false) (w321856.low p hp R h1 h2 true)).submatrix finSumFinEquiv.symm.injective

theorem w197635 (w079641 : v972529) (w924829 : w311857) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w266215 : w468798.w490032) (w271599 : w166321) (w437290 : w468798.w522359) (ht : w330708)
    (w824431 : w468798.w961996) (mon : w468798.w776300) (w350338 : w468798.w455217) (w066881 : w867821) (w894543 : w907858) (w021248 : w363719) (w866571 : w063082) :
    (∃ π, w029817 ρ π (w844389 S)) ∧ (∃ π : Γ →* w467740 (g + g), (∀ γ, (π γ).1 = w769232 (g := g + g) (r := r + r) γ.1.1) ∧
      w889322 (fun _ => π) ((fun (T : w300491 ((g + g) + (r + r))) _ => v918804 T) '' ((fun p => sym p.2.1) '' S))) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y : v460876 ((g + g) + (r + r)) ℚ, w155687 Y →
      (w779923 (sym p.2.1) - w779923 (sym q.2.1)) * w228282.toC Y - w228282.toC Y * (w779923 (sym p.2.1) - w779923 (sym q.2.1)) =
        ∑ i, c i • w228282.toC (v886128 (γ i).1.1 * Y * v886128 (γ i)⁻¹.1.1 - Y) := by
  choose π hπ using fun j => w851398 w066881 (ρ j) fun γ => (w321856.grp γ).2.2 j
  obtain ⟨π₂, hπ₂⟩ := w851398 (g := g + g) (r := r + r) w066881 Γ.subtype (w680749 w321856 w021248)
  let Z : w949109 S Γ (g + g) := ⟨w086876 (Fin.castAdd (r + r)), π₂,
    fun p hp => ⟨w896008 _ _, show sym _ ∈ w499241 _ by rw [w065360]; exact (w321856.w683382 p hp).1.2⟩, fun γ p hp => by
      show w074208 (v918804 (g := g + g) (r := r + r) (sym (w177209 γ.1 p.2.1))) = w074208 (v089970 (π₂ γ).1 (sym (w086876 _ p.2.1)))
      rw [w638894 w321856 w266215 γ hp, (w117055 w079641 w066881 w894543 (w680749 w321856 w021248 γ) (w321856.w683382 p hp).1).2.1, hπ₂, w065360]
      rfl⟩
  have w816711 : ∀ γ : Γ, w217070 4 (Z.π γ).1 1 := fun γ => by
    show w217070 4 (π₂ γ).1 1
    rw [hπ₂]; exact w545883 (Fin.castAdd_injective _ _) (w321856.grp γ).2.1
  obtain ⟨C, hC⟩ := w321856.two
  obtain ⟨𝔩, d1, d2⟩ := w866571 (g + g) (r + r) d e _ S Γ |C| w321856.w511153 w321856.conn (fun p hp => (w321856.w683382 p hp).1)
    (fun γ hγ => w680749 w321856 w021248 ⟨γ, hγ⟩) fun p hp R h1 h2 h3 => by
      have := fun j a b => (hC p hp R h1 h2 h3 j a b).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      rw [(w321856.w683382 p hp).2, w783054 (w863286 w321856 w021248 hp false) (w863286 w321856 w021248 hp true)]
      exact w533445 (P := fun z : ℂ => |z.im| ≤ |C| * R) (by rw [zero_im, abs_zero]; positivity) (this false) (this true)
  have hm := fun p hp q hq => w412692 d2 (d1 p hp q hq)
  refine ⟨⟨π, ?_, fun j γ => ⟨(w321856.grp γ).2.2 j, hπ j γ⟩, ?_, ?_, ?_⟩, ⟨π₂, hπ₂, ?_⟩, hm⟩
  · rintro _ ⟨p, hp, rfl⟩ j; exact w863286 w321856 w021248 hp j
  · rintro γ _ ⟨p, hp, rfl⟩
    exact ⟨_, w321856.w511153.w050415 γ.1 γ.2 p hp, funext fun j => w372009 w321856 w266215 w021248 γ hp j⟩
  · have := w077023 w367541 w030712 w271599 w437290 ht w824431 mon w350338 w924829 w321856.w511153 w321856.conn Z π ⟨fun p hp => ⟨fun j => w074208 (v918804 (w210497 j p.2.1)), ?_⟩,
      fun γ => ?_⟩ w816711
    · rw [w844389, Set.image_image]
      convert this using 4 with p _ j
      show _ = sym (w086876 (v602423 j) (w086876 (Fin.castAdd (r + r)) p.2.1))
      rw [w065360, w065360]
      ext a b
      simp only [v918804, w210497, submatrix_apply, w067833]
    · show w074208 (v918804 (g := g + g) (r := r + r) (sym p.2.1)) =
        w074208 (v381367 (sym (w074208 (v918804 (w210497 false p.2.1)))) (sym (w074208 (v918804 (w210497 true p.2.1)))))
      rw [w809892 (τ := v918804 _) (w863286 w321856 w021248 hp false).2.1, w809892 (τ := v918804 _) (w863286 w321856 w021248 hp true).2.1,
        ← w149901, ← (w321856.w683382 p hp).2]
    · simp only [hπ]
      exact (hπ₂ γ).trans ((congrArg w769232 (w321856.grp γ).1).trans (w264034 fun j => (ρ j γ).1))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨n, c, γ, H⟩ := hm p hp q hq
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := H Y hY
    simp only [fun γ => (w321856.grp γ).1, map_inv] at this
    simp only [← (w321856.w683382 p hp).2, ← (w321856.w683382 q hq).2]
    exact this
  · have := w792801 w367541 w030712 w437290 ht w824431 mon w350338 w924829 w321856.w511153 w321856.conn Z w816711
    rw [Set.image_image]
    convert this using 4 with p j
    exact (w065360 _ _).symm
end
end w228282.w642562
