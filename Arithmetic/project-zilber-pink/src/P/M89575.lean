import P.M73631
import P.M21610
import P.M68198

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
namespace v286093
open w810138.F
variable {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ}

theorem w387345 {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := w810138.w047994.w835049 h (RingHom.id ℂ) s x
theorem w475112 (P : MvPolynomial κ ℂ) (c₀ : κ) {e : ℕ} (he : P.totalDegree ≤ e) : ∃ Q : MvPolynomial κ ℂ,
    Q.IsHomogeneous e ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ e * eval (fun c => x c / x c₀) P := by
  refine ⟨∑ k ∈ Finset.range (P.totalDegree + 1), MvPolynomial.X c₀ ^ (e - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (e - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans he)] at this
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e1 : x = x c₀ • fun c => x c / x c₀ := funext fun c => (mul_div_cancel₀ _ hx).symm
    have e2 := w387345 (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e1] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans he)]
omit [Fintype κ] in
theorem w822678 {c₀ : κ} {P : MvPolynomial κ ℂ} :
    P ∈ w255389 θ c₀ Y ↔ ∀ y ∈ Y, θ y c₀ ≠ 0 → eval (v343061 θ c₀ y) P = 0 := by
  simp only [w255389, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_ofPred_eq, and_imp, aeval_eq_eval]

theorem w084031 (fill : w810138.w666576) (w595379 : w810138.w325207) (w456038 : v575289) (w475049 : v952115) (w595371 : w738794) {𝒯 : Finset (Finset κ)} (w097175 : v827334 X θ 𝒯)
    {m : ℕ} (sub : Y ⊆ X) (ne : Y.Nonempty)
    (w403806 : ∀ f ∈ w357546 θ, ∀ f' ∈ w357546 θ, (∀ y ∈ Y, f y * f' y = 0) → (∀ y ∈ Y, f y = 0) ∨ ∀ y ∈ Y, f' y = 0)
    (sat : ∀ y ∈ Y, ∀ x ∈ X, w478944 (θ y) (θ x) → x ∈ Y)
    (rk : ∀ c₀ (q : Fin (m + 1) → MvPolynomial κ ℂ), ∃ R : MvPolynomial (Fin (m + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ w255389 θ c₀ Y)
    (cl : ∀ c₀, ∀ T ∈ 𝒯, ∀ x ∈ closure (v343061 θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}), ∏ i ∈ T, x i ≠ 0 →
      x ∈ v343061 θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0})
    (w729444 : ∀ c₀, ∀ x ∈ v343061 θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}, ∃ (Φ : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, Φ w ∈ v343061 θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}) :
    w810138.F.w989219 X (w357546 θ) Y ∧ w810138.F.dim X (w357546 θ) Y = m := by
  have sz := (w475049 A κ X θ 𝒯 w097175).1 Y sub ne w403806
  have e : {τ ∈ X | ∀ f ∈ w357546 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} = Y := by
    refine Set.Subset.antisymm (fun x hx => ?_) fun y hy => ⟨sub hy, fun f _ h => h y hy⟩
    obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (w097175.ne x hx.1)
    obtain ⟨T, hT, hc⟩ := w097175.w344779 x hx.1
    have w986238 : w255389 θ c₀ {τ ∈ X | ∀ f ∈ w357546 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} = w255389 θ c₀ Y := by
      ext P
      rw [w822678, w822678]
      refine ⟨fun h y hy => h y ⟨sub hy, fun f _ h => h y hy⟩, fun h z hz z0 => ?_⟩
      obtain ⟨Q, hQ, w137746⟩ := w475112 P c₀ le_rfl
      have := hz.2 _ ⟨_, _, (isHomogeneous_X ℂ c₀).mul hQ, fun _ => trivial, rfl⟩ fun y hy => by
        by_cases w253539 : θ y c₀ = 0
        · simp [w253539]
        · rw [map_mul, w137746 _ w253539]; exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (h y hy w253539))
      rw [map_mul, eval_X, w137746 _ z0] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left z0)).resolve_left (pow_ne_zero _ z0)
    have pr := (((w475049 A κ X θ 𝒯 w097175).2 c₀).1 _ sz ⟨x, hx, h0⟩).1
    rw [w986238] at pr
    have ev : ∀ z : κ → ℂ, eval z (∏ i ∈ T, MvPolynomial.X i) = ∏ i ∈ T, z i := fun z => by simp
    obtain ⟨y, hy, w445233⟩ := fill κ _ (∏ i ∈ T, MvPolynomial.X i) m _ pr rfl (rk c₀)
      (fun z hz h => cl c₀ T hT z hz (ev z ▸ h)) (fun z hz _ => w729444 c₀ z hz) (v343061 θ c₀ x)
      (mem_zeroLocus_iff.2 fun P hP => by
        rw [aeval_eq_eval]; exact w822678.1 (w986238.symm.le hP) x hx h0)
      (by rw [ev]; exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 hc i hi) h0)
    have h1 : θ x c₀ ≠ 0 := h0
    refine sat y hy.1 x hx.1 ⟨θ x c₀ / θ y c₀, div_ne_zero h1 hy.2, funext fun c => ?_⟩
    have : θ y c / θ y c₀ = θ x c / θ x c₀ := congrFun w445233 c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ h1]
  rw [e] at sz
  obtain ⟨y, hy⟩ := ne
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (w097175.ne y (sub hy))
  have le := (w456038 κ _ (((w475049 A κ X θ 𝒯 w097175).2 c₀).1 _ sz ⟨y, hy, h0⟩).1).1
  refine ⟨sz, ((w595371 A κ X θ 𝒯 w097175).2 Y c₀ sz ⟨y, hy, h0⟩).trans (le_antisymm (Nat.le_of_not_lt fun h => ?_) ?_)⟩
  · obtain ⟨j, hj⟩ := (le (m + 1)).1 h
    obtain ⟨R, a, b⟩ := rk c₀ fun i => MvPolynomial.X (j i)
    exact a (hj R (by rw [rename_eq]; exact b))
  · obtain ⟨Φ, r, a, -, b, c, d⟩ := w729444 c₀ _ ⟨y, ⟨hy, h0⟩, rfl⟩
    obtain ⟨j, hj⟩ := w595379 m κ Φ r a b c
    refine (le m).2 ⟨j, fun R hR => hj R fun w hw => ?_⟩
    obtain ⟨z, hz, w337609⟩ := d w hw
    have := w822678.1 hR z hz.1 hz.2
    rwa [eval_rename, w337609] at this

theorem w999045 (h : F.w982208) : F.w284941 := by
  intro D M κ _ θ 𝒯 m0 w894543 b U y c₀ n q
  obtain ⟨C, hC⟩ := h D M U y m0 w894543 n
  obtain ⟨k, -, w338389⟩ := b.full
  generalize D.w457948 U y = m at q hC ⊢
  obtain ⟨e, he⟩ : ∃ e, ∀ i, (q i).totalDegree ≤ e :=
    ⟨∑ i, _, fun i => Finset.single_le_sum (f := fun i => (q i).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  obtain ⟨d, hd⟩ : ∃ d, d = C * (k * ((m + 1) * e) + 1) ^ m := ⟨_, rfl⟩
  choose Q hQ w137746 using fun α : Fin (m + 1) → Fin (d + 1) => w475112 (∏ i, q i ^ (α i : ℕ)) c₀ (e := (m + 1) * (d * e))
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (d * e) fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (α i).2) (he i))).trans (by simp)))
  have dep : ¬LinearIndependent ℂ fun α (x : D.v460018 U y) => eval (θ x) (Q α) := fun li => by
    have := hC _ _ (fun α x => eval (θ x) (Q α)) (fun α => (w338389 _ _).2 ⟨Q α, hQ α, fun _ _ => rfl⟩) li
    have a : k * ((m + 1) * (d * e)) + 1 ≤ (k * ((m + 1) * e) + 1) * (d + 1) := by nlinarith [Nat.zero_le (k * ((m + 1) * e))]
    have c := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a m))
    rw [mul_pow, ← mul_assoc, ← hd, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at c
    exact absurd (Nat.le_of_mul_le_mul_right c (by positivity)) (by omega)
  obtain ⟨c, hc, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 dep
  let t : (Fin (m + 1) → Fin (d + 1)) → Fin (m + 1) →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun i => α i
  have w109547 : Function.Injective t := fun α β h => funext fun i =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  refine ⟨∑ α, monomial (t α) (c α), fun z => h0 ?_, fun x hx x0 => ?_⟩
  · have := congrArg (fun P => P.coeff (t α₀)) z
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, w109547.eq_iff] using this
  · have := congrFun hc ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w137746 _ _ x0, mul_left_comm (c _),
      ← Finset.mul_sum] at this
    refine Eq.trans ?_ ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ x0))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), map_mul, algebraMap_eq, eval_C]
    rfl
end v286093

end w581521
