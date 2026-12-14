import P.M80572

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w837530.w802580
open w228282.w468798 (w370598 w719675)
open MvPolynomial in
theorem w898183 {A κ : Type} (Y : Set A) (θ : A → κ → ℂ) {𝒰 : Finset κ} {c₀} (c0 : c₀ ∈ 𝒰) {f : MvPolynomial (Option κ) ℂ} {c}
    (d : f.totalDegree ≤ c) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous ((1 + 𝒰.card) * (c + 1)) ∧ ∀ T ∈ Y,
      (eval (θ T) Q ≠ 0 ↔ T ∈ w370598 Y θ 𝒰 ∧ eval (w719675 θ c₀ 𝒰 T) f ≠ 0) := by
  have p : ∀ j, (X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous (1 + 𝒰.card) := fun j => (isHomogeneous_X ℂ j).mul (by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i)
  let q := fun o : Option κ => o.elim (X c₀ ^ (1 + 𝒰.card)) fun j => X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)
  refine ⟨∑ i ∈ .range (f.totalDegree + 1), q (some c₀) ^ (c - i + 1) * aeval q (homogeneousComponent i f), .sum _ _ _ fun i u => ?_,
    fun T m => ?_⟩
  · rw [show c + 1 = c - i + 1 + i by have := Finset.mem_range.1 u; omega, mul_add]
    exact ((p c₀).pow _).mul ((homogeneousComponent_isHomogeneous i f).aeval q (Option.rec (isHomogeneous_X_pow _ _) p))
  by_cases z : ∏ k ∈ 𝒰, θ T k = 0
  · exact iff_of_false (by simp [q, z]) fun u => u.1.2 z
  have n := Finset.prod_ne_zero_iff.1 z _ c0
  have e : (fun o => eval (θ T) (q o)) = eval (θ T) (q (some c₀)) • w719675 θ c₀ 𝒰 T := funext fun o => by
    cases o <;> simp [q, w719675, w810138.F.v343061] <;> field_simp
    ring
  rw [and_iff_right ⟨m, z⟩, map_sum, Finset.sum_congr rfl fun i u => show _ = eval (θ T) (q (some c₀)) ^ (c + 1) *
    eval (w719675 θ c₀ 𝒰 T) (homogeneousComponent i f) by
      rw [map_mul, map_pow, aeval_eq_bind₁, w228282.w979088, e, w228282.w145791 (homogeneousComponent_isHomogeneous i f), ← mul_assoc, ← pow_add]
      rw [Finset.mem_range] at u
      congr 2; omega, ← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]
  simp [q, n, z]

open Matrix Complex w581521 w175273 Filter Topology w175273.w892357 w175273.L w175273.w129794
open w810138.F (w357546)
open w810138.w468798 (v017302)
open w228282 (co w833695)
variable {n g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {D : w194980 n} {μ₀ : w295602 n ℂ} {𝔲 : w228282.Sub r}
  (w109143 : w781405) (fx : w935359) (im : w710694) (h₀ : μ₀ ∈ w715738 D) (e : v200799 D μ₀ r B 𝔲)
include w109143 fx im h₀
theorem w569409 : ∃ (F' : w295602 n ℂ → w196953 D μ₀) (η : w295602 n ℚ → w295602 n ℂ → ℝ), (∀ μ ∈ v202846 D μ₀, w012146 D μ₀ μ (F' μ)) ∧ 0 ≤ η ∧
    (∀ Λ k χ f, w232148 D μ₀ Λ k χ f → ∃ C : ℝ, ∀ μ ∈ v202846 D μ₀, ‖f (F' μ)‖ ≤ η χ μ * C) ∧ ∀ ν : ℂ → w295602 n ℂ, (∀ u ∈ v017302, ν u ∈ v202846 D μ₀) →
      (w829812 (ex v512875) fun u => (w228282.w779923 (e.σ (ν u)).1, v337716 (e.σ (ν u)).2)) → (∀ i j, (fun u => (Real.exp |(w833695 (e.σ (ν u)).1 i j).im| : ℂ)) ∈ ex v512875) →
        (∀ i j, (fun u => F' (ν u) i j) ∈ ex v512875) ∧ ∀ χ, (fun u => (η χ (ν u) : ℂ)) ∈ ex v512875 := by
  have m₀ : μ₀ ∈ v202846 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, w012146 D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! A t a1 a2 a3 w560602 w531508 using fun μ m => (hi μ m).2
  obtain ⟨g1, g2, -⟩ := w109143 n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  refine ⟨_, fun χ μ => ‖w228282.w221971 (v508012 ℂ χ ⬝ᵥ -(I • v337716 (t μ)))‖, fun μ m => (w531508 μ m _ f1).2, fun _ _ => norm_nonneg _, fun Λ k χ f h =>
    (h.bdd _ _ f1).imp fun c' b' μ m => ((congrArg norm (h.index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.v801397 (a2 μ m)))) _ _
      (w531508 μ m _ f1).1)).trans (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left (b' _ (g1 _ _ (a1 μ m) (a1 μ m)).2) (norm_nonneg _)),
    fun ν n1 t1 t2 => ?_⟩
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ v017302, ‖φ u‖ ≤ Real.exp (c * ‖t (ν u)‖)) → φ ∈ ex v512875 := fun c φ h => by
    refine w222813 (pow_mem ((ex v512875).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact ((mul_le_mul (le_abs_self c) (w560602 _ (n1 u m)) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have w838305 : w829812 (ex v512875) fun u => I • v337716 (t (ν u)) := .smul (.v361912 fun i => .v376620 (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t (ν u)‖)]))) I
  have w862646 : w829812 (ex v512875) fun u => (A (ν u)).map ofReal *ᵥ μ₀ := ((t1.v957874 l).v121055 w838305).w336717 fun u m => by
    rw [← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 _ (n1 u m)).symm
  replace w862646 : (fun u => (‖(A (ν u)).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex v512875 := w137573.2 fun i => w862646 (LinearMap.proj i)
  replace w862646 : (fun u => ((C' * (1 + ‖(A (ν u)).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex v512875 := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex v512875).smul_mem (pow_mem (add_mem (one_mem _) w862646) N) (C' : ℂ)
  have w023185 : w829812 (ex v512875) fun u => (A (ν u))⁻¹.map ofReal := .v152324 fun i j => w359866 w862646 fun u _ m =>
    (norm_real ((A (ν u))⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 _ (n1 u m)) i j))
  have w330657 : w829812 (ex v512875) fun u => ad D.L ℂ (-(I • v337716 (t (ν u)))) := w838305.v957874 (w581521.L.w447472 D.L ℂ ∘ₗ (-LinearMap.id))
  refine ⟨(((w829812.const 1).add w330657).v159054.mul (w023185.v159054.mul (.const (of F)))).w536605, fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖v508012 ℂ χ i‖) _ fun u _ =>
    ((norm_real _).trans (norm_norm _)).trans_le ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))⟩
  rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [v337716] using norm_le_pi_norm (t (ν u)) i) (norm_nonneg _)
variable (a : w481439) (y : w037870) (w807418 : w277387) {Γ} (gp : e.v854328 M Γ) {c w085098 w111452} (w113447 : w228282.w767388 g M c w085098) (b : B.D.Base M θ w111452) (k : ℕ)
  (s : Finset (w295602 n ℚ)) {G : v783488.w207321} {Φ π} (h : w141995 M (e.σ '' v202846 D μ₀) G Φ π)
include a y w807418 gp w113447 b h
theorem w339508 {c₀ : w228282.w247873 g r M × κ} {𝒰 : Finset _} {U} (c : c₀ ∈ 𝒰) (o : Loc θ Φ c₀ 𝒰 U) : ∃ Ψ : _ → ℂ, v783488.w733139 U Ψ ∧ ∀ f : w295602 n ℚ → w196953 D μ₀ → ℂ,
    (∀ χ ∈ s, w232148 D μ₀ Γ k χ (f χ)) → ∃ φ : _ → ℂ, (AnalyticOnNhd ℂ φ U.Ω ∧ (∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ v' = φ v) ∧
      ∃ C : ℝ, ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * ‖Ψ v‖) ∧ ∀ v ∈ U.Ω, ∀ μ F, w012146 D μ₀ μ F → Φ v = e.σ μ →
      (φ v = 0 ↔ ∑ χ ∈ s, f χ F = 0) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := w807418 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, w465394, hE⟩ := w238411 a (a.b.w860498 g r M _ w085098 w113447)
  obtain ⟨j, w271445, hj⟩ := b.full
  obtain ⟨F₁, η, f1, w512593, f2, w207706⟩ := w569409 w109143 fx im h₀ e
  have X : ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ B.X r := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' v202846 D μ₀ := fun v m => h.im.1.le ⟨v, (o.om.le m).1, rfl⟩
  choose! ν n1 w570428 using id w'
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v => ((∑ χ ∈ s, (η χ (ν v) : ℂ)) ^ q * w743629 σ (of (F₁ (ν v))) ^ k) ^ (E * j) *
    ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)), fun β xl => ?_, fun f hf => ?_⟩
  · obtain ⟨t1, t2, w823203, w748634⟩ := o.w892324 β xl
    obtain ⟨w291764, w736149⟩ := w207706 _ (fun u m => n1 _ (xl.2.1 m)) (t1.w336717 fun u m => by rw [w570428 _ (xl.2.1 m)])
      fun i j => w222813 (t2 i j) fun u _ m => by rw [w570428 _ (xl.2.1 m)]
    have w023526 := sum_mem fun χ (_ : χ ∈ s) => w736149 χ
    rw [Finset.sum_fn] at w023526
    exact w886627.1 (mul_mem (pow_mem (mul_mem (pow_mem w023526 q) (pow_mem (w071318 (a := fun u (x : _ × _) => F₁ (ν (β u)) x.1 x.2)
      (fun x => w291764 x.1 x.2) σ) k)) _) (mul_mem (pow_mem w823203 _) (pow_mem w748634 _)))
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, w012146 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * w743629 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (w228282.w779923 z.1, v337716 z.2)))) ^ q * w743629 σ (of (F₁ (l (w228282.w779923 z.1, v337716 z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  choose! t ht using fun χ m => f2 _ _ _ _ (hf χ m)
  refine ⟨fun v => ψ (Φ v) ^ (E * j) * ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)),
    ⟨fun v m => ((w300760 fx h₀ hf p (h.w464246 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')).pow _).mul
      (((((o.w464246 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul ((((o.w464246 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)),
    fun v m v' m' i => ?_, ((∑ χ ∈ s, |t χ|) ^ q) ^ (E * j), fun v m => ?_⟩, fun v m μ F u w => ?_⟩
  · obtain ⟨μ, m₁, e1⟩ := w' v m
    obtain ⟨μ', m₂, e2⟩ := w' v' m'
    obtain ⟨γ, u, z, z0, rfl⟩ := (gp.2.2 μ m₁ μ' m₂).1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : z = 0 := S.w967535 fun φ => (Submodule.mem_bot ℚ).1 (w581521.L.w395428.1 z0 φ)
    rw [w581521.L.w611040, add_zero, mul_one] at m₂ e2
    obtain ⟨β, u1, δ, w780697, w991243, u4⟩ := gp.2.1 γ u
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m₂)
    obtain ⟨v1, v2⟩ := v γ β δ (w228282.w822929 a.l u1) (((y.lv _ M).1 δ).1 w780697).1 w991243 u4 μ m₁ rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ w780697 _ (X μ m₁).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [← e1, ← e2, p _ _ (f1 _ m₂), p _ _ ((w399734 (gp.1.1 γ u) m₁).2 (f1 _ m₂))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m₂), ← v2, v1, show θ (v481252 β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact v008408 v0.1.2 v0.2 (hE β u1 _ (X μ m₁).1 _)
  · simp only [show ψ (Φ v) = _ from w570428 v m ▸ p _ _ (f1 _ (n1 v m)), ← ofReal_sum, norm_mul, norm_pow]
    rw [← mul_assoc (_ ^ (E * j)) (_ ^ (E * j)), ← mul_pow, ← mul_assoc (_ ^ q), ← mul_pow]
    gcongr
    rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun χ _ => w512593 χ _), Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => (ht χ u _ (n1 v m)).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun ψ _ => abs_nonneg (t ψ)) u)) (w512593 χ _))))
  · simp [show ψ (Φ v) = _ from w ▸ p μ F u, (d2 μ F u).1, (c' v m).1, (c' v m).2, q0.ne', w465394.ne', w271445.ne']
end w837530.w802580
