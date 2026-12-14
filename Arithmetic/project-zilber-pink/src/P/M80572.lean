import P.M66701
import P.M53372
import P.M16102
import P.M22530
import P.M83979

set_option autoImplicit false
noncomputable section
namespace w175273.w129794
open Matrix Complex w581521 Filter Topology w892357 w175273.L
open w810138 (w300491 w478944)
open w810138.F (w357546)
open w810138.w468798 (v017302)
open w228282 (co v708981 w833695 w982834)
open w228282.w468798 (w370598 w719675)
variable {n g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {D : w194980 n} {μ₀ : w295602 n ℂ} {𝔲 : w228282.Sub r}

theorem w238411 (a : w481439) {𝒯} (w841755 : w228282.w521616 g r M 𝒯) : ∃ E, 0 < E ∧ ∀ β ∈ w228282.w457624 g r M, ∀ T ∈ w982834 g r, ∀ k,
    co M (w810138.v089970 β.1 T) k ^ (2 * E) = (w810138.den β.1 T).det ^ E * co M T k ^ (2 * E) := by
  classical
  obtain ⟨e, e0, h⟩ := w841755.mono
  refine ⟨e * (Fintype.card (w810138.w529675 g M)).factorial, by positivity, fun β u T m k => ?_⟩
  obtain ⟨π, ζ, z, -, h⟩ := h β (w228282.w822929 a.l u)
  obtain ⟨s, s1, s2⟩ := h T m
  obtain ⟨t, -, t1⟩ := ((w841755.mem β).1 u).2 T m
  have i : ∀ j : ℕ, (t ^ e) ^ j * co M T (k.1, (π k.1 ^ j) k.2) ^ e = (s ^ e) ^ j * co M T k ^ e := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := congrArg (· ^ e) (s2 (k.1, (π k.1 ^ j) k.2))
      simp only [t1, Pi.smul_apply, smul_eq_mul, mul_pow, z, mul_one] at this
      rw [pow_succ' (π k.1), Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih]
      ring
  replace i := i (Fintype.card (w810138.w529675 g M)).factorial
  rw [← Fintype.card_perm, pow_card_eq_one, Fintype.card_perm] at i
  by_cases c : co M T k = 0
  · simp [t1, c, e0.ne', Nat.factorial_ne_zero]
  rw [t1, Pi.smul_apply, smul_eq_mul, mul_pow, pow_mul _ e, ← s1, mul_comm 2 (e * _), pow_mul t, pow_mul t,
    mul_right_cancel₀ (pow_ne_zero e c) i]
  ring
theorem w399734 {γ : w473129 n} (h : w323984 D μ₀ (γ.1.map Int.cast)) {μ F} (m : μ ∈ v202846 D μ₀) : γ.1.map Int.cast *ᵥ μ ∈ v202846 D μ₀ ∧
    (w012146 D μ₀ (γ.1.map Int.cast *ᵥ μ) F → w012146 D μ₀ μ ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :)) := by
  have e : v708981 (γ.1.map Int.cast) = γ.1.map Int.cast := Matrix.ext fun _ _ => ofReal_intCast _
  refine ⟨e ▸ S.w830728 h m, fun f => ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_transpose _
    (isUnit_det_of_right_inverse (w581521.L.w619373 γ).1))).trans f.2.2⟩⟩
  change _ * ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) = -((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, ← e, S.w410487.1 h.2.1, e, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem w900595 {N : ℕ} {T : Type} [TopologicalSpace T] {F : T → Fin n → Fin N → ℂ} {v : T} (c : ContinuousAt F v) (h : (of (F v)).rank = N) :
    ∀ᶠ w in 𝓝 v, (of (F w)).rank = N := by
  obtain ⟨l, e⟩ := (of (F v)).mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := (of (F v)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, h, Module.finrank_fin_fun] at this
    omega))
  replace e : LinearMap.toMatrix' l * of (F v) = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (of (F v)), ← LinearMap.toMatrix'_comp, toLin'_apply', e, LinearMap.toMatrix'_id]
  exact (((continuous_const.matrix_mul continuous_id).matrix_det.continuousAt.comp c).eventually_ne
    ((congrArg det e).trans_ne (by simp))).mono fun w i => le_antisymm (rank_le_width _)
      ((((rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit i))).trans (Fintype.card_fin N)).ge).trans (rank_mul_le_right _ _))

section
variable (fx : w935359) (h₀ : μ₀ ∈ w715738 D) {e : v200799 D μ₀ r B 𝔲} {Λ : Subgroup (w473129 n)} {k q : ℕ} {s : Finset (w295602 n ℚ)} {f : w295602 n ℚ → w196953 D μ₀ → ℂ}
  (hf : ∀ χ ∈ s, w232148 D μ₀ Λ k χ (f χ)) {σ} {ψ : B.P r → ℂ}
  (p : ∀ μ F, w012146 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * w743629 σ (of F) ^ k)
include fx h₀ hf p
theorem w300760 {ι : Type} [Fintype ι] {Φ : (ι → ℂ) → B.P r} {v} (h : AnalyticAt ℂ (fun v => v811181 (Φ v)) v)
    (w : ∀ᶠ v in 𝓝 v, Φ v ∈ e.σ '' v202846 D μ₀) : AnalyticAt ℂ (fun v => ψ (Φ v)) v := by
  obtain ⟨μ, m, e1⟩ := w.self_of_nhds
  obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
  let F := fun w i j => MvPolynomial.eval (v811181 (Φ w)) (L i j)
  have w464246 : AnalyticAt ℂ F v := analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => w228282.w468798.P.w239122 h _
  rw [e1] at f1
  have ev : {w | ∃ μ, e.σ μ = Φ w ∧ w012146 D μ₀ μ (F w)} ∈ 𝓝 v := (w.and (w900595 w464246.continuousAt f1.2.2)).mono
    fun w ⟨⟨μ, m, e1⟩, t⟩ => ⟨μ, e1, m, by have := f2 μ m; rwa [e1] at this, t⟩
  have a1 : ∀ χ ∈ s, AnalyticAt ℂ (fun w => f χ (F w)) v := fun χ t => analyticWithinAt_univ.1 ((((hf χ t).holo (F v) ⟨_, f1⟩).comp
    (w464246.analyticWithinAt (s := {w | ∃ μ, e.σ μ = Φ w ∧ w012146 D μ₀ μ (F w)})) fun w t => t.imp fun _ => And.right).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ev))
  have a2 : AnalyticAt ℂ (fun w => w743629 σ (of (F w))) v := w228282.w468798.P.w239122 (ξ := fun w (x : _ × _) => F w x.1 x.2)
    (analyticAt_pi_iff.2 fun x => w228282.w468798.P.w239122 h _) σ
  exact (((Finset.analyticAt_fun_sum s a1).fun_pow q).fun_mul (a2.fun_pow k)).congr
    (mem_of_superset ev fun w ⟨μ, e1, t⟩ => (p _ _ t).symm.trans (congrArg ψ e1))
theorem w960151 (w109143 : w781405) (im : w710694) {z : ℂ → B.P r} (hz : ∀ u ∈ v017302, z u ∈ e.σ '' v202846 D μ₀)
    (t1 : w829812 (ex v512875) fun u => (w228282.w779923 (z u).1, v337716 (z u).2)) (t2 : ∀ i j, (fun u => (Real.exp |(w833695 (z u).1 i j).im| : ℂ)) ∈ ex v512875) :
    (fun u => ψ (z u)) ∈ ex v512875 := by
  have m₀ : μ₀ ∈ v202846 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, w012146 D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! ν n1 w570428 using hz
  choose! A t a1 a2 a3 w560602 w531508 using fun u (m : u ∈ v017302) => (hi _ (n1 u m)).2
  obtain ⟨g1, g2, -⟩ := w109143 n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ v017302, ‖φ u‖ ≤ Real.exp (c * ‖t u‖)) → φ ∈ ex v512875 := fun c φ h => by
    refine w222813 (pow_mem ((ex v512875).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← w570428 u m]
    exact ((mul_le_mul (le_abs_self c) (w560602 u m) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have w838305 : w829812 (ex v512875) fun u => I • v337716 (t u) := .smul (.v361912 fun i => .v376620 (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t u‖)]))) I
  have w862646 : w829812 (ex v512875) fun u => (A u).map ofReal *ᵥ μ₀ := ((t1.v957874 l).v121055 w838305).w336717 fun u m => by
    rw [← w570428 u m, ← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 u m).symm
  replace w862646 : (fun u => (‖(A u).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex v512875 := w137573.2 fun i => w862646 (LinearMap.proj i)
  replace w862646 : (fun u => ((C' * (1 + ‖(A u).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex v512875 := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex v512875).smul_mem (pow_mem (add_mem (one_mem _) w862646) N) (C' : ℂ)
  have w023185 : w829812 (ex v512875) fun u => (A u)⁻¹.map ofReal := .v152324 fun i j => w359866 w862646 fun u _ m =>
    (norm_real ((A u)⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 u m) i j))
  have w330657 : w829812 (ex v512875) fun u => ad D.L ℂ (-(I • v337716 (t u))) := w838305.v957874 (w581521.L.w447472 D.L ℂ ∘ₗ (-LinearMap.id))
  obtain ⟨F', e', w291764⟩ : ∃ F' : ℂ → w196953 D μ₀, (∀ u, F' u = ((1 + ad D.L ℂ (-(I • v337716 (t u))))ᵀ * (((A u)⁻¹.map ofReal)ᵀ * of F) :)) ∧
      ∀ i j, (fun u => F' u i j) ∈ ex v512875 := ⟨_, fun _ => rfl, (((w829812.const 1).add w330657).v159054.mul (w023185.v159054.mul (.const (of F)))).w536605⟩
  have w252284 : (fun u => w743629 σ (of (F' u))) ∈ ex v512875 := w071318 (a := fun u (x : _ × _) => F' u x.1 x.2) (fun x => w291764 x.1 x.2) σ
  have w736149 : ∀ χ, (fun u => w228282.w221971 (v508012 ℂ χ ⬝ᵥ -(I • v337716 (t u)))) ∈ ex v512875 := fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖v508012 ℂ χ i‖) _ fun u _ => by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [v337716] using norm_le_pi_norm (t u) i) (norm_nonneg _)
  have w023526 : ∀ χ ∈ s, (fun u => f χ (F' u)) ∈ ex v512875 := fun χ c => by
    obtain ⟨c', b'⟩ := (hf χ c).bdd _ _ f1
    refine w222813 ((ex v512875).smul_mem (w736149 χ) (c' : ℂ)) fun u _ m => ?_
    rw [e', Pi.smul_apply, norm_smul, mul_comm]
    exact ((congrArg norm ((hf χ c).index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.v801397 (a2 u m)))) _ _ (w531508 u m _ f1).1)).trans
      (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left ((b' _ (g1 _ _ (a1 u m) (a1 u m)).2).trans
        ((le_abs_self _).trans_eq (norm_real _).symm)) (norm_nonneg _))
  refine w222813 (mul_mem (pow_mem (sum_mem w023526) q) (pow_mem w252284 k)) fun u _ m => ?_
  rw [← w570428 u m, p _ (F' u) (e' u ▸ (w531508 u m _ f1).2), Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]
end
theorem v008408 {A S d J c c' t : ℂ} {q k E j : ℕ} (d0 : d ≠ 0) (w847787 : J ≠ 0) (h : c' ^ (2 * E) = d ^ E * c ^ (2 * E)) :
    (A ^ q * (S * d * J ^ q) ^ k) ^ (E * j) * (c'⁻¹ ^ (2 * E * (k * j)) * (J ^ (j * 1) * t)⁻¹ ^ (q * k * E)) =
      (A ^ q * S ^ k) ^ (E * j) * (c⁻¹ ^ (2 * E * (k * j)) * t⁻¹ ^ (q * k * E)) := by
  rw [pow_mul c'⁻¹, pow_mul c⁻¹, inv_pow c', inv_pow c, h, mul_inv, mul_inv]
  generalize (c ^ (2 * E))⁻¹ = x, t⁻¹ = y
  simp only [mul_pow, inv_pow]
  field_simp
  ring
theorem v054334 (a : w481439) (w109143 : w781405) (w807418 : w277387) (fx : w935359) (im : w710694) (h₀ : μ₀ ∈ w715738 D) (e : v200799 D μ₀ r B 𝔲) {Γ Λ} (gp : e.v854328 M Γ) (le : Λ ≤ Γ)
    (lv : F.w249175) {w085098 w111452} (w841755 : w228282.w521616 g r M w085098) (b : B.D.Base M θ w111452) {k : ℕ} {s : Finset (w295602 n ℚ)} {f : w295602 n ℚ → w196953 D μ₀ → ℂ}
    (hf : ∀ χ ∈ s, w232148 D μ₀ Λ k χ (f χ)) (c₀ : w228282.w247873 g r M × κ) : ∃ φ : B.P r → ℂ,
    (∀ μ F, w012146 D μ₀ μ F → w228768 (co M) θ (e.σ μ) c₀ ≠ 0 → (φ (e.σ μ) = 0 ↔ ∑ χ ∈ s, f χ F = 0)) ∧
    (∃ q N i j σ, (∀ F (u : w427199 (w293545 D μ₀) ℂ), w743629 σ (F * u) = u.det ^ q * w743629 σ F) ∧ ∀ μ F, w012146 D μ₀ μ F → w743629 σ (of F) ≠ 0 ∧ φ (e.σ μ) =
      ((∑ χ ∈ s, f χ F) ^ q * w743629 σ (of F) ^ k) ^ (N : ℕ) * ((co M (e.σ μ).1 c₀.1)⁻¹ ^ (i : ℕ) * (θ (e.σ μ).2 c₀.2)⁻¹ ^ (j : ℕ))) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ v202846 D μ₀, φ (e.σ (γ.1.map Int.cast *ᵥ μ)) = φ (e.σ μ)) ∧ ∀ W G Φ π 𝒰 U, W ⊆ e.σ '' v202846 D μ₀ → w141995 M W G Φ π →
      c₀ ∈ 𝒰 → Loc θ Φ c₀ 𝒰 U → AnalyticOnNhd ℂ (fun v => φ (Φ v)) U.Ω ∧ v783488.w733139 U fun v => φ (Φ v) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := w807418 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, w465394, hE⟩ := w238411 a w841755
  obtain ⟨j, w271445, hj⟩ := b.full
  choose! F₁ f1 using fun μ m => show ∃ F, w012146 D μ₀ μ F from let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2; ⟨_, l⟩
  have X : ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, w012146 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * w743629 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (w228282.w779923 z.1, v337716 z.2)))) ^ q * w743629 σ (of (F₁ (l (w228282.w779923 z.1, v337716 z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  refine ⟨fun z => ψ z ^ (E * j) * ((co M z.1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ z.2 c₀.2)⁻¹ ^ (q * k * E)), fun μ F h c => ?_,
    ⟨q, _, _, _, σ, d1, fun μ F h => ⟨(d2 μ F h).1, by rw [← p μ F h]⟩⟩, fun γ u μ m => ?_, fun W G Φ π 𝒰 U w h c o => ?_⟩
  · simp [p μ F h, (d2 μ F h).1, left_ne_zero_of_mul c, right_ne_zero_of_mul c, q0.ne', w465394.ne', w271445.ne']
  · obtain ⟨β, u1, δ, w780697, w991243, u4⟩ := gp.2.1 γ (le u)
    have m' := (w399734 (F := 0) (gp.1.1 γ (le u)) m).1
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m')
    obtain ⟨v1, v2⟩ := v γ β δ (w228282.w822929 a.l u1) (((lv _ M).1 δ).1 w780697).1 w991243 u4 μ m rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ w780697 _ (X μ m).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [p _ _ (f1 _ m'), p _ _ ((w399734 (gp.1.1 γ (le u)) m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m'), ← v2, v1, show θ (v481252 β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact v008408 v0.1.2 v0.2 (hE β u1 _ (X μ m).1 _)
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' v202846 D μ₀ := fun v m => w (h.im.1.le ⟨v, (o.om.le m).1, rfl⟩)
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v m => (AnalyticAt.pow ?_ _).mul (((((o.w464246 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul
    ((((o.w464246 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)), fun β xl => ?_⟩
  · exact w300760 fx h₀ hf p (h.w464246 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')
  obtain ⟨t1, t2, w823203, w748634⟩ := o.w892324 β xl
  exact w886627.1 (mul_mem (pow_mem (w960151 fx h₀ hf p w109143 im (fun u m => w' _ (xl.2.1 m)) t1 t2) _) (mul_mem (pow_mem w823203 _) (pow_mem w748634 _)))

theorem w152722 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w478944 y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem w615675 {κ : Type} {x y z : κ → ℂ} (h : w478944 x y) (h' : w478944 y z) : w478944 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem w389604 (a : w481439) (y : w037870) (w965372 : w048350) (d : w262357) (t : w432984) (lc : w390167) (w097175 : w282578) (w914363 : w918180) (al : w809032) (w293545 : w390190) (w109143 : w781405)
    (w603763 : w594480) (w807418 : w277387) (fx : w935359) (im : w710694) : w772392 := fun g => w228282.w143928.mono (w228282.w143928.v873474 (w228282.w143928.v873474 (a.b.w043067 g) (w097175 g))
      (w228282.w143928.v873474 (w914363 g) (w228282.w143928.v873474 (al g) (w084031 a d w914363 al g)))) fun M M0 ⟨⟨⟨c, w085098, w113447⟩, w097175⟩, w914363, al, a0⟩ r 𝔲 𝒟 w654583 B κ _ θ w111452 b
        n D μ₀ e Γ h₀ gp W cl => by
  have w841755 := a.b.w860498 g r M c w085098 w113447
  obtain ⟨-, w097175⟩ := w097175 r 𝔲 𝒟 w654583 B κ θ w111452 b
  obtain ⟨⟨𝒯, w457948⟩, w914363, -⟩ := w914363 r 𝔲 𝒟 w654583 B κ θ w111452 b
  have top : v232593 D μ₀ ⊤ = v202846 D μ₀ := Set.ext fun μ => and_iff_left (w581521.L.w395428.2 fun _ => trivial)
  obtain ⟨ad, un, w784294⟩ := (w293545 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have w962180 : w496948 (e.w573261 ⊤) (e.σ μ₀) := ⟨ad.1.w831843 a.l, w581521.L.w115923 ad.2⟩
  obtain ⟨G, Φ, π, w656176⟩ := w281695 a y d t lc w965372.w367541 M0 w654583 w962180
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 w654583 B κ θ w111452 b _ _ w962180 (un le_top)).1
  have w743629 := (a0 r 𝔲 𝒟 w654583 B κ θ w111452 b _ _ w962180).1
  rw [w784294, top] at w656176 z₁ w743629
  have X := fun μ m => w656176.im.2 ⟨μ, m, rfl⟩
  have st := (((w603763 n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ v202846 D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ w059429 M {x} → w478944 (w228768 𝒟.θ θ x) (w228768 𝒟.θ θ z) := fun x m z m' i => (w097175 x m z m').2
    (w253176 (W' := v460018 _ x) (Set.singleton_subset_iff.2 ⟨w228282.w529582 _ m.1, w105584 m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ v202846 D μ₀, w478944 (w228768 𝒟.θ θ (e.σ μ)) (w228768 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((w097175 _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, w478944 (w228768 𝒟.θ θ (e.σ μ)) (w228768 𝒟.θ θ z)}
  have w042049 : ∀ z ∈ V, ∃ μ ∈ W, z ∈ w059429 M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (w228282.w858241 (s₁ k) j).2 ((z₁.le (w884074 ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (w615675 j (w152722 (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ w357546 (w228768 (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((w914363 ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨w401981 k, μ, i, w615675 j ((w097175 x m z (w401981 k)).2 (w884074 k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := w743629.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := w042049 z j
    (z₀.le (w253176 (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ w059429 M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F w768789 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s w768789
  obtain ⟨c₀, 𝒰, c0, w613781, un⟩ := w405995 a y w965372 M0 w113447 b w457948 (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π w656176 w743629
  obtain ⟨φ, g1, -, g2, w731638⟩ := v054334 a w109143 w807418 fx im h₀ e gp le_rfl y.lv w841755 b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ w370598 (B.X r) (w228768 (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := w656176.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := w656176.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := w656176.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.w967535 fun φ => (Submodule.mem_bot ℚ).1 (w581521.L.w395428.1 s0 φ)
    rw [← e1, ← e2, w581521.L.w611040, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' w613781
  obtain ⟨P, zc⟩ := o.w131620 ⟨v, m₁⟩
  obtain ⟨w731638, w969539⟩ := w731638 _ G Φ π 𝒰 U subset_rfl w656176 c0 o
  obtain ⟨U', -, u1, w780697, P', -, w991243⟩ := v783488.P.w279251 a.G.f.w575371 G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    w731638 (fun γ u v m => g2 v m _ (U.w050415 γ u v m).1 (U.w050415 γ u v m).2.symm) w969539
  rw [u1, w780697] at w991243
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 w991243 fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (w228282.w979088 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (w228282.w468798.w946970 _ _ (B.X r) (w228768 (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨w613781, by rw [← e1, ← show U.x v = w719675 _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((w228282.w858241 l (w369028 y w841755 b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := w042049 z j
    refine (w228282.w858241 l (w369028 y w841755 b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 w991243 _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F w768789))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end w175273.w129794
