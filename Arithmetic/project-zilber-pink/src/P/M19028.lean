import P.M59745

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)

theorem w443571 {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} {k : ℕ} (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k))
    (t a : ℂ) (x : κ → ℂ) : P.eval₂ (eval (t • x)) (t ^ k * a) = t ^ (P.natDegree * k) * P.eval₂ (eval x) a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 q))
  rw [w406886.w145791 (h m), e, Nat.add_sub_cancel_left]
  ring

section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
def v413950 : Ideal (w356276 (0 : Fin N → ℂ)) where
  carrier := {h | ∃ b : Fin m → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, h.1 z = ∑ i, b i z * l i z}
  zero_mem' := ⟨0, fun _ => analyticAt_const, .of_forall fun _ => by simp⟩
  add_mem' := fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', fun i => (p i).add (p' i), (q.and q').mono fun z e =>
    (congrArg₂ (· + ·) e.1 e.2).trans (by simp [add_mul, Finset.sum_add_distrib])⟩
  smul_mem' := fun a _ ⟨b, p, q⟩ => ⟨fun i => a.1 * b i, fun i => AnalyticAt.mul a.2 (p i), q.mono fun z e =>
    (congrArg (a.1 z * ·) e).trans (by simp [Finset.mul_sum, mul_assoc])⟩
theorem w128473 {f g : w356276 (0 : Fin N → ℂ)} (h : ∀ᶠ z in 𝓝 0, f.1 z = g.1 z) :
    Ideal.Quotient.mkₐ ℂ (v413950 l) f = Ideal.Quotient.mkₐ ℂ (v413950 l) g :=
  Ideal.Quotient.eq.2 ⟨0, fun _ => analyticAt_const, h.mono fun z e => (sub_eq_zero.2 e).trans (by simp)⟩
theorem w936885 {f : w356276 (0 : Fin N → ℂ)} (h : f.1 0 ≠ 0) : IsUnit (Ideal.Quotient.mkₐ ℂ (v413950 l) f) :=
  .of_mul_eq_one (Ideal.Quotient.mkₐ ℂ (v413950 l) ⟨f.1⁻¹, AnalyticAt.inv f.2 h⟩) ((map_mul _ _ _).symm.trans ((w128473 l (g := 1)
    (((AnalyticAt.continuousAt f.2).eventually_ne h).mono fun _ => mul_inv_cancel₀)).trans (map_one _)))
def v994369 (z : Fin N → ℂ) : w356276 (0 : Fin N → ℂ) →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ z).comp (w356276 0).val
theorem w759882 {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} (p : P.Monic) {u : κ → w356276 (0 : Fin N → ℂ)} {T : w356276 (0 : Fin N → ℂ)}
    {s : κ → ℂ} (hu : ∀ i, u i - algebraMap ℂ _ (s i) ∈ v413950 l) (t : T.1 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun i => (u i).1 z) (T.1 z) = 0) : IsNilpotent (Ideal.Quotient.mkₐ ℂ (v413950 l) T) := by
  obtain ⟨r, r1, r2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (p.map (eval s)).ne_zero 0
  rw [Polynomial.C_0, sub_zero] at r1 r2
  have e := w128473 l (f := P.eval₂ (aeval u).toRingHom T) (g := 0) (h.mono fun z q => (Polynomial.hom_eval₂ _ _ (v994369 z).toRingHom _).trans
    ((congrArg (P.eval₂ · _) (RingHom.ext (w191094 (v994369 z) u))).trans q))
  have e' := (Polynomial.hom_eval₂ P _ (Ideal.Quotient.mkₐ ℂ (v413950 l)).toRingHom T).symm.trans (e.trans (map_zero _))
  rw [show (Ideal.Quotient.mkₐ ℂ (v413950 l)).toRingHom.comp (aeval u).toRingHom = (algebraMap ℂ _).comp (eval s) from
    RingHom.ext fun Q => (w191094 (Ideal.Quotient.mkₐ ℂ (v413950 l)) u Q).trans ((congrArg (aeval · Q) (funext fun i =>
      Ideal.Quotient.eq.2 (hu i))).trans (w191094 (Algebra.ofId ℂ _) s Q).symm), ← Polynomial.eval₂_map, ← Polynomial.aeval_def, r1,
    map_mul, Polynomial.aeval_X_pow] at e'
  refine ⟨_, (IsUnit.mul_left_eq_zero ?_).1 e'⟩
  refine (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (v413950 l)) T r).symm ▸ w936885 l fun q => r2 (Polynomial.X_dvd_iff.2 ?_)
  rw [Polynomial.coeff_zero_eq_aeval_zero]
  exact (congrArg (Polynomial.aeval · r) t.symm).trans ((Polynomial.aeval_algHom_apply (v994369 0) T r).trans q)
theorem w161193 {F : Fin N → w356276 (0 : Fin N → ℂ)} {g : Matrix (Fin N) (Fin N) (w356276 (0 : Fin N → ℂ))}
    (n : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (v413950 l) (F j))) (h : ∀ j, ∀ᶠ z in 𝓝 0, (F j).1 z = ∑ i, z i * (g j i).1 z)
    (d : ∀ j i, fderiv ℂ (F j).1 0 (Pi.single i 1) = (1 : w427199 N ℂ) j i) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin N → ℂ) → ℂ,
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z := by
  let x : Fin N → w356276 (0 : Fin N → ℂ) := fun j => ⟨fun z => z j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt 0⟩
  have w586492 : (v994369 0).mapMatrix g = 1 := Matrix.ext fun j i => by
    rw [← d, (EventuallyEq.fderiv_eq (h j)).trans (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i 0).fun_mul
      (AnalyticAt.differentiableAt (g j i).2).hasFDerivAt).fderiv]
    simp [Pi.single_apply, v994369]
  have u := w936885 l (f := g.det) (((v994369 0).map_det g).trans_ne (by rw [w586492, det_one]; exact one_ne_zero))
  have : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (v413950 l) (x j)) := fun j => by
    refine (u.isNilpotent_unit_mul_of_commute_iff (.all _ _)).1 ?_
    rw [← map_mul, show g.det * x j = ∑ i, g.adjugate j i * (g *ᵥ x) i from
      congrFun ((smul_mulVec _ _ _).trans (congrArg _ (one_mulVec x))).symm j |>.trans
        (congrFun ((congrArg (· *ᵥ x) (adjugate_mul g).symm).trans (mulVec_mulVec _ _ _).symm) j), map_sum]
    refine isNilpotent_sum fun i _ => ?_
    rw [map_mul, ← w128473 l (f := F i) (g := (g *ᵥ x) i) ((h i).mono fun z e => e.trans
      ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (map_sum (v994369 z) (fun p => g i p * x p) _).symm))]
    exact (Commute.all _ _).isNilpotent_mul_left (n i)
  choose μ hμ using this
  obtain ⟨ν, hν⟩ := Finite.exists_le μ
  exact ⟨ν, fun j => Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (Ideal.Quotient.mkₐ ℂ (v413950 l)) (x j) ν).trans
    (pow_eq_zero_of_le (hν j) (hμ j)))⟩
end

variable {D : w063846} {M w : ℕ} {y : w295602 D.n ℝ} (c : w122178 D)
theorem w246104 (w925231 : w006228) {κ : Type} {s : w295602 D.n ℝ → κ → ℂ} (p : 0 < M) (d : 3 ∣ M) (h : ∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f s)
    (hy : y ∈ D.X) : s y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, b⟩ := w925231 D M p d
  obtain ⟨k, wt⟩ : ∃ k, v568754.w654877 D M θ k := b.full
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨P, p1, p2, w042049⟩ := h k _ (w233756 (w854350 wt i) w)
  refine (p1.map (eval 0)).ne_zero (Polynomial.funext fun a => ?_)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (a / θ y i ^ w) wt.1
  have := w443571 (fun m => (p2 m).1) t (θ y i ^ w) (s y)
  rw [show P.eval₂ (eval (s y)) (θ y i ^ w) = 0 from w042049 y hy, mul_zero, ht, z, smul_zero,
    div_mul_cancel₀ _ (pow_ne_zero w (show θ y i ≠ 0 from hi))] at this
  rw [Polynomial.eval_zero, Polynomial.eval_map]
  exact this
theorem w906098 (hc : Lie.w725101) (ce : Lie.w264051) (w097175 : v783488.v824674) (w925231 : w006228) (wz : w234091.w023450) (he : w177841) {m : ℕ} {s : w295602 D.n ℝ → Fin m → ℂ}
    (p : 0 < M) (d : 3 ∣ M) (w579066 : 0 < w) (o : ∀ i, D.w750543 (s · i)) (h : ∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f s) (hy : y ∈ D.X)
    {i₀ : Fin m} (n : s y i₀ ≠ 0) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin c.N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
      ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * w384715 y c (fun x => s y i₀ * s x i - s y i * s x i₀) z := by
  obtain ⟨r, θ, 𝒯, b⟩ := w925231 D M p d
  obtain ⟨k, wt⟩ : ∃ k, v568754.w654877 D M θ k := b.full
  obtain ⟨I, hI⟩ := (wz D M _ θ 𝒯 p d b c y hy).2
  obtain ⟨w802905, w538570, w179563, w413218⟩ := w961761 c hy
  have w464246 := fun f (a : D.w750543 f) => w846900 c w097175 hy (w719460 c a)
  have w702372 : ∀ f, w384715 y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (w644568 c hy).2
  obtain ⟨A, hA⟩ : ∃ A, A * (of fun i => w636601 c (fun x => θ x (I i)) y) = 1 := ⟨_, nonsing_inv_mul _ hI.isUnit⟩
  have w461042 := fun j => w400880 (θ := fun x i => θ x (I i)) (fun i => w854350 wt (I i)) A j
  have w042989 : ∀ j : Fin c.N, (A *ᵥ fun i => θ y (I i)) j.succ = 0 := fun j =>
    (congrFun₂ hA j.succ 0).trans (one_apply_ne j.succ_ne_zero)
  have : ∀ j : Fin c.N, ∃ g : Fin c.N → w356276 (0 : Fin c.N → ℂ), ∀ᶠ z in 𝓝 0,
      w384715 y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z = ∑ i, z i * (g i).1 z := fun j => by
    obtain ⟨a, C, e, q⟩ := (w461042 j.succ).1
    obtain ⟨g, g1, g2⟩ := he _ _ (e + 1) _ w802905 w538570 w179563 w413218 e.succ_pos (w886602 c hc ce hy a (C := |C|) fun x m => (q x m).trans
      (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (v207317 x) e.le_succ) (by positivity) (abs_nonneg C)))
    exact ⟨fun i => ⟨g i, w846900 c w097175 hy (g1 i).1⟩, (w802905.eventually_mem w413218).mono fun z m => by rw [g2 z m, w702372, w042989, zero_add]⟩
  choose g hg using this
  have s0 : ∀ᶠ z in 𝓝 0, w384715 y c (s · i₀) z ≠ 0 := (w464246 _ (o i₀)).continuousAt.eventually_ne ((w702372 _).trans_ne n)
  have w465623 := (w464246 _ (o i₀)).inv ((w702372 _).trans_ne n)
  let t : w356276 (0 : Fin c.N → ℂ) := s y i₀ • ⟨_, w465623⟩
  refine w161193 _ (F := fun j => ⟨_, w464246 _ (w461042 j.succ).1.1⟩) (g := of g) (fun j => ?_) hg fun j i => ?_
  · obtain ⟨P, p1, p2, w042049⟩ := h k _ (w233756 (w461042 j.succ) w)
    have := w759882 (fun i => w384715 y c fun x => s y i₀ * s x i - s y i * s x i₀) p1 (u := fun i => t * ⟨_, w464246 _ (o i)⟩)
      (T := t ^ k * ⟨_, w464246 _ (w461042 j.succ).1.1⟩ ^ w) (s := s y) (fun i => ⟨Pi.single i (w384715 y c (s · i₀))⁻¹, fun i' => by
        rcases eq_or_ne i' i with rfl | q
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne q]; exact analyticAt_const, s0.mono fun z q => by
        rw [Finset.sum_eq_single i (fun _ _ q => by rw [Pi.single_eq_of_ne q]; exact zero_mul _) (by simp), Pi.single_eq_same]
        change s y i₀ * (w384715 y c (s · i₀) z)⁻¹ * w384715 y c (s · i) z - s y i =
          (w384715 y c (s · i₀) z)⁻¹ * (s y i₀ * w384715 y c (s · i) z - s y i * w384715 y c (s · i₀) z)
        field_simp⟩) (mul_eq_zero_of_right _ ((pow_eq_zero_iff w579066.ne').2
          ((w702372 fun x => (A *ᵥ fun i => θ x (I i)) j.succ).trans (w042989 j))))
      ((w802905.eventually_mem w413218).mono fun z m => (w443571 (fun m => (p2 m).1) (t.1 z)
        (w384715 y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z ^ w) (s (c.pt (c.cd y + z)))).trans
        (mul_eq_zero_of_right _ (w042049 _ (c.bij.1 _ m).1)))
    rw [map_mul, map_pow, map_pow] at this
    exact ((((w936885 _ (f := t) (mul_ne_zero n (inv_ne_zero ((w702372 (s · i₀)).trans_ne n)))).pow k).isNilpotent_unit_mul_of_commute_iff
      (.all _ _)).1 this).of_pow
  · refine Eq.trans ?_ ((congrFun₂ hA j.succ i.succ).trans (by simp [one_apply]))
    have w506766 := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (w464246 _ (b.w499379 (I p)).1).differentiableAt.hasFDerivAt.const_mul (A j.succ p)
    refine (congrArg (fun l : _ →L[ℂ] ℂ => l (Pi.single i 1)) w506766.fderiv).trans ((ContinuousLinearMap.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (fun l : _ →L[ℂ] ℂ => A j.succ p * l (Pi.single i 1)) (w175668 c fun x => θ x (I p))

omit c in
theorem w324956 (ch : N.w722121) (w109143 : N.w781405) (hc : Lie.w725101) (ce : Lie.w264051) (fr : Lie.w846000) (lv : F.w249175) (cn : w731612) (w130284 : v783488.w832119) (w097175 : v783488.v824674)
    (w541791 : w383603) (w321856 : v715206.w546966) (w419095 : w777587) (wz : w234091.w023450) (he : w177841) (w925231 : w006228) (dg : w714418) (w302158 : w633249) : w078078 := fun n => by
  obtain ⟨c₁, -, H⟩ := w302158 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d w579066 fs h k hk y hy g w836701 => ?_⟩
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (w246104 w925231 p d h hy)
  obtain ⟨μ, hμ⟩ := w906098 c hc ce w097175 w925231 wz he p d w579066 (fun i => (fs i).1.1) h hy n0
  obtain ⟨w802905, w538570, w179563, w413218⟩ := w961761 c hy
  obtain ⟨G, g1, g2, w731638⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ w802905 w538570 w179563 w413218 (by positivity) (fun i => by
    have f : D.w387038 M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(w902096 D).sub_mem ((w902096 D).smul_mem (fs i).1 _)
      ((w902096 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := w609506 ch w109143 cn w541791 w321856 w419095 p d f
    exact w886602 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (v207317 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := w590036 c hy (v783488.w309628.w570589 c hc ce fr) g1
  have mG : w733344 y c G ∈ w902096 D := ⟨w090223 c g1.1, C, _, hC⟩
  have w327731 := (w846900 c w097175 hy g1.1).differentiableAt
  have w655906 := ((w846900 c w097175 hy (w719460 c w836701)).differentiableAt.fun_mul ((w327731.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => w384715 y c g z * (G z ^ 2)⁻¹) 0 = a at w655906
  have dA : Differentiable ℂ fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := w179563.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (w644568 c (x := x) (f := 0) m).1)
  have w636913 : w733344 y c (fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ w902096 D :=
    ⟨w090223 c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => w255142 c (y := y) (G := fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖w733344 y c (fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize w733344 y c (fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at w636913 hA hC'
  have w005041 := mul_mem (_root_.pow_mem mG 2) w636913
  obtain ⟨f1, f2, w207706⟩ := H D hn M ((v426578 D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d w005041.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : v426578 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, w810138.w478944 (s x) (s y) → ∀ γ ∈ D.w499190 M, v089970 γ x ≠ y → w733344 y c G (v089970 γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := w893910 (v783488.w851393.w206181 i) m
    refine w731638 _ (w644568 c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(w644568 c m').2, show s (v089970 γ x) j = _ from (fs j).2 γ i x m, show s (v089970 γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have w617143 : ∀ γ : D.w499190 M, γ ≠ 1 → w733344 y c G (v089970 γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (v456095 lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, w964983.v276258 D 1 k f x = f x := fun f x m => by
    rw [w964983.v276258, v834731, show v930430 D 1 = 1 from w533388, w827375 cn m, one_pow, div_one]
  have w702372 : ∀ f, w384715 y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (w644568 c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [w617143 γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← w702372 A, hA _ w413218, w733344, sub_self, map_zero, add_zero, w702372]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ v783488.w505966.v814383 c hc ce v
    have w942729 := fun γ : D.w499190 M => fun f m => ((w042690 cn w130284 lv D).2.2 γ k f (v783488.w851393.w206181 γ.2)).1 m
    have fd : ∀ f, D.w750543 f → v592540 D (c.B *ᵥ u) f y = fderiv ℂ (w384715 y c f) 0 u := fun f o => by rw [w193957 c o hy, w175668]
    have w309973 := fun f (o : D.w750543 f) => (w846900 c w097175 hy (w719460 c o)).differentiableAt.hasFDerivAt
    refine ((w207706 y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (w942729 γ _ w005041).1, (((w309973 _ (w736802 c (v783488.w851393.w206181 γ.2) mG).1).pow 2).fun_mul (w309973 _ (w942729 γ _ w636913).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (w384715 y c (w964983.v276258 D γ k (w733344 y c G ^ 2 * A))) _ 0).fderiv,
        w702372, w617143 γ q]
      simp
    rw [fd _ (w942729 1 _ w005041).1, fd _ w836701, ((w327731.hasFDerivAt.pow 2).fun_mul w655906 |>.congr_of_eventuallyEq
      ((w327731.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (w384715 y c g) _ 0).fderiv,
      ((w327731.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (w384715 y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((w802905.eventually_mem w413218).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (w255142 c m) (hA z m))) :
          HasFDerivAt (w384715 y c (w964983.v276258 D (1 : D.w499190 M) k (w733344 y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← w963817, inv_mul_cancel, v834731]⟩]

end w581521.w926680.J
