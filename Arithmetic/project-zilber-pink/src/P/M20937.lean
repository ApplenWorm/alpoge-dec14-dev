import P.M83225

set_option autoImplicit false
noncomputable section
namespace w581521.N.w939031
open Matrix Complex Filter Topology w581521.w063846 w174642.B w581521.N.w019269
variable {D : w063846} (a : D.w498032)

section
variable (R : Type) [CommRing R]
def w041377 : (Fin a.m → R) →ₗ[R] w295602 D.n R := Fintype.linearCombination R fun j i => (a.N j i : R)
variable {R}
theorem w911169 (z : Fin a.m → R) : w041377 a R z = ∑ j, z j • fun i => (a.N j i : R) := Fintype.linearCombination_apply _ _ _
theorem w069532 (y : w295602 D.n ℤ) : (ad D.L R fun i => y i) = (Int.castRingHom R).mapMatrix (ad D.L ℤ y) := by
  ext p q
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, smul_eq_mul, eq_intCast,
    Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem w341266 (z : Fin a.m → R) : ad D.L R (w041377 a R z) = ∑ j, z j • (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N j)) := by
  rw [w911169, w945512, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← w945512, w069532]
theorem v509967 (z : Fin a.m → R) : ad D.L R (w041377 a R z) ^ 3 = 0 := by
  simp only [pow_three', w341266, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
    fun i j k => (a.w067924 i j k).2, map_zero, smul_zero, Finset.sum_const_zero]
theorem w067924 (z z' : Fin a.m → R) : ad D.L R (w041377 a R z) *ᵥ w041377 a R z' = 0 := by
  have : ∀ i j, (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N i)) *ᵥ (fun k => (a.N j k : R)) = 0 := fun i j => funext fun k =>
    ((Int.castRingHom R).map_mulVec _ _ k).symm.trans (by rw [(a.w067924 i j i).1]; exact map_zero _)
  rw [w341266, w911169]
  simp only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, this, smul_zero, Finset.sum_const_zero]
end
theorem w345340 (z : Fin a.m → ℂ) : a.w366591 z = w041377 a ℂ z := (w911169 a z).symm

theorem v777704 {t : Fin a.m → ℝ} (e : w041377 a ℝ t = 0) : t = 0 := by
  have i0 : LinearIndependent ℤ fun j i => (a.N j i : ℚ) := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 a.ind x (funext fun i => Int.cast_injective (α := ℚ) (by simpa using congrFun h i))
  refine funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1 i0)) t (funext fun i => ?_))
  simpa [w911169] using congrFun e i

theorem w239223 {y : w295602 D.n ℝ} (h : y ∈ D.X) {s t : Fin a.m → ℝ}
    (e : ad D.L ℝ y *ᵥ w041377 a ℝ s = ad D.L ℝ y ^ 2 *ᵥ w041377 a ℝ t) : t = 0 := by
  refine v777704 a (by_contra fun n => ?_)
  have p := (w241452 h).2.dotProduct_mulVec_pos n
  have t0 : (ad D.L ℝ (w041377 a ℝ t) * ad D.L ℝ (w041377 a ℝ t)).trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left ⟨3, v509967 a t⟩)).eq_zero
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← e, mulVec_add, dotProduct_neg,
    dotProduct_add, w891079, t0, w605519 y, mulVec_smul, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (w650301 (L := D.L) (w041377 a ℝ s)),
    neg_mulVec, neg_neg, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, w067924] at p
  simp at p

theorem w884382 (A : w427199 D.n ℝ) (v : w295602 D.n ℝ) : A.map ofReal *ᵥ v337716 v = v337716 (A *ᵥ v) :=
  funext fun i => (ofRealHom.map_mulVec A v i).symm
theorem w051389 (z : Fin a.m → ℂ) : w041377 a ℂ z = v337716 (w041377 a ℝ fun j => (z j).re) + I • v337716 (w041377 a ℝ fun j => (z j).im) :=
  funext fun i => by
    simp only [w911169, v337716, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-(a.N j i : ℂ)) * re_add_im (z j)

theorem inj {y : w295602 D.n ℝ} (h : y ∈ D.X) {z : Fin a.m → ℂ} (e : D.pm y *ᵥ w041377 a ℂ z = 0) : z = 0 := by
  rw [pm, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec, w051389, w307075] at e
  simp only [mulVec_add, mulVec_smul, w884382, mulVec_mulVec, ← pow_two] at e
  have e1 := w239223 a h (s := fun j => (z j).re) (t := fun j => (z j).im) (funext fun i => by
    simpa [v337716] using congrArg im (congrFun e i))
  have e2 := w239223 a h (s := -fun j => (z j).im) (t := fun j => (z j).re) (funext fun i => by
    rw [map_neg, mulVec_neg]
    simpa [v337716] using congrArg re (congrFun e i))
  exact funext fun j => Complex.ext (congrFun e2 j) (congrFun e1 j)

theorem v774571 {x : w295602 D.n ℝ} (h : x ∈ D.X) : ∃ (k : ℕ) (ξ : Fin k → w295602 D.n ℂ) (l : w295602 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)),
    (∀ i, D.pm x *ᵥ ξ i = ξ i) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ w041377 a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l {w | D.pm x *ᵥ w = w} := by
  have s : D.pm x * D.pm x = D.pm x := w638569 (w778835 h)
  let f := (D.pm x).mulVecLin ∘ₗ w041377 a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let W' := W ⊓ LinearMap.eqLocus (D.pm x).mulVecLin LinearMap.id
  let b := Module.finBasis ℂ W'
  let T := f.coprod (W'.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ w041377 a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e')))
  have w592866 : ∀ w, D.pm x *ᵥ w = w → ∃ p, T p = w := fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    rw [mulVec_add, show D.pm x *ᵥ f z = f z from (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) s)] at e
    exact ⟨(z, b.equivFun ⟨w', m, add_left_cancel e⟩), congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  refine ⟨_, fun i => (b i).1, l, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p, fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := w592866 w m
  obtain ⟨p', rfl⟩ := w592866 w' m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

variable {k : ℕ} (ξ : Fin k → w295602 D.n ℂ)
def G (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : w427199 D.n ℂ := D.e2 (a.w366591 p.1) * D.e2 (∑ i, p.2 i • ξ i)
theorem w109252 : D.e2 0 = 1 := by rw [e2, w945512, map_zero]; simp
theorem w006941 : G a ξ 0 = 1 := by simp [G, w498032.w366591, w109252]
theorem w991520 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {p : X → (Fin a.m → ℂ) × (Fin k → ℂ)} (h : w863079 𝓡 fun x => (p x).1)
    (h' : w863079 𝓡 fun x => (p x).2) : w508730 𝓡 fun x => G a ξ (p x) := (h.v714144 _).e2.mul (h'.v714144 _).e2
theorem w168052 (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : AnalyticAt ℂ (F := w523590 D.n) (G a ξ) p :=
  (w991520 a ξ (w402188.2 analyticAt_fst) (w402188.2 analyticAt_snd)).w464246
theorem w016149 : Tendsto (G a ξ) (𝓝 0) (𝓝 1) := by
  rw [← w006941 a ξ]
  exact (w168052 a ξ 0).continuousAt
variable {ξ}
theorem w002695 {x : w295602 D.n ℝ} (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (u : Fin k → ℂ) : D.pm x *ᵥ ∑ i, u i • ξ i = ∑ i, u i • ξ i := by
  simp only [mulVec_sum, mulVec_smul, hξ]
theorem w203867 (w109143 : w781405) (z : Fin a.m → ℂ) : v298013 D (D.e2 (a.w366591 z)) := (w109143 D).1 _ (w345340 a z ▸ v509967 a z)
theorem w667625 (w109143 : w781405) {x : w295602 D.n ℝ} (h : x ∈ D.X) (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    v298013 D (G a ξ p) := w165106 (w203867 a w109143 _) ((w109143 D).1 _ (((w109143 D).2.2 x h).2.1 _ (w002695 hξ _)))
theorem w373055 (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    fderiv ℂ (F := w523590 D.n) (G a ξ) 0 p = ad D.L ℂ (w041377 a ℂ p.1 + ∑ i, p.2 i • ξ i) := by
  have e : ∀ (t : ℂ) Z, D.e2 (t • Z) = 1 + t • (ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2) := fun t Z => by
    rw [e2, w945512, map_smul, ← w945512, _root_.smul_pow]
    module
  have i : (fun t : ℂ => t) ∈ w356276 (0 : ℂ) := analyticAt_id
  have n : ∀ Z, w508730 (w356276 (0 : ℂ)) fun t => ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2 := fun Z =>
    (w508730.const _).add (w508730.smul i (w508730.const _))
  refine (v460242 (F := w523590 D.n) (c := (1 : w427199 D.n ℂ)) (w168052 a ξ 0).differentiableAt (((n (w041377 a ℂ p.1)).add (n (∑ i, p.2 i • ξ i))).add
    (w508730.smul i ((n (w041377 a ℂ p.1)).mul (n (∑ i, p.2 i • ξ i))))).w464246.differentiableAt fun t => ?_).trans ?_
  · have : ∀ A B : w427199 D.n ℂ, (1 + t • A) * (1 + t • B) = 1 + t • (A + B + t • (A * B)) := fun A B => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine Eq.trans ?_ (this _ _)
    rw [zero_add, ← e, ← e, G, w345340, Prod.smul_fst, map_smul, Finset.smul_sum]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_assoc]
    rfl
  · rw [w945512 (_ + _), map_add]
    simp only [zero_smul, add_zero]
    rfl

theorem slice : w308198 := fun ch w109143 w059429 D a x₀ h => by
  obtain ⟨k, ξ, l, hξ, hl, w281353⟩ := v774571 a h
  obtain ⟨Φ, w079063, w976041, w322887⟩ := w059429 D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (w109143 D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, w165337 D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((w016149 a ξ).eventually (w322887 _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (w667625 a w109143 h hξ p)
      ⟨y, e'⟩
  rw [← w006941 a ξ] at w079063 w976041
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (w079063.hasStrictFDerivAt.comp 0 (w168052 a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := w523590 D.n) (G a ξ) 0 p)) = p
    rw [w373055, w976041 _ rfl, mulVec_add, w002695 hξ, hl]
  refine ⟨k, ξ, hξ, fun O hO => ?_, _, ev.and S.eventually_left_inverse, fun p ⟨⟨y, t, e⟩, i⟩ p' ⟨⟨y', t', e'⟩, i'⟩ x u u' => ?_⟩
  · obtain ⟨y, t, e⟩ := ev.self_of_nhds
    rw [w006941] at t
    rw [(c _ _ w069774 (w005828 h)).1 y t] at e
    have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
    rw [S.map_nhds_eq_of_equiv, ← e] at m
    filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt (c1 x₀ h)) m,
      self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
    have := w281353 (c2 y t.1).1 (c2 x hx).1 ((congrArg l e).trans f)
    exact ⟨p, o, (c _ _ ((w109143 D).1 _ (n _ (c2 x hx).1)) (c2 x hx).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩
  · rw [← i, ← i', ← e, ← e', ← (c _ _ (w667625 a w109143 h hξ p) t).1 x u, ← (c _ _ (w667625 a w109143 h hξ p') t').1 x u']

end w581521.N.w939031
