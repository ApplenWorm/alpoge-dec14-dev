import P.M68479
import P.M65389
import P.M78169
import P.M83225
import P.M24278
import P.M12715
import P.M92900
set_option autoImplicit false
noncomputable section
namespace w581521.H.w204819
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798 Kronecker w581521.v783488 w581521.v783488.w216463 w581521.L NormedSpace
open w581521.N.w019269 (w508730 w863079)
theorem w064944 {p : Type} [Fintype p] {W : Submodule ℝ (p → ℝ)} {M : Matrix p p ℝ} (h : ∀ w ∈ W, M *ᵥ w ∈ W) {u : ℝ → p → ℝ}
    (d : ∀ t, HasDerivAt u (M *ᵥ u t) t) (m : u 0 ∈ W) : u 1 ∈ W := by
  obtain ⟨π, p1, p2⟩ : ∃ π : (p → ℝ) →ₗ[ℝ] p → ℝ, (∀ w ∈ W, π w = 0) ∧ ∀ w, w - π w ∈ W := by
    obtain ⟨g, e⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    exact ⟨LinearMap.id - W.subtype ∘ₗ g, fun w m => sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e ⟨w, m⟩)).symm,
      fun w => by simp⟩
  have d' := fun t => (LinearMap.toContinuousLinearMap π).hasFDerivAt.comp_hasDerivAt t (d t)
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := 1)
    (K := ‖LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)‖) (fun t _ => (d' t).continuousAt.continuousWithinAt)
    (fun t _ => (d' t).hasDerivWithinAt) (p1 _ m) (fun t _ => by
      have := p1 _ (h _ (p2 (u t)))
      rw [mulVec_sub, map_sub, sub_eq_zero] at this
      exact (congrArg norm this).trans_le ((LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)).le_opNorm _)) 1
      (Set.right_mem_Icc.2 zero_le_one)
  simpa only [show π (u 1) = 0 from this, sub_zero] using p2 (u 1)
theorem w392221 {p q : Type} [Fintype p] [Fintype q] (A : Matrix p p ℝ) (B : Matrix q q ℝ) (v : p → ℝ) (w : q → ℝ) (z : p × q) :
    ((A ⊗ₖ B) *ᵥ fun y => v y.1 * w y.2) z = (A *ᵥ v) z.1 * (B *ᵥ w) z.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, kroneckerMap_apply, mul_mul_mul_comm]
section
variable {g : w207321} {n : ℕ} (R₀ : w027251 g (Fin n))
def w765278 (S : Submodule ℂ (w295602 n ℝ → ℂ)) : Prop := ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : w027251 g p)
  (v : w295602 n ℝ → p → ℝ), S ≤ Submodule.span ℂ (Set.range fun i x => (v x i : ℂ)) ∧ ∀ x i,
    (∀ γ, v (w283547 (R₀.ρ γ) *ᵥ x) i = (w283547 (R.ρ γ) *ᵥ v x) i) ∧ DifferentiableAt ℝ (v · i) x ∧
      ∀ w, fderiv ℝ (v · i) x (R₀.K w *ᵥ x) = (R.K w *ᵥ v x) i
variable {R₀}
theorem w765278.mul {S S'} (h : w765278 R₀ S) (h' : w765278 R₀ S') : w765278 R₀ (S * S') := by
  obtain ⟨p, _, _, R, v, a, b⟩ := h
  obtain ⟨q, _, _, R', v', a', b'⟩ := h'
  refine ⟨p × q, inferInstance, inferInstance, w190780 R R', fun x y => v x y.1 * v' x y.2, (mul_le_mul' a a').trans ?_,
    fun x i => ⟨fun γ => ?_, (b x _).2.1.mul (b' x _).2.1, fun w => ?_⟩⟩
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), funext fun x => ofReal_mul _ _⟩
  · rw [show w283547 ((w190780 R R').ρ γ) = _ from w269967 _ _, w392221, ← (b x _).1, ← (b' x _).1]
  · rw [show (w190780 R R').K w = _ + _ from rfl, add_mulVec, Pi.add_apply, w392221, w392221, one_mulVec, one_mulVec,
      fderiv_fun_mul (b x _).2.1 (b' x _).2.1, ← (b x _).2.2, ← (b' x _).2.2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
variable (R₀) in
def v784864 : Subalgebra ℂ (w295602 n ℝ → ℂ) where
  carrier := {F | ∃ S, w765278 R₀ S ∧ 1 ∈ S ∧ F ∈ S}
  mul_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : w295602 n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b',
    Submodule.mul_mem_mul c c'⟩
  add_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : w295602 n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b', by
    simpa only [mul_one, one_mul] using add_mem (Submodule.mul_mem_mul c b') (Submodule.mul_mem_mul b c')⟩
  algebraMap_mem' t := ⟨1, ⟨Unit, inferInstance, inferInstance, triv g Unit, fun _ _ => 1,
    Submodule.one_le.2 (Submodule.subset_span ⟨(), rfl⟩), fun x i => ⟨fun γ => by
      rw [show w283547 ((triv g Unit).ρ γ) = 1 from w548036, one_mulVec], differentiableAt_const _, fun w => by
        rw [show (triv g Unit).K w = 0 from rfl]; simp⟩⟩, Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem t⟩
theorem v929462 (u1 : w383021) (w780697 : w851666) {L : w148367 n} {y : w295602 n ℝ} (hy : y ∈ w715738 L) (a : ∀ γ, w954675 L (w283547 (R₀.ρ γ)))
    (b : ∀ w, ∃ z, R₀.K w = ad L ℝ z) : w863079 (v784864 R₀) v337716 := fun i => by
  obtain ⟨R, r1, r2⟩ : ∃ R : w027251 g (Fin n × Fin n), (∀ γ, w283547 (R.ρ γ) = w283547 (R₀.ρ γ) ⊗ₖ (w283547 (R₀.ρ γ⁻¹))ᵀ) ∧
      ∀ v, R.K v = R₀.K v ⊗ₖ (1 : w427199 n ℝ)ᵀ + (1 : w427199 n ℝ) ⊗ₖ (-R₀.K v)ᵀ :=
    ⟨w190780 R₀ (v757872 u1 w780697 R₀), fun γ => w269967 (R₀.ρ γ) (R₀.ρ γ⁻¹)ᵀ, fun v => by rw [transpose_one]; rfl⟩
  have t0 : ∀ z, (ad L ℝ z).trace = 0 := fun z => w755921 (by
    have u := (w084195 (R := ℝ) hy).isUnit
    have := congrArg (fun M => (M * (w825663 L ℝ)⁻¹).trace) (w003932 (L := L) z)
    simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
    rwa [trace_mul_cycle, nonsing_inv_mul _ u, one_mul] at this)
  have k : ∀ A : w427199 n ℝ, (fun x => ((A * (ad L ℝ x + 1)).trace : ℂ)) ∈ Submodule.span ℂ
      (Set.range fun (j : Fin n × Fin n) x => ((ad L ℝ x + 1) j.1 j.2 : ℂ)) := fun A => by
    convert sum_mem (t := Finset.univ) fun j _ => sum_mem (t := Finset.univ) fun l _ =>
      Submodule.smul_mem _ (A j l : ℂ) (Submodule.subset_span (Set.mem_range_self (l, j))) using 1
    funext x
    simp only [trace, diag, mul_apply, ofReal_sum, ofReal_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨_, ⟨_, inferInstance, inferInstance, R, fun x j => (ad L ℝ x + 1) j.1 j.2, le_rfl, fun x j => ?_⟩, ?_, ?_⟩
  · have d := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ j.1 j.2 ∘ₗ w447472 L ℝ)).hasFDerivAt (x := x) |>.add_const
      ((1 : w427199 n ℝ) j.1 j.2)
    refine ⟨fun γ => ?_, d.differentiableAt, fun w => (DFunLike.congr_fun d.fderiv _).trans ?_⟩
    · have e : w283547 (R₀.ρ γ) * w283547 (R₀.ρ γ⁻¹) = 1 := by rw [← w454314, ← map_mul, mul_inv_cancel, map_one, w548036]
      rw [r1, w417381, mul_add, add_mul, mul_one, e,            ← (a γ).w819044 e]
    · obtain ⟨z, e⟩ := b w
      rw [r2, add_mulVec, Pi.add_apply, w417381, w417381, ← Matrix.add_apply, e]
      exact congrFun (congrFun ((w343292 z x).trans (by noncomm_ring)) _) _
  · convert k ((n : ℝ)⁻¹ • 1) using 1
    funext x
    rw [smul_mul_assoc, one_mul, trace_smul, trace_add, t0, trace_one, Fintype.card_fin, zero_add, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.pos.ne')]
    rfl
  · convert k (ad L ℝ (Pi.single i 1 ᵥ* (w825663 L ℝ)⁻¹)) using 1
    funext x
    rw [mul_add, mul_one, trace_add, t0, add_zero, ← w891079, dotProduct_mulVec, vecMul_vecMul,
      nonsing_inv_mul _ (w084195 hy).isUnit, vecMul_one, single_one_dotProduct]
    rfl
theorem w084346 (key : w369628) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)}
    (hc : w925139 h S Γ) (hS : IsConnected S) {F} (hF : F ∈ v784864 R₀) {x} (z : ∀ γ ∈ Γ, F (w283547 (R₀.ρ γ) *ᵥ x) = 0) {A : w427199 n ℝ}
    (m : A ∈ Submodule.span ℝ {A | ∃ q ∈ S, ∃ q' ∈ S, A = R₀.K q.2.1 - R₀.K q'.2.1}) :
    ∀ γ ∈ Γ, F (w283547 (R₀.ρ γ) *ᵥ exp A *ᵥ x) = 0 := fun γ hγ => by
  obtain ⟨_, ⟨p, _, _, R, v, a, b⟩, -, hF⟩ := hF
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (a hF)
  obtain ⟨M, m1, w066881⟩ : ∃ M ∈ Submodule.span ℝ ((fun γ => w283547 (R.ρ γ)) '' Γ), ∀ x i,
      fderiv ℝ (v · i) x (A *ᵥ x) = (M *ᵥ v x) i := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨q, hq, q', hq', rfl⟩ := m
      exact ⟨_, w353047 key hc hS R hq hq', fun x i => by simp only [sub_mulVec, map_sub, (b x i).2.2, Pi.sub_apply]⟩
    | zero => exact ⟨0, zero_mem _, fun x i => by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨⟨M, a, b⟩, M', a', b'⟩ := And.intro p q
      exact ⟨_, add_mem a a', fun x i => by simp only [add_mulVec, map_add, b, b', Pi.add_apply]⟩
    | smul t _ _ p =>
      obtain ⟨M, a, b⟩ := p
      exact ⟨_, Submodule.smul_mem _ t a, fun x i => by simp only [smul_mulVec, map_smul, b, Pi.smul_apply]⟩
  let l : (p → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ c
  have e : ∀ γ x, (∑ i, c i • fun x => (v x i : ℂ)) (w283547 (R₀.ρ γ) *ᵥ x) = l (w283547 (R.ρ γ) *ᵥ v x) := fun γ x => by
    simp only [l, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, real_smul, mul_comm,
      fun i => (b x i).1]
  have w487940 : ∀ w, w ∈ ⨅ γ ∈ Γ, LinearMap.ker (l ∘ₗ (w283547 (R.ρ γ)).mulVecLin) ↔ ∀ γ ∈ Γ, l (w283547 (R.ρ γ) *ᵥ w) = 0 := fun w => by
    simp only [Submodule.mem_iInf]
    rfl
  have w396367 : ∀ t, HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ x) (A *ᵥ exp (t • A) *ᵥ x) t := fun t => by
    rw [mulVec_mulVec, (((Commute.refl A).smul_right t).exp_right).eq, ← mulVec_mulVec]
    exact hasDerivAt_pi.2 fun j => by simpa only [single_one_dotProduct] using w964983.G.w634777 A (Pi.single j 1) x t
  have := (w487940 _).1 (w064944 (M := M) (u := fun t => v (exp (t • A) *ᵥ x)) (fun w hw => Submodule.span_le
    (p := Submodule.comap ((mulVecBilin ℝ ℝ).flip w) _) |>.2 (by
      rintro _ ⟨δ, hδ, rfl⟩
      refine (w487940 _).2 fun γ hγ => Eq.trans (congrArg l ?_) ((w487940 _).1 hw _ (mul_mem hγ hδ))
      rw [map_mul, w454314]
      exact mulVec_mulVec _ _ _) m1) (fun t => hasDerivAt_pi.2 fun i =>
        ((b _ i).2.1.hasFDerivAt.comp_hasDerivAt t (w396367 t)).congr_deriv (w066881 _ i))
    ((w487940 _).2 fun γ hγ => by rw [← e, zero_smul, NormedSpace.exp_zero, one_mulVec, z γ hγ])) γ hγ
  rwa [one_smul, ← e] at this
end
variable {D : w063846}
theorem v952775 (ch : N.w722121) {𝓡 : Subalgebra ℂ (w295602 D.n ℝ → ℂ)} (h : w863079 𝓡 v337716) (P : MvPolynomial (Fin D.n) ℂ) :
    ∃ F ∈ 𝓡, ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0 ↔ F x = 0 := by
  have a : w508730 𝓡 D.pm := by
    have := w508730.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) fun i j => sub_mem (w508730.smul (𝓡.algebraMap_mem I) h.ad i j) (h.ad.mul h.ad i j)
    simp only [← sq] at this
    exact this
  have b : w087111 𝓡 fun x => D.pm x * D.pm D.y₀ + (1 - D.pm x) * (1 - D.pm D.y₀) := (a.mul (.const _)).add
    (w508730.mul (fun i j => sub_mem (w508730.const 1 i j) (a i j)) (.const _))
  suffices k : ∃ F ∈ 𝓡, ∃ G ∈ 𝓡, ∀ x ∈ D.X, G x ≠ 0 ∧ MvPolynomial.eval (D.co D.y₀ x) P * G x = F x from
    k.imp fun F ⟨m, _, _, k⟩ => ⟨m, fun x hx => by rw [← (k x hx).2, mul_eq_zero, or_iff_left (k x hx).1]⟩
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨_, 𝓡.algebraMap_mem c, 1, one_mem _, fun x _ => by simp⟩
  | add p q i j =>
    obtain ⟨⟨F, f, G, g, i⟩, F', f', G', g', j⟩ := And.intro i j
    exact ⟨_, add_mem (mul_mem f g') (mul_mem f' g), _, mul_mem g g', fun x m => ⟨mul_ne_zero (i x m).1 (j x m).1, by
      simp only [map_add, Pi.add_apply, Pi.mul_apply, ← (i x m).2, ← (j x m).2]
      ring⟩⟩
  | mul_X p k i =>
    obtain ⟨F, f, G, g, i⟩ := i
    refine ⟨_, mul_mem f (𝓡.smul_mem (w508730.v481252 b.v179057 (a.v481252 fun i => 𝓡.algebraMap_mem (v337716 D.y₀ i)) k) I), _, mul_mem g b.det,
      fun x m => ?_⟩
    have n := (((ch D).1 _ w851393.w347119).2 x m).2.2.1
    refine ⟨mul_ne_zero (i x m).1 n, ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, (i x m).2, w063846.co, Matrix.inv_def,
      Ring.inverse_eq_inv', smul_mulVec, smul_comm, Pi.smul_apply, smul_eq_mul, mul_comm _⁻¹]
    exact congrArg _ (inv_mul_cancel_right₀ n _)
theorem w233520 (w497427 : F.w973823) {U y x} (h : D.w496948 U y) (m : x ∈ D.v460018 U y) :
    ∃ z ∈ w398963 U, x = exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ y := by
  have h0 := w915505 h.1
  have k : ∀ y, D.w496948 U y → ∀ v ∈ w398963 U, w178655 D.L y *ᵥ v ∈ w398963 U := fun y h v m => by
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem m (Submodule.smul_mem _ _ (w922871 h.2.2 _ (w922871 h.2.2 _ m)))
  have h' := ((w497427 D U y h).1 x m).1
  obtain ⟨Y, p, rfl⟩ := w240050.w347935.w455305 h.1 m.1
  obtain ⟨c⟩ := w240553 (w396750 h0) (p.sym h0)
  obtain ⟨d⟩ := w240553 (w396750 h0) (c.sym (w240050.w347935.w221971 1))
  have e := w240050.w347935.w281695 h0 p c 1
  rw [one_smul] at e
  have := d.w006465 (U := w398963 U) (fun v m => by
    have := k _ h _ (k _ h' v m)
    rwa [mulVec_mulVec, e, ← mul_assoc, w310680 h0.1, one_mul] at this)
    ((fun a => a / (Real.exp a - 1)) ∘ fun t => Real.log t / -2) _ m.2
  rw [show w240050.w347935.v494659 D.L y Y - y = (c.F Real.exp - 1) *ᵥ y by rw [sub_mulVec, one_mulVec, ← (w623490 c).1]; rfl,
    mulVec_mulVec, c.ext' (M := _ * _) (N := ad D.L ℝ Y) fun a _ v w573381 => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, c.v987712 w573381, mulVec_sub, mulVec_smul, d.v987712 (c.v987712 w573381 _), w573381, smul_smul,
        ← sub_smul, Function.comp_apply, w240050.w347935.w221971, Real.log_exp, mul_one, mul_div_cancel_left₀ _ (by norm_num),
        ← sub_one_mul]
      obtain rfl | n := eq_or_ne a 0
      · simp
      · rw [mul_div_cancel₀ _ (sub_ne_zero.2 (mt (Real.exp_eq_one_iff a).1 n))]] at this
  exact ⟨_, this, by rw [w605519 Y, mulVec_neg, w769347 h.1 ((w925571 h0).2 p), neg_neg]; rfl⟩
end w581521.H.w204819
