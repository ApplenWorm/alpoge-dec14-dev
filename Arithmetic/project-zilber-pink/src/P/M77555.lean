import P.M88636
import P.M59902
import P.M39151
import P.M74168
import P.M28067

set_option autoImplicit false
noncomputable section
namespace w175273.G
open Matrix MvPolynomial Filter Topology Metric w581521 w175273.A
open Function (Injective ne_iff)
open w810138 (w300491 w613553 w073643)
open w810138.w468798 (w612121 w541248 sym w177209 w073487 w634623 w069117 w369767 w591428)
open w810138.F (v343061)
open w174642.w484517 (w964983)
open w581521.G (w130823 w300128)

def lo (G : ℕ) : Matrix (Fin G) (w613553 G) ℂ := fromCols 0 1
theorem w721811 {G : ℕ} (T : w300491 G) : lo G * w073643 T = 1 := by simp [lo, w073643, fromCols_mul_fromRows]
theorem w042562 {G : ℕ} {n : Type} (T : w300491 G) (A : Matrix (Fin G) n ℂ) : lo G * (w073643 T * A) = A := by
  rw [← Matrix.mul_assoc, w721811, Matrix.one_mul]

section
variable {G n : ℕ} (U : w369767 G (Fin n)) (f : w612121 G → Fin n)
def w510753 : Subalgebra ℂ (w541248 G → ℂ) where
  carrier := {φ | AnalyticOnNhd ℂ φ U.Ω ∧ (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (w177209 γ v) = φ v) ∧ w073487 U.Ω (fun v p => U.x v (f p)) φ}
  mul_mem' a b := ⟨a.1.mul b.1, fun γ c v h => congrArg₂ (· * ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((v783488.w544599 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).2⟩
  add_mem' a b := ⟨a.1.add b.1, fun γ c v h => congrArg₂ (· + ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((v783488.w544599 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).1⟩
  algebraMap_mem' c := ⟨analyticOnNhd_const, fun _ _ _ _ => rfl, show w073487 _ _ fun _ => c by simpa only [eval_C] using (v783488.w544599 _ _ U.Ω _).2.1 (C c)⟩
variable {U f} (cn : IsPreconnected U.Ω) {v₁ : w541248 G} (m1 : v₁ ∈ U.Ω) (ch : ∀ v ∈ U.Ω, Injective (fderiv ℂ (fun y p => U.x y (f p)) v))
include cn m1 ch
theorem w172097 (fl : w810138.w666576) {κ : Type} [Fintype κ] {ψ : w541248 G → κ → ℂ} {i : Fin n → κ} (e : ∀ v k, ψ v (i k) = U.x v k)
    (h : ∀ k, (ψ · k) ∈ w510753 U f) (z : κ → ℂ) (r : ∀ p, (∀ v ∈ U.Ω, eval (ψ v) p = 0) → eval z p = 0) : ∃ v ∈ U.Ω, ψ v = z := by
  obtain ⟨P, -, hP⟩ := w228282.w468798.P.w131620 fl v783488.w038181 v783488.w239128 G κ ⟨U.Γ, U.Ω, ψ, U.isOpen, U.w795163, fun γ c v m => ⟨(U.w050415 γ c v m).1,
    funext fun k => (h k).2.1 γ c v m⟩, fun v m => .pi fun k => (h k).1 v m, fun v m => ⟨i ∘ f, by simpa only [Function.comp, e] using ch v m⟩,
    fun K c => (U.proper _ (c.image (w258383 i).continuous)).imp fun _ a => ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, funext (e v)⟩⟩⟩
    (i ∘ f) cn ⟨v₁, m1, by simpa only [Function.comp, e] using ch _ m1⟩ fun k => by simpa only [Function.comp, e] using (h k).2.2
  exact hP.le fun p m => r p fun v a => hP.ge ⟨v, a, rfl⟩ p m
theorem w083519 (fl : w810138.w666576) (sp : w810138.F.w701412) (sep : w228282.w468798.v405171 U) (hx : ∀ k, (U.x · k) ∈ w510753 U f) : ∃ (k : ℕ) (ψ : w541248 G → Fin k → ℂ),
    (∀ i, (ψ · i) ∈ w510753 U f) ∧ ∀ φ ∈ w510753 U f, ∃ p, ∀ v ∈ U.Ω, φ v = eval (ψ v) p := by
  let res : (w541248 G → ℂ) →ₐ[ℂ] U.Ω → ℂ := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ _ y.1
  let R := (w510753 U f).map res
  let ev : U.Ω → R →ₐ[ℂ] ℂ := fun y => (Pi.evalAlgHom ℂ _ y).comp R.val
  have : Nonempty U.Ω := ⟨⟨_, m1⟩⟩
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, φ, a, rfl⟩ ⟨_, φ', b, rfl⟩ e
    refine or_iff_not_imp_left.2 fun n => Subtype.ext (funext fun y => ?_)
    obtain ⟨v, n⟩ := ne_iff.1 (mt Subtype.ext n)
    exact b.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero cn v.2 ((((a.1 v v.2).continuousAt.eventually_ne n).and
      (U.isOpen.mem_nhds v.2)).mono fun w u => (mul_eq_zero.1 (congrFun (congrArg Subtype.val e) ⟨w, u.2⟩)).resolve_left u.1) y.2⟩
  have := NoZeroDivisors.to_isDomain R
  obtain ⟨k, F, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (w113692 (ev := ev) (x := fun k => ⟨_, _, hx k, rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ z r
    obtain ⟨v, m, rfl⟩ := w172097 cn m1 ch fl (ψ := fun v o => Option.elim o (φ v) (U.x v)) (i := some) (fun _ _ => rfl)
      (fun o => o.rec a hx) z fun p h => r p (Subtype.ext (funext fun y => (comp_aeval_apply _ (ev y) p).trans
        ((congrArg (eval · p) (funext fun o => o.rec rfl fun _ => rfl)).trans (h y y.2))))
    exact ⟨⟨v, m⟩, fun o => o.rec rfl fun _ => rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ y y' e
    obtain ⟨γ, c, e⟩ := sep y y.2 y' y'.2 (funext e)
    exact (a.2.1 γ c y y.2).symm.trans (congrArg φ e.symm)) (by
    rintro ⟨_, φ, a, rfl⟩ ρ
    obtain ⟨K, w747348, w583709, w462446⟩ := U.proper _ (isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ)
    refine (w583709.exists_bound_of_continuousOn (a.1.mono w747348).continuousOn).imp fun b h y u => ?_
    obtain ⟨γ, c, e⟩ := w462446 y y.2 fun i _ => mem_closedBall_zero_iff.2 (u i)
    exact (congrArg norm (a.2.1 γ c y y.2)).ge.trans (h _ e)) sp)
  choose ψ a b using fun i => (F (X i)).2
  refine ⟨k, fun v i => ψ i v, a, fun φ h => (s ⟨_, φ, h, rfl⟩).imp fun p e v m => (congrArg (ev ⟨v, m⟩) e).symm.trans ?_⟩
  exact AlgHom.congr_fun (algHom_ext (f := (ev ⟨v, m⟩).comp F) (g := aeval fun i => ψ i v) fun i =>
    (congrFun (b i) ⟨v, m⟩).symm.trans (aeval_X (fun i => ψ i v) i).symm) p
theorem v249773 (j : w810138.w468798.w490032) : ∃ w946805 : w612121 G → w541248 G → w541248 G, (∀ v ∈ U.Ω, (∀ z, ∃ r : w612121 G → ℂ, z = ∑ k, r k • w946805 k v) ∧
    ∀ k, AnalyticAt ℂ (w946805 k) v ∧ fderiv ℂ (fun y p => U.x y (f p)) v (w946805 k v) = Pi.single k 1) ∧
    ∀ k, ∀ φ ∈ w510753 U f, (fun v => fderiv ℂ φ v (w946805 k v)) ∈ w510753 U f := by
  set ξ := fun y p => U.x y (f p)
  have w397484 : AnalyticOnNhd ℂ ξ U.Ω := fun v m => .pi fun p => analyticAt_pi_iff.1 (U.w464246 v m) _
  let J := fun v => LinearMap.toMatrix' (fderiv ℂ ξ v).toLinearMap
  have e : ∀ v w, J v *ᵥ w = fderiv ℂ ξ v w := fun v w => LinearMap.toMatrix'_mulVec _ _
  have d : ∀ v ∈ U.Ω, IsUnit (J v).det := fun v m => (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    (funext (e v) ▸ ch v m :))
  have a1 : ∀ v ∈ U.Ω, ∀ k, AnalyticAt ℂ (fun v => (J v)⁻¹ *ᵥ Pi.single k 1) v ∧ fderiv ℂ ξ v ((J v)⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1 :=
    fun v m k => ⟨.pi fun p => by
      simp only [mulVec_single_one]
      exact w964983.v308409 (f := J) (fun k p => analyticAt_pi_iff.1
        (((ContinuousLinearMap.apply ℂ (w541248 G) (Pi.single p 1 : w541248 G)).analyticAt _).comp (w397484 v m).fderiv) k) (d v m).ne_zero p k,
      by rw [← e, mulVec_mulVec, mul_nonsing_inv _ (d v m), one_mulVec]⟩
  refine ⟨fun k v => (J v)⁻¹ *ᵥ Pi.single k 1, fun v m => ⟨fun z => ⟨J v *ᵥ z, ?_⟩, a1 v m⟩, fun k φ h => ⟨fun v m =>
    ((ContinuousLinearMap.id ℂ (w541248 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1), fun γ c v m => ?_, ?_⟩⟩
  · simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (d v m), one_mulVec]
  · have m' := (U.w050415 γ c v m).1
    have i : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : w541248 G → E}, AnalyticAt ℂ F (w177209 γ v) →
        (∀ y ∈ U.Ω, F (w177209 γ y) = F y) → ∀ w, fderiv ℂ F (w177209 γ v) (fderiv ℂ (w177209 γ) v w) = fderiv ℂ F v w := fun a b w => by
      rw [← EventuallyEq.fderiv_eq (mem_of_superset (U.isOpen.mem_nhds m) b), fderiv_fun_comp v a.differentiableAt
        ((j G v).2 γ (U.w795163 γ c v m)).1.differentiableAt]
      rfl
    beta_reduce
    rw [← i (h.1 _ m') (h.2.1 γ c), ch _ m' ((i (w397484 _ m') (fun y u => congrArg (· ∘ f) (U.w050415 γ c y u).2) _).trans
      ((a1 v m k).2.trans (a1 _ m' k).2.symm))]
  · obtain ⟨ψ, w747348, w583709, w462446⟩ := v783488.w038181 _ ξ _ (w397484 _ m1) (ch _ m1)
    obtain ⟨r, w575353, w810668⟩ := Metric.eventually_nhds_iff_ball.1 ((w747348.eventually_analyticAt.and w462446).and
      (w747348.continuousAt.eventually (w583709.self_of_nhds.symm ▸ U.isOpen.mem_nhds m1 :)))
    have w623347 : AnalyticOnNhd ℂ (φ ∘ ψ) (ball (ξ v₁) r) := fun z u => (h.1 _ (w810668 z u).2).comp (w810668 z u).1.1
    refine (v783488.w418020.1 _ _ _ (Pi.single k 1) isOpen_ball w623347 (h.2.2.imp fun P p => ⟨p.1, fun z u =>
      (congrArg (w634623 P · (φ (ψ z))) (w810668 z u).1.2.symm).trans (p.2 _ (w810668 z u).2)⟩)).imp fun P p => ⟨p.1,
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun v m => w228282.w468798.P.w205458 (w397484 v m)
        (((ContinuousLinearMap.id ℂ (w541248 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1)) P) cn m1 ?_⟩
    filter_upwards [w583709.eventually_nhds, U.isOpen.mem_nhds m1, (w397484 _ m1).continuousAt.eventually (ball_mem_nhds _ w575353)] with y c1 c2 w915672
    refine (congrArg (w634623 P _) ?_).trans (p.2 _ w915672)
    rw [← EventuallyEq.fderiv_eq (f₁ := (φ ∘ ψ) ∘ ξ) (f := φ) (c1.mono fun _ u => congrArg φ u),
      fderiv_comp y (w623347 _ w915672).differentiableAt (w397484 y c2).differentiableAt]
    exact congrArg _ (a1 y c2 k).2
end

theorem w758666 (a : w481439) (j : w961230) {g r M L c₀} (Y : w228282.w468798.w122178 g r M L c₀) :
    w151962 Y.U.Ω (fun v => v343061 (w228282.co M) c₀ (sym v)) (fun v => w073643 (sym v) * lo (g + r)) (w073643 (0 : w300491 (g + r)) * lo (g + r)) 1 := by
  obtain ⟨w638097, w371007⟩ := Y.full.all
  have m1 := Y.C.sub Y.C.mem
  have ch := w638097 ▸ Y.C.w667821
  have hx : ∀ k, (Y.U.x · k) ∈ w510753 Y.U Y.C.f := fun k => ⟨fun v m => analyticAt_pi_iff.1 (Y.U.w464246 v m) k,
    fun γ c v m => congrFun (Y.U.w050415 γ c v m).2 k, w638097 ▸ Y.C.w846424 k⟩
  obtain ⟨k, ψ, a1, a2⟩ := w083519 Y.mu.conn m1 ch a.G.f.w575371 a.G.f.w067705 Y.mu.sep hx
  obtain ⟨w946805, w747348, w583709⟩ := v249773 Y.mu.conn m1 ch j.w345179
  have hψ : ∀ o, (fun v => Sum.elim (Y.U.x v) (ψ v) o) ∈ w510753 Y.U Y.C.f := fun o => o.rec hx a1
  choose p hp using fun k o => a2 _ (w583709 k _ (hψ o))
  choose w523663 hB using Y.full.w074208
  refine ⟨Y.U.isOpen, _, inferInstance, .inl ∘ Y.ι, fun v => Sum.elim (Y.U.x v) (ψ v), fun v => (Y.C.w517287 v)⁻¹, w946805,
    fun k o => rename .inr (p k o), fun k => of fun i l => -X (.inl (w523663 k i l)),
    w172097 Y.mu.conn m1 ch a.G.f.w575371 (i := .inl) (fun _ _ => rfl) hψ, fun v m => ?_⟩
  have d := (Y.C.ne v (w638097.ge m)).2
  have e1 : Y.C.w517287 v * w073643 (0 : w300491 (g + r)) = w073643 (sym v) * (Y.C.w517287 v).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (Y.C.w517287 v), Y.C.flag v m]
    simp [w073643, fromBlocks_mul_fromRows, fromRows_mul]
  have e2 : w073643 (0 : w300491 (g + r)) = (Y.C.w517287 v)⁻¹ * w073643 (sym v) * (Y.C.w517287 v).toBlocks₂₂ := by
    rw [Matrix.mul_assoc, ← e1, nonsing_inv_mul_cancel_left _ _ d.isUnit]
  have w694113 := mul_eq_one_comm.1 (((Matrix.mul_assoc _ _ _).trans (congrArg _ e2.symm)).trans (w721811 0))
  refine ⟨⟨funext (Y.rat v m).2, ?_, ?_, (one_mul _).trans (mul_one _).symm⟩, fun o => (hψ o).1 v m,
    (isUnit_nonsing_inv_det _ d.isUnit).ne_zero, w964983.v308409 (fun i l => Y.C.w681595 i l v m) d, (w747348 v m).1, fun k => ⟨((w747348 v m).2 k).1,
      fun o => (hp k o v m).trans (w300128 _ _ _).symm, fun i l => congrFun (congrFun
        ((v783488.w823538 ℂ _ _ Y.C.w517287 v _ (fun i l _ u => u ▸ Y.C.w681595 i l v m) d).1.trans ?_) i) l⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _⁻¹, ← Matrix.mul_assoc (lo (g + r)), ← Matrix.mul_assoc (w073643 (0 : w300491 (g + r))), e2, Matrix.mul_assoc _ _ (lo (g + r) * _), w694113, Matrix.mul_one]
  · rw [nonsing_inv_nonsing_inv _ d.isUnit, ← Matrix.mul_assoc (Y.C.w517287 v), e1, Matrix.mul_assoc _ (Y.C.w517287 v), ← Matrix.mul_assoc (Y.C.w517287 v), e1]
    simp only [Matrix.mul_assoc, w042562]
  · have c := Y.C.conn v (w638097.ge m) (w946805 k v)
    have c' := ((w747348 v m).2 k).2
    rw [fderiv_pi fun p => ((hx _).1 v m).differentiableAt] at c'
    simp only [w371007, Pi.one_apply, _root_.inv_one, one_smul, show ∀ p, fderiv ℂ (fun y => Y.U.x y (Y.C.f p)) v (w946805 k v) = _ from congrFun c',
      Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at c
    rw [c, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← neg_mul]
    exact congrArg (· * _) (Matrix.ext fun i l => by simp [hB k i l v m])

theorem w151962.v227210 {ι ι' κ κ' N N' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype N] [DecidableEq N] [Fintype N']
    [DecidableEq N'] {O O'} {y : (ι → ℂ) → κ → ℂ} {y' : (ι' → ℂ) → κ' → ℂ} {p p'} {π : Matrix N N ℂ} {π' : Matrix N' N' ℂ}
    (h : w151962 O y p π 1) (h' : w151962 O' y' p' π' 1) : w151962 {v : ι ⊕ ι' → ℂ | v ∘ .inl ∈ O ∧ v ∘ .inr ∈ O'}
      (fun v (k : κ × κ') => y (v ∘ .inl) k.1 * y' (v ∘ .inr) k.2) (fun v => fromBlocks (p (v ∘ .inl)) 0 0 (p' (v ∘ .inr)))
      (fromBlocks π 0 0 π') (fromBlocks 1 0 0 0) := by
  obtain ⟨o, σ, _, e, x, H, w946805, a, B, s, h⟩ := h
  obtain ⟨o', σ', _, e', x', H', w307633, a', B', s', h'⟩ := h'
  let P := MvPolynomial ((σ ⊕ σ') ⊕ κ × κ') ℂ
  let b : ι ⊕ ι' → σ ⊕ σ' → P := Sum.elim (fun k => Sum.elim (fun o => rename (.inl ∘ .inl) (a k o)) 0)
    fun k => Sum.elim 0 fun o => rename (.inl ∘ .inr) (a' k o)
  let w351761 := fun v : ι ⊕ ι' → ℂ => Sum.elim (Sum.elim (x (v ∘ .inl)) (x' (v ∘ .inr))) fun k : κ × κ' =>
    x (v ∘ .inl) (e k.1) * x' (v ∘ .inr) (e' k.2)
  let w689064 : ι ⊕ ι' → (ι ⊕ ι' → ℂ) → _ := Sum.elim (fun k v => Sum.elim (w946805 k (v ∘ .inl)) 0) fun k v => Sum.elim 0 (w307633 k (v ∘ .inr))
  refine ⟨(o.preimage (w258383 Sum.inl).continuous).inter (o'.preimage (w258383 Sum.inr).continuous), (σ ⊕ σ') ⊕ κ × κ', inferInstance, .inr,
    w351761, fun v => fromBlocks (H (v ∘ .inl)) 0 0 (H' (v ∘ .inr)), w689064,
    fun k => Sum.elim (b k) fun c => X (.inl (.inl (e c.1))) * b k (.inr (e' c.2)) + X (.inl (.inr (e' c.2))) * b k (.inl (e c.1)),
    Sum.elim (fun k => fromBlocks ((B k).map (rename (.inl ∘ .inl))) 0 0 0) fun k => fromBlocks 0 0 0 ((B' k).map (rename (.inl ∘ .inr))),
    fun z r => ?_, fun v m => ?_⟩
  · obtain ⟨v, m, c⟩ := s (z ∘ .inl ∘ .inl) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.1))
    obtain ⟨v', m', c'⟩ := s' (z ∘ .inl ∘ .inr) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.2))
    refine ⟨Sum.elim v v', ⟨m, m'⟩, funext ?_⟩
    rintro ((o | o) | k)
    exacts [congrFun c o, congrFun c' o, by
      have := r (X (.inl (.inl (e k.1))) * X (.inl (.inr (e' k.2))) - X (.inr k)) fun _ _ => by simp [w351761]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero] at this
      exact (congrArg₂ (· * ·) (congrFun c _) (congrFun c' _)).trans this]
  obtain ⟨⟨c1, c2, w915672, -⟩, w905775, w383179, w550517, w548892, w421463⟩ := h _ m.1
  obtain ⟨⟨d1, d2, d3, -⟩, w485701, w531433, w644158, w933416, w624631⟩ := h' _ m.2
  have r1 : ∀ f, eval (x (v ∘ .inl)) f = eval (w351761 v) (rename (.inl ∘ .inl) f) := fun f => by rw [eval_rename]; rfl
  have r2 : ∀ f, eval (x' (v ∘ .inr)) f = eval (w351761 v) (rename (.inl ∘ .inr) f) := fun f => by rw [eval_rename]; rfl
  have dt := (det_fromBlocks_zero₂₁ _ 0 _).trans_ne (mul_ne_zero w383179 w531433)
  refine ⟨⟨funext fun k => congrArg₂ (· * ·) (congrFun c1 _) (congrFun d1 _), by simp only [w687994, c2, d2],
    by simp only [w920520 dt, w687994, w915672, d3], by simp only [w687994, mul_one, one_mul, mul_zero, zero_mul]⟩, ?_, dt, ?_, fun z => ?_,
    fun k => ⟨k.rec (fun k => w188305 (w160093 _ (w421463 k).1) analyticAt_const) fun k => w188305 analyticAt_const (w160093 _ (w624631 k).1), ?_, ?_⟩⟩
  · rintro ((o | o) | k)
    exacts [w160093 _ (w905775 o), w160093 _ (w485701 o), (w160093 _ (w905775 _)).mul (w160093 _ (w485701 _))]
  · rintro (i | i) (l | l)
    exacts [w160093 _ (w550517 i l), analyticAt_const, analyticAt_const, w160093 _ (w644158 i l)]
  · obtain ⟨t, e1⟩ := w548892 (z ∘ .inl)
    obtain ⟨t', e2⟩ := w933416 (z ∘ .inr)
    refine ⟨Sum.elim t t', funext ?_⟩
    rintro (i | i)
    exacts [by simpa [w689064] using congrFun e1 i, by simpa [w689064] using congrFun e2 i]
  · have f : ∀ o, fderiv ℂ (fun v => w351761 v (.inl o)) v (w689064 k v) = eval (w351761 v) (b k o) := by
      rcases k with k | k <;> rintro (o | o)
      exacts [(w441414 _ (w905775 o) _).trans (((w421463 k).2.1 o).trans (r1 _)), (w441414 _ (w485701 o) _).trans ((map_zero _).trans (map_zero (eval _)).symm),
        (w441414 _ (w905775 o) _).trans ((map_zero _).trans (map_zero (eval _)).symm), (w441414 _ (w485701 o) _).trans (((w624631 k).2.1 o).trans (r2 _))]
    rintro (o | c)
    · exact f o
    simp only [Sum.elim_inr, map_add, map_mul, eval_X, ← f]
    exact congrArg (· (w689064 k v)) (fderiv_fun_mul (w160093 Sum.inl (w905775 (e c.1))).differentiableAt (w160093 Sum.inr (w485701 (e' c.2))).differentiableAt)
  · rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_map, Matrix.map_zero _ (map_zero (eval _)), w687994,
      zero_mul, Matrix.map_map, Function.comp_def (eval _), ← r1, ← r2] <;> rintro (i | i) (l | l)
    exacts [(w441414 _ (w550517 i l) _).trans ((w421463 k).2.2 i l), by simp, by simp, (w441414 _ (w644158 i l) _).trans (map_zero _),
      (w441414 _ (w550517 i l) _).trans (map_zero _), by simp, by simp, (w441414 _ (w644158 i l) _).trans ((w624631 k).2.2 i l)]
end w175273.G
