import P.M83205
import P.M99828
import P.M12677

namespace w595962

open w242173.K w217432 v790910 w239205.T w123946 w357067 w357067.w664428 Matrix Filter Topology w439130.w611278 AlgebraicGeometry MvPolynomial

open w123946.v838904 in
theorem w410991 {F : Type} [Field F] {A : w864268 F} {σ : F →+* ℂ} {g : ℕ} {U O : A.toOver.left.Opens}
    {t : Fin g → Γ(A.toOver.left, U)} {u : (Fin g → ℂ) →+ A.v566686 σ} (hu : w864268.w420814 t u)
    (hO : (O : Set A.toOver.left).Nonempty) (z : Fin g → ℂ) : ∃ᶠ w in 𝓝 z, ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ O} :=
    isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, w247127, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.toOver.left) (U := ⊤)
      (x := (Additive.toMul (u x)).left (default : Spec (.of ℂ))) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.w357069 W 0).1 x (v171196.2 w247127)
    obtain ⟨y, w223984, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v w573381 c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, v171196.1 c⟩ (v171196.1 (hε w573381))
    refine (w584159 (hε w573381) s).1 (v171196.2 s2) ((w188292.w513605 Metric.isOpen_ball
      ((hu.w357069 W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected w223984 ?_ w573381)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds w223984] with w a b
    exact by_contra fun e => a fun q hq => s1 ((w584159 (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := v896483 σ A.toOver Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surjective (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (v171196.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem w151247 : w605719 := by
  intro F _ A σ U t u N M hM x hN W ⟨v⟩ V o ⟨z, m⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  obtain ⟨w, p, q⟩ := ((w410991 x ⟨v.1, v.2⟩ (T z)).and_eventually ((o.preimage T.symm.continuous).mem_nhds
    (by rw [Set.mem_preimage, T.symm_apply_apply]; exact m))).exists
  rw [← T.apply_symm_apply w] at p
  exact ⟨T.symm w, q, p⟩

def w815199 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField F]
      (A : w864268 F) (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.v566686 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), w137641 Ω →
      A.w852396 t u N Ω →
    ∀ (f : A.v777681) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (w935068 A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.w754741 (A.w679184 u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => w304546 M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => w304546 M Ω z c) P / eval (fun c => w304546 M Ω z c) Q

theorem w609030 (e : w340002 →+* ℂ) {ι : Type} {y : ι → ℂ} {i : ι} (hi : y i ≠ 0) {x : ℂ}
    (h : ∀ τ : RingAut ℂ, (∀ a, τ (e a) = e a) → (∀ c, τ (y c / y i) = y c / y i) → τ x = x) :
    ∃ (P Q : MvPolynomial ι w340002) (d : ℕ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ eval₂Hom e y Q ≠ 0 ∧
      x * eval₂Hom e y Q = eval₂Hom e y P := by
  have m : x ∈ Subfield.closure (Set.range e ∪ Set.range (y · / y i)) := by
    simpa only [one_pow, pow_one, exists_const] using w242173.K.w985020 1 _ (x := x) fun τ hτ => h τ
      (fun a => hτ _ (Subfield.subset_closure (.inl ⟨a, rfl⟩))) fun c => hτ _ (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  clear h
  have const (a) : ∃ (P Q : MvPolynomial ι w340002) (d : ℕ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ eval₂Hom e y Q ≠ 0 ∧
      e a * eval₂Hom e y Q = eval₂Hom e y P :=
    ⟨C a, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  induction m using Subfield.closure_induction with
  | mem _ m =>
    rcases m with ⟨a, rfl⟩ | ⟨c, rfl⟩
    exacts [const a, ⟨X c, X i, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa, by simp [hi]⟩]
  | one => exact e.map_one ▸ const 1
  | add _ _ _ _ a b =>
    obtain ⟨P, Q, _, p, q, n, k⟩ := a
    obtain ⟨P', Q', _, p', q', n', k'⟩ := b
    exact ⟨_, _, _, (p.mul q').add (q.mul p'), q.mul q', by rw [map_mul]; exact mul_ne_zero n n', by
      simp only [map_add, map_mul, ← k, ← k']
      ring⟩
  | neg _ _ a =>
    obtain ⟨P, Q, _, p, q, n, k⟩ := a
    exact ⟨_, _, _, p.neg, q, n, by rw [map_neg, neg_mul, k]⟩
  | inv x _ a =>
    obtain ⟨P, Q, _, p, q, n, k⟩ := a
    rcases eq_or_ne x 0 with rfl | o
    exacts [by rw [_root_.inv_zero, ← e.map_zero]; simpa using const 0,
      ⟨_, _, _, q, p, k ▸ mul_ne_zero o n, by rw [← k, inv_mul_cancel_left₀ o]⟩]
  | mul _ _ _ _ a b =>
    obtain ⟨P, Q, _, p, q, n, k⟩ := a
    obtain ⟨P', Q', _, p', q', n', k'⟩ := b
    exact ⟨_, _, _, p.mul p', q.mul q', by rw [map_mul]; exact mul_ne_zero n n', by
      rw [map_mul, map_mul, mul_mul_mul_comm, k, k']⟩

theorem w853613 {K : w870640} [NumberField K] {B : w589644 K} {e : w340002 →+* ℂ} {g M : ℕ} {Ω} {j : V (Fin g) →+ w632472 B e}
    (tr : w062698 B Ω j) (principal : ∀ l, j (w502884 l) = 0) (hM : M ≠ 0) (w376869 : 8 ∣ M) {b z} (hb : w443008 Ω b = (M : ℂ)⁻¹ • z)
    {τ : RingAut ℂ} (h₁ : ∀ a, τ (e a) = e a) {i} (n₀ : w304546 M Ω z i ≠ 0)
    (h₂ : ∀ c, τ (w304546 M Ω z c / w304546 M Ω z i) = w304546 M Ω z c / w304546 M Ω z i) :
    w391106 B (fun z _ => h₁ z) (j b) = j b := by
  have s := tr.sg
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨phase, k⟩ := w358078 (hσ := fun z _ => h₁ z) tr principal hM w376869
    (by simpa [hε] using h₁ (ε (1 / 8))) fun Q o =>
      w866251 h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  obtain ⟨b', hb'⟩ := tr.w069986 (w391106 B (fun z _ => h₁ z) (j b))
  obtain ⟨d, hd⟩ := k b b' hb'.symm
  obtain ⟨κ, w568087, hκ⟩ := w637125 (M := M) s ((M : ℝ) • b)
  have v (c) : w304546 M Ω z c = κ * w855666 c * v821038 M Ω b c := by
    rw [w242173.K.v821038, ← w791820 s, ← hκ, w371225, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
  simp only [v, s.w176660, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_div_mul_left _ _ w568087,
    mul_left_comm (w855666 _) (ex _), mul_div_mul_left _ _ (w561525.w714227 _), map_div₀, map_mul, phase, congrFun hd,
    mul_ne_zero_iff] at h₂ n₀
  obtain ⟨l, hl⟩ := ((w037338 s (even_iff_two_dvd.2 (.trans (by decide) w376869)) hM).4 (w443008 Ω b)
    (w443008 Ω b')).1 ⟨_, funext fun c => mul_left_cancel₀ (show w855666 c ≠ 0 from w561525.w714227 _) (by
      rw [(div_eq_iff (mul_ne_zero n₀.2.2.1 n₀.2.2.2)).1 (h₂ c).symm, div_mul_eq_mul_div, mul_div_assoc, mul_assoc,
        mul_right_comm d]
      rfl)⟩
  rw [← hb', ← add_zero (j b'), ← principal (l ∘ .inl, l ∘ .inr), ← map_add]
  refine congrArg j (P.injective ?_)
  rw [map_add, hP, w996971, show (fromCols Ω 1 *ᵥ fun j => (l j : ℂ)) = _ from hl, add_sub_cancel]

open CategoryTheory in
theorem w055640 : w815199 := by
  intro M hM w376869 K _ A σ Ω U t u N s ⟨x, hN, ker⟩ f V₀ o m
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨W, w, r, rfl⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have dense := w151247 K A _ U t u N M hM x hN W ⟨⟨_, w⟩⟩
  let B : w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : w236420 (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : w421579 Ω := s
  obtain ⟨P, hP⟩ := s.w867373
  let j : V (Fin A.dim) →+ w632472 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ w443008 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (w502884 l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, w996971 Ω (Sum.elim l.1 l.2)⟩)
  have tr : w062698 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← w996971, ← hP] at q
    exact w118873.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (w118873.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := w971154 s (w450659 hM)
  have diff := w093723 (M := M) s
  have meet {q : (Fin A.dim → ℂ) → ℂ} (d : Differentiable ℂ q) (n : q ≠ 0) {V} (o : IsOpen V) (m : V.Nonempty) :
      IsOpen (V ∩ {z | q z ≠ 0}) ∧ (V ∩ {z | q z ≠ 0}).Nonempty :=
    ⟨o.inter (isOpen_ne_fun d.continuous continuous_const), by_contra fun k => n
      ((w188292.w513605 isOpen_univ d.differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m.some_mem) fun z a => by_contra fun b => k ⟨z, a, b⟩))⟩
  have poly (Q : MvPolynomial _ w340002) : Differentiable ℂ fun z => eval₂Hom e (w304546 M Ω z) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => simpa only [map_add] using a.fun_add b
    | mul_X _ c a => simpa only [map_mul, eval₂Hom_X'] using a.fun_mul (diff c)
  obtain ⟨hD, D₀⟩ := meet (diff _) ne (o.inter ((x.w499379 W r).1.preimage T.continuous)) (dense V₀ o m)
  set D := V₀ ∩ _ ∩ _
  let h (z) := ev (w300491.v207258 (A := B) (u (T z))) W r
  have hh : ContinuousOn h D := (x.w499379 W r).2.continuousOn.comp T.continuous.continuousOn fun _ k => k.1.2
  have := w610023
  have : Countable (MvPolynomial (w935068 A.dim M) w340002) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨z₀, d, m⟩ := (dense_iUnion_interior_of_closed (f := fun κ : {κ : MvPolynomial _ w340002 × MvPolynomial _ w340002 //
      (∃ d, κ.1.IsHomogeneous d ∧ κ.2.IsHomogeneous d) ∧ (fun z => eval₂Hom e (w304546 M Ω z) κ.2) ≠ 0} =>
    {z | z ∈ D → h z * eval₂Hom e (w304546 M Ω z) κ.1.2 - eval₂Hom e (w304546 M Ω z) κ.1.1 = 0})
    (fun κ => by
      rw [← isOpen_compl_iff]
      convert ((hh.mul (poly κ.1.2).continuous.continuousOn).sub
        (poly κ.1.1).continuous.continuousOn).isOpen_inter_preimage hD (isOpen_compl_singleton (x := 0)) using 1
      exact Set.ext fun z => Classical.not_imp)
    (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 (by
      by_cases hz : z ∈ D
      swap
      · exact ⟨⟨(1, 1), ⟨0, isHomogeneous_one _ _, isHomogeneous_one _ _⟩, fun k => by simpa using congrFun k 0⟩,
          fun k => (hz k).elim⟩
      obtain ⟨p, q, n, a, b, c, k⟩ := w609030 e hz.2 (x := h z) fun τ h₁ h₂ => by
        obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
        rw [hP] at hb
        have k : w756521 (τ : ℂ →+* ℂ) ≫ (j b).v207258 = (j b).v207258 :=
          congrArg w300491.v207258 (w853613 tr principal hM.ne' w376869 hb h₁ hz.2 h₂)
        rw [hj, hb] at k
        exact ((w840403.w888505 hz.1.2 (τ : ℂ →+* ℂ)).2 r).symm.trans (congrArg (ev · W r) k)
      exact ⟨⟨(p, q), ⟨n, a, b⟩, fun o => c (congrFun o z)⟩, fun _ => sub_eq_zero.2 k⟩))).inter_open_nonempty D hD D₀
  obtain ⟨⟨⟨p, q⟩, ⟨n, a, b⟩, c⟩, m⟩ := Set.mem_iUnion.1 m
  obtain ⟨hV, V₁⟩ := meet (poly q) c (hD.inter isOpen_interior) ⟨z₀, d, m⟩
  refine ⟨_, _, n, h, _, a.map e, b.map e, fun _ k => k.1.1.1.1, hV, V₁,
    ⟨W, ⟨⟨_, w⟩⟩, r, rfl, fun z k => ⟨k.1.1.1.2, rfl⟩⟩, fun z k => ?_⟩
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
  exact ⟨k.2, eq_div_of_mul_eq k.2 (sub_eq_zero.1 (interior_subset k.1.2 k.1.1))⟩

end w595962
