import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M94952
import P.M39338
import P.M37019
import P.M80050
import P.M49395

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w357067.w664428

variable {K F M M' : w870640} {A : w589644 K} {B : w589644 F} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ w632472 A e}
  {j' : V (Fin g') →+ w632472 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {π' : w811617 (Fin g') →+ v790910.w207321 B}

theorem w866251 {σ : RingAut ℂ} (k : ∀ z, σ (e z) = e z) {Q : w632472 A e} (h : IsOfFinAddOrder Q) :
    w391106 A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ := w996960 (w491231 w123946.v490912) rfl m₀.ne' q
  exact w409063.w462507 (RingHom.ext k) _ _ rfl P

theorem w062698.tor (h : w062698 A Ω j) {a} {n : ℕ} (n0 : n ≠ 0) (k : n • a ∈ w433119 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem w062698.w868608 (h : w062698 A Ω j) {c : ℂ} {θ : w811617 (Fin g) → w340002} (m : w558391 e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : w391106 A (fun z _ => k z) (j a) = j a') :
    w353565.w867079 (σ ∘ w619250 4 Ω (w443008 Ω a)) (w619250 4 Ω (w443008 Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, w420966⟩ := w532184 s
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨q, hq⟩ := h.v650697 (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (v821038 4 Ω b i)) ≠ 0 := (w697240 (w993465 s) σ).ne
  have key : ∀ i l, q (P a') i * w619250 4 Ω (P a') l = q (P a') l * w619250 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (w420966.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (w602049 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := w663529.w831424 r
    obtain ⟨n, n1, w570428⟩ := w663529.w876982 b
    obtain ⟨d, hd⟩ := w _ _ (w866251 k (h.tor n1 (w871522.2 w570428))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, v821038 4 Ω (v382633 b) i = c * e (w972854 4 ε θ b i) := fun i => by
      rw [← w407663.w689758, w123946.w972854, w123946.w972854, map_mul, m.ex, m.w456816, mul_left_comm]
    have v' := s.w176660 4 (v382633 b)
    generalize hx : ex _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ w561525.w714227 _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (w420966.ne (P a'))
  replace hl : w619250 4 Ω (P a') l ≠ 0 := hl
  have v' := s.w176660 4 a
  generalize hx : ex _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ w561525.w714227 _)
  have E : σ ∘ w619250 4 Ω (w443008 Ω a) =
      (d * q (P a') l / (σ x * w619250 4 Ω (P a') l)) • w619250 4 Ω (w443008 Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination w619250 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => w420966.ne (w443008 Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem w062698.v048702 (h : w062698 A Ω j) (h' : w062698 B Ω' j') {c : ℂ} {θ : w811617 (Fin g') → w340002} (m : w558391 e Ω' c ε θ)
    {f : w632472 A e →+ w632472 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', w443008 Ω' a' = N *ᵥ w443008 Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) : f (w391106 A (fun z _ => k z) Q) = w391106 B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, w763331, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.w867373
  obtain ⟨P', hP'⟩ := h'.sg.w867373
  obtain ⟨Λ, l1, w420966⟩ := w532184 h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : w309431.w536585.v200799 p (w619250 4 Ω') := ⟨QuotientAddGroup.mk'_surjective Λ, w420966.diff, w420966.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, w520272 w420966 e, e⟩⟩
      (w420966.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, w420966.w729444,
    w420966.w115587.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have w044465 : ∀ a, p (P' a) = 0 ↔ a ∈ w433119 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : w632472 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.w069986)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (w044465 a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have w776711 : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.w069986 R
    rw [← map_nsmul, hn a ((w044465 a).1 ((hκ a).symm.trans z))]
  have w244205 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.w069986 y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (w391106 B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv w244205)
      ⟨κ.comp (w391106 B fun z _ => k z), fun R z => (congrArg κ (w866251 k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, w776711 R z⟩))).trans z⟩⟩
  have sp := (w413205 _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ w763331.isUnit, one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ := w409063.w012986 hu sp em em kf (w509223 fun z _ => k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.w069986 (w391106 B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.w868608 m k q.symm
    obtain ⟨y, w253539, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 w253539, by rw [e1, e2, smul_smul]⟩
  have z := w409063.w325211 sp em.w231040 (L := N'.mulVecLin - (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply, ← hN _ x (w866251 k w),
      ← kf, AddMonoidHom.comp_apply, hμ, w866251 k (f.isOfFinAddOrder w), sub_self]
  obtain ⟨a, rfl⟩ := h.w069986 Q
  obtain ⟨x, hx⟩ := hu.surj (w391106 A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := w776711 _ this
  simp only [smul_sub, ← map_nsmul, J.w924467 n0] at this
  exact (sub_eq_zero.1 this).symm

end w357067.w664428

end
