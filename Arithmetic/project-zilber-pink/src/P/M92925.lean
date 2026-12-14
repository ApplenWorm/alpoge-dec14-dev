import P.M60563
import P.M13361
import P.M21989

set_option autoImplicit false
noncomputable section
namespace w175273.w129794
open Matrix Complex w581521 Filter Topology Module w892357 w175273.L
open w810138 (w300491 w073643 w199037)
open w228282 (v918804 w982834 w676138)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {T T' Y Y' : w300491 (g + r)} {B : w892357 g} {x : B.P r}

def v667774 (T T' Y : w300491 (g + r)) : Prop := ∃ k : w300491 (g + r), k.det ≠ 0 ∧ w073643 T' * k = w676138 T * fromRows (1 : w300491 (g + r)) Y
theorem v667774.w085426 (d : (w676138 T).det ≠ 0) (h : v667774 T T' Y) : ((w676138 T)⁻¹ * w073643 T').toRows₁.det ≠ 0 ∧
    Y * ((w676138 T)⁻¹ * w073643 T').toRows₁ = ((w676138 T)⁻¹ * w073643 T').toRows₂ := by
  obtain ⟨k, -, e⟩ := h
  replace e := congrArg (fun X : Matrix (w810138.w613553 (g + r)) (Fin (g + r)) ℂ => (w676138 T)⁻¹ * X) e
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ d.isUnit, Matrix.one_mul] at e
  rw [← fromRows_toRows ((w676138 T)⁻¹ * w073643 T'), fromRows_mul, fromRows_ext_iff] at e
  exact ⟨det_ne_zero_of_right_inverse e.1, by rw [← e.2, mul_assoc, mul_eq_one_comm.1 e.1, mul_one]⟩
theorem v667774.v584265 (d : (w676138 T).det ≠ 0) (h : v667774 T T' Y) (h' : v667774 T T' Y') : Y = Y' :=
  ((isUnit_iff_isUnit_det _).2 (h.w085426 d).1.isUnit).mul_right_cancel ((h.w085426 d).2.trans (h'.w085426 d).2.symm)
theorem v667774.v451400 (h : v667774 T T' Y) : v918804 T' * (1 + v918804 Y) = v918804 T + w199037 (v918804 T) * v918804 Y := by
  obtain ⟨k, -, e⟩ := h
  have n : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j e => by have := congrArg Fin.val e; simp at this; omega
  rw [w676138, fromCols_mul_fromRows, Matrix.mul_one, w073643, fromRows_mul, Matrix.one_mul] at e
  have e1 : ∀ i j, k (Fin.castAdd r i) (Fin.castAdd r j) = (1 + v918804 Y) i j := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, w073643, w228282.low, v918804, one_apply] using congrFun (congrFun e (.inr (Fin.castAdd r i))) (Fin.castAdd r j)
  have e2 : ∀ i j, k (Fin.natAdd g i) (Fin.castAdd r j) = 0 := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, w073643, w228282.low, one_apply, n] using congrFun (congrFun e (.inr (Fin.natAdd g i))) (Fin.castAdd r j)
  ext i j
  simpa [mul_apply, Fin.sum_univ_add, w073643, w228282.low, v918804, w199037, e1, e2, (n _ _).symm] using
    congrFun (congrFun e (.inl (Fin.castAdd r i))) (Fin.castAdd r j)

theorem v130188 (a : w481439) (y : w037870) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] w300491 (g + r)) (L : _ →ₗ[ℂ] w295602 B.E.n ℂ), w013798 (B.X r) x v811181 ch V₀ V φ ∧ (∀ v, v ∘ Sum.inr = 0 → v ∈ V) ∧
    (∀ z ∈ B.X r, L (ch z) = B.E.co (B.v687841 x) (B.v687841 z) ∧ ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ v667774 x.1 z.1 (Y w)) ∧
    ∀ 𝔨, w228282.w496948 𝔨 x.1 → ∃ U : Submodule ℂ (Fin m → ℂ), finrank ℂ U = w228282.w457948 𝔨 x.1 ∧
      ∀ z ∈ B.X r, z.1 ∈ w228282.v460018 𝔨 x.1 ↔ ch z ∘ Sum.inl ∈ U := by
  obtain ⟨𝔭, p, q⟩ := (a.l.w556812 g r).2.1
  obtain ⟨w087246, w105579, -⟩ := q _ h.1
  obtain ⟨Ω, Φ, Ξ, ⟨o, w321856, w012489, w248082, im⟩, w464246, ind, w022064, -, sub⟩ := a.l.w447628 g r 𝔭 _ (w087246.w831843 a.l)
  have d := (a.l.w751528 g r _ h.1).1
  have w253539 : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  let Y := Fintype.linearCombination ℂ Ξ
  have iY : Function.Injective Y := (injective_iff_map_eq_zero Y).2 fun w e => funext (Fintype.linearIndependent_iff.1 ind w e)
  replace w022064 : ∀ w ∈ Ω, v667774 x.1 (Φ w) (Y w) := w022064
  let ω := Function.invFunOn Φ Ω
  have w247127 : ∀ T ∈ w982834 g r, ω T ∈ Ω ∧ Φ (ω T) = T := fun T m => Function.invFunOn_pos ((im.trans w105579).ge m)
  have w187560 : ∀ T ∈ w982834 g r, v667774 x.1 T (Y (ω T)) := fun T m => by simpa only [(w247127 T m).2] using w022064 _ (w247127 T m).1
  have w850106 : ∀ w ∈ Ω, Φ w ∈ w982834 g r ∧ ω (Φ w) = w := fun w m =>
    have := (im.trans w105579).le ⟨w, m, rfl⟩
    ⟨this, iY ((w187560 _ this).v584265 d (w022064 w m))⟩
  obtain ⟨b, -, s⟩ := w234091.w236753.w326895 B.w979631
  obtain ⟨Λ, hΛ⟩ := w622782 s a.G.f.w079153 a.G.f.w611911 y.ch y.aut (τ := v918804 x.1) h.1.2
  obtain ⟨ψ, hψ⟩ := w027559 fun k => w350962 y.ch y.aut h.2 w253539 (p := id) (fun _ => id) (.v361912 fun i => .v376620 (w499083 i)) (LinearMap.proj k)
  obtain ⟨l, hl⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 iY)
  let ch := fun z : B.P r => Sum.elim (ω z.1) (B.D.co x.2 z.2)
  have w818528 : ch '' B.X r = LinearMap.funLeft ℝ ℂ Sum.inl ⁻¹' Ω ∩ LinearMap.funLeft ℝ ℂ Sum.inr ⁻¹' (B.D.co x.2 '' B.D.X) :=
    Set.ext fun v => ⟨fun ⟨z, m, e⟩ => e ▸ ⟨(w247127 _ m.1).1, _, m.2, rfl⟩, fun ⟨m, u, m', e⟩ => ⟨(Φ _, u), ⟨(w850106 _ m).1, m'⟩,
      funext (Sum.rec (congrFun (w850106 _ m).2) (congrFun e))⟩⟩
  have w130284 : ∀ {α β : Type} (f : α → β) (v : β → ℂ), Tendsto (· ∘ f) (𝓝 v) (𝓝 (v ∘ f)) := fun f v =>
    (continuous_pi fun i => continuous_apply (f i)).tendsto v
  have w156992 : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β) (v : β → ℂ), AnalyticAt ℂ (fun v : β → ℂ => v ∘ f) v := fun f v =>
    (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ f)).analyticAt v
  let F := fun {α : Type} u => (LinearMap.eqLocus (B.D.pm u).mulVecLin .id).comap (LinearMap.funLeft ℂ ℂ (Sum.inr (α := α)))
  refine ⟨_, ch, LinearMap.eqLocus (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Prod.swap)) (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ F B.D.y₀, F x.2,
    fun v => Sum.elim (w228282.v676901 (Φ (v ∘ Sum.inl))) (ψ (v ∘ Sum.inr)), Y, w234091.w544874.w900012 ℂ B.e ∘ₗ LinearMap.prod
      (Λ ∘ₗ ⟨⟨v918804, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ Y ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl) (LinearMap.funLeft ℂ ℂ Sum.inr),
    ⟨h, funext (Sum.rec (congrFun ((congrArg ω w248082).symm.trans (w850106 0 w012489).2)) (congrFun w795199)), fun z m z' m' e => Prod.ext ?g1
      (w364310 y.ch y.aut h.2 m.2 m'.2 (congrArg (· ∘ Sum.inr) e)), w818528 ▸ (w321856.linear_preimage _).inter
        ((w529991 y.hc y.coe h.2).linear_preimage _), fun z m => ⟨(w799565 y.ch h.2 m.2).1, ?g2⟩,
      ⟨fun z m => ⟨funext fun i => m.1.1.apply i.1 i.2, (w799565 y.ch w253539 m.2).1⟩, ?w731638⟩, .v361912 (Sum.rec (fun i => ?w969539) fun i => ?w120277),
      fun z m => ⟨analyticAt_pi_iff.2 (Sum.rec (fun i => ?w393090) fun i => ?w002667), ?w817409⟩⟩, fun v e => ?w029795,
    fun z m => ⟨?w762454, rfl, fun w => ⟨fun e => e ▸ w187560 _ m.1, fun e => iY ((w187560 _ m.1).v584265 d e)⟩⟩, fun 𝔨 n => ?w154881⟩
  case g1 => exact (w247127 _ m.1).2.symm.trans ((congrArg (fun v => Φ (v ∘ Sum.inl)) e).trans (w247127 _ m'.1).2)
  case g2 =>
    rw [w818528]
    filter_upwards [(w130284 Sum.inl (ch z)).eventually (o.mem_nhds (w247127 _ m.1).1), (w130284 Sum.inr (ch z)).eventually (w799565 y.ch h.2 m.2).2]
      with v i j k using ⟨i, j k⟩
  case w731638 =>
    filter_upwards [(w130284 Sum.inr (v811181 x)).eventually (w799565 y.ch w253539 h.2).2, ((continuous_pi fun i => continuous_pi fun j =>
      continuous_apply (Sum.inl (Fin.castAdd r i, Fin.castAdd r j))).tendsto (v811181 x)).eventually
        (v805736.w418758.w027683 ((v805736.w418758.w584172 h.1.2).symm ▸ h.1.2))] with v i j k
    obtain ⟨u, m, e⟩ := i k.2
    have s : ∀ i j, v (.inl (j, i)) = v (.inl (i, j)) := fun i j => congrFun k.1 (i, j)
    refine ⟨(of fun i j => v (.inl (i, j)), u), ⟨⟨Matrix.ext s, ?_⟩, m⟩, funext (Sum.rec (fun _ => rfl) (congrFun e))⟩
    convert j using 1
    ext i j
    simp only [v805736.w418758.w419095, of_apply, submatrix_apply, s (Fin.castAdd r i)]
    ring
  case w969539 =>
    have w575353 : w829812 (v343061 (B.X r) v811181) fun z => w073643 z.1 :=
      .v361912 (Sum.rec (fun i => .v361912 fun j => .v376620 (w499083 (Sum.inl (i, j)))) fun i => .const ((1 : w300491 (g + r)) i))
    have r1 := w575353.v957874 (mulLeftLinearMap _ ℂ (w676138 x.1)⁻¹)
    have r2 : w829812 (v343061 (B.X r) v811181) fun z => Y (ω z.1) := .v361912 fun i => .solve (M := fun z : B.P r => ((w676138 x.1)⁻¹ * w073643 z.1).toRows₁ᵀ)
      (b := fun z : B.P r => ((w676138 x.1)⁻¹ * w073643 z.1).toRows₂ i)
      (.v361912 fun i => .v361912 fun j => .v376620 (r1 (entryLinearMap ℂ ℂ (Sum.inl j) i))) (.v361912 fun j => .v376620 (r1 (entryLinearMap ℂ ℂ (Sum.inr i) j)))
      fun z m => ⟨(det_transpose _).trans_ne ((w187560 _ m.1).w085426 d).1, (mulVec_transpose _ _).trans (congrFun ((w187560 _ m.1).w085426 d).2 i)⟩
    replace r2 := (r2.v957874 l).v957874 (LinearMap.proj i)
    simp only [← LinearMap.comp_apply l, hl] at r2
    exact r2
  case w120277 =>
    exact (w350962 y.ch y.aut w253539 h.2 (S := B.X r) (c := v811181) (fun _ m => m.2) (.v361912 fun i => .v376620 (w499083 (Sum.inr i)))).v957874 (LinearMap.proj i)
  case w393090 => exact (w464246 i.1 i.2 _ (w247127 _ m.1).1).comp_of_eq (w156992 Sum.inl (ch z)) rfl
  case w002667 => exact (analyticAt_pi_iff.1 (hψ _ m.2).1 i).comp_of_eq (w156992 Sum.inr (ch z)) rfl
  case w817409 => exact congrArg₂ Sum.elim (congrArg w228282.v676901 (w247127 _ m.1).2) (hψ _ m.2).2
  case w029795 =>
    change B.D.pm x.2 *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr
    rw [e, mulVec_zero]
  case w762454 =>
    exact ((w234091.w544874.w211931 B.w938532 y.ch (w760036 h.1) (w760036 m.1) h.2 m.2).trans
      (congrArg (w234091.w544874.w426023 B.e · _) (hΛ _ m.1.2 _ (w187560 _ m.1).v451400))).symm
  case w154881 =>
    obtain ⟨U, u1, w780697, -⟩ := sub 𝔨 n
    rw [inf_eq_right.2 fun A u => (p A).2 (n.2.1 A u)] at u1
    exact ⟨U, u1, fun z m => (w247127 _ m.1).2.subst (motive := fun T => T ∈ _ ↔ _) (w780697 _ (w247127 _ m.1).1)⟩

theorem w087910 (a : w481439) (y : w037870) (d : w262357) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] w300491 (g + r)), w013798 (B.X r) x v811181 ch V₀ V φ ∧
    (∀ z ∈ B.X r, ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ v667774 x.1 z.1 (Y w)) ∧
    ∀ l, w496948 l x → ∃ W ≤ V, finrank ℂ W = w457948 l x ∧ v460018 l x = {z ∈ B.X r | ch z ∈ W} := by
  obtain ⟨m, ch, V₀, V, φ, Y, L, t, v0, c, sub⟩ := v130188 a y h
  refine ⟨m, ch, V₀, V, φ, Y, t, fun z u => (c z u).2, fun l n => ?_⟩
  obtain ⟨U, -, u⟩ := sub _ n.1
  obtain ⟨n', e', -⟩ := (a.l.w077218 g r _ _ n.1).2.2.2.1 _ (w174443 a h.1)
  obtain ⟨U', r', u'⟩ := sub _ n'
  obtain ⟨f1, f2, w207706⟩ := w997254 a d n
  have s := fun U n => (y.w924829 B.E U (B.v687841 x) n).2.2.2.2.2
  let p := LinearMap.funLeft ℂ ℂ (Sum.inl : Fin m → Fin m ⊕ Fin B.D.n)
  let W := V ⊓ (U.comap p ⊓ (B.E.slice l.2 (B.v687841 x)).comap L)
  have e : ∀ z ∈ B.X r, ch z ∈ W ↔ z ∈ v460018 l x := fun z m => (and_iff_right (t.op z m).1).trans (and_congr (u z m).symm
    (((s _ n.2).1 _ (w105584 m)).trans (by rw [← (c z m).1]; rfl)).symm)
  have X : ∀ z ∈ v460018 l x, z ∈ B.X r := fun z k => w579889 k.1.1 k.2.1
  refine ⟨W, inf_le_left, ?_, Set.ext fun z => ⟨fun k => ⟨X z k, (e z (X z k)).2 k⟩, fun k => (e z k.1).1 k.2⟩⟩
  have w456038 : W ⊓ LinearMap.ker L = U'.comap p ⊓ LinearMap.ker (LinearMap.funLeft ℂ ℂ Sum.inr) := by
    refine le_antisymm (t.le (inf_le_left.trans inf_le_left) fun z m k => ?_) (t.le (fun v k => v0 v k.2) fun z m k => ?_)
    · obtain ⟨i, j⟩ := (w234091.w544874.w584070 _ _ _ _).1 (w364310 y.ch y.aut (w105584 h) (w105584 m) (w105584 h)
        (((c z m).1.symm.trans k.2).trans w795199.symm))
      exact ⟨(u' z m).1 (e'.ge ⟨((e z m).1 k.1).1, w270784 a h.1 m.1 (B.w979631.2.2.2.2.1.injOn m.1.2 h.1.2 i)⟩),
        (c z m).2.1.trans (j ▸ w795199)⟩
    · obtain ⟨i, i'⟩ := e'.le ((u' z m).2 k.1)
      have j := ((w015639 (B := B) a d (w174443 a h.1)).2.2 _ i').2
      rw [v504839, w369974, le_bot_iff.1 (w677354 a), LieSubalgebra.bot_toSubmodule, Submodule.comap_bot, LinearMap.ker_eq_bot.2 B.w979631.1, w058938,
        Submodule.mem_bot, sub_eq_zero] at j
      have j' : B.v687841 z = B.v687841 x := congrArg₂ _ j (w364310 y.ch y.aut h.2 m.2 h.2 (((c z m).2.1.symm.trans k.2).trans w795199.symm))
      exact ⟨(e z m).2 ⟨i, w105584 m, by rw [j', sub_self]; exact zero_mem _⟩, (c z m).1.trans (j' ▸ w795199)⟩
  have w475049 : W.map L = B.E.slice (w384715 l) (B.v687841 x) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (t.le inf_le_left fun z m k => ?_)) fun ζ k => ?_
    · exact (c z m).1.symm.subst (motive := (· ∈ _)) (((s _ f1).1 _ (w105584 m)).1 (f2 z ((e z m).1 k)))
    · obtain ⟨q, i, j⟩ := ((((w071764 _ ζ).eventually (w799565 y.ch f1.1 f1.1).2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
      obtain ⟨ξ, rfl⟩ := k.2
      rw [w795199, zero_add, mulVec_smul, mulVecLin_apply, mulVec_mulVec, (w581521.L.w978733 f1.1).1] at i
      obtain ⟨b, i, i'⟩ := i rfl
      obtain ⟨z, o, rfl⟩ := w207706 b (((s _ f1).1 b i).2 (i' ▸ Submodule.smul_mem _ q k))
      exact (Submodule.smul_mem_iff _ j).1 ⟨_, (e z (X z o)).2 o, (c z (X z o)).1.trans i'⟩
  rw [v301926 L W, w796677 a n.1.2.1, ← r', ← (s _ f1).2.1, w456038, w475049, v301926 p, add_left_inj, ← zero_add (finrank ℂ U')]
  exact congrArg₂ _ (Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun v k => funext (Sum.rec (congrFun k.2) (congrFun k.1.2))))
    (congrArg (fun U : Submodule ℂ (Fin m → ℂ) => finrank ℂ U)
      (le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun w k => ⟨Sum.elim w 0, ⟨k, rfl⟩, rfl⟩))

theorem w793212 (a : w481439) (y : w037870) (d : w262357) : w968803 := fun g r B l x n => by
  obtain ⟨m, ch, V₀, V, φ, Y, t, c, s⟩ := w087910 a y d (w579889 n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  have ta : ∀ W ≤ V, v833398 {z ∈ B.X r | ch z ∈ W} x = W.map (fderiv ℂ φ (ch x)).toLinearMap := fun W w => t.v833398 w
  refine ⟨?_, ?_, fun l' n' => ?_, {P | ∀ z ∈ v460018 l x, MvPolynomial.eval (v811181 z) P = 0}, fun _ => id, fun Δ u => ?_⟩
  · obtain ⟨Ω, Φ, w802905, w538570, w179563, w413218, w225275, w939991, w520180, b, w648305⟩ := t.w667821 w k
    refine ⟨Ω, Φ, w802905, w538570, w179563, w413218, w225275.trans e.symm, w939991, w520180, fun i => Y (b i ∘ Sum.inl), fun i => b i ∘ Sum.inr,
      fun u z m => (w648305 u z m).trans ?_⟩
    simp only [← map_smul, ← map_sum]
    rw [← (c z m).1]
    exact .trans (by simp [funext_iff]) (and_congr_left' ((c z m).2 _))
  · rw [e, ta W w, ← k, v301926 (fderiv ℂ φ (ch x)).toLinearMap W, right_eq_add, Submodule.finrank_eq_zero]
    exact le_bot_iff.1 fun v i => t.w999990 t.mem (w i.1) i.2
  · obtain ⟨W', w', -, e'⟩ := s l' n'
    rw [(w718281 a n n').2, e, e', ta W w, ta W' w', ← Set.sep_and]
    refine (ta (W ⊓ W') (inf_le_left.trans w)).trans (le_antisymm (Submodule.map_inf_le _) ?_)
    rintro _ ⟨⟨v, i, rfl⟩, v', i', j⟩
    obtain rfl := sub_eq_zero.1 (t.w999990 t.mem (sub_mem (w' i') (w i)) ((map_sub _ _ _).trans (sub_eq_zero.2 j)))
    exact ⟨_, ⟨i, i'⟩, rfl⟩
  · rw [e] at u ⊢
    exact (ta W w).ge (t.w228561 fun P i => u P fun z m => i z m.1 m.2)

theorem w898130 (a : w481439) (y : w037870) (d : w262357) : w093973 := fun g r B κ _ Ω β 𝒳 o k w464246 s c h => w973555 o k.2 c fun Z m => by
  obtain ⟨l, x, n, rfl⟩ := h Z m
  obtain ⟨m, ch, V₀, V, φ, Y, t, -, u⟩ := w087910 a y d (w579889 n.1.1 n.2.1)
  obtain ⟨W, -, -, e⟩ := u l n
  exact e ▸ t.w499379 w464246 s
end w175273.w129794
