import P.M18618
import P.M84837
import P.M11860
import P.M20422
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

private theorem w225110 {K : Type} [Field K] (W : w058570 K) (g : w354531) (z : W.M.F) :
    w225675 (W.v481252 g z).w219048 = w225675 z.w219048 := by
  have e : (W.v481252 g z).w219048 = W.v481252 g z.w219048 := by rw [w560912.w219048, W.w882102]; rfl
  rw [e, w903466.w225675, w903466.w225675, ← (W.w342734 g).dist_eq z.w219048 0, W.w396783]

private theorem w969673 {K : Type} [Field K] (W : w058570 K) (g : w354531) (z : W.M.F) :
    dist z (W.v481252 g z) ≤ 2 * w225675 z.w219048 := by
  have e : dist z (W.v481252 g z) = dist z.w219048 (W.v481252 g z.w219048) := by
    rw [← w560912.w600814 z (W.v481252 g z) (-z.v463997)]
    rfl
  have e0 : dist 0 (W.v481252 g z.w219048) = w225675 z.w219048 := by
    rw [← W.w396783 g, (W.w342734 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.w219048 (W.v481252 g z.w219048) ≤ dist z.w219048 0 + dist 0 (W.v481252 g z.w219048) := dist_triangle _ _ _
    _ = 2 * w225675 z.w219048 := by rw [e0, two_mul]; rfl

private theorem w962488 {A : v166225} (P : A.w682678) (y : A.M.F) :
    w225675 (A.w420401 P y).w219048 = w225675 y.w219048 := by
  change w225675 ((A.w420401 P y).v933416 (-(A.w420401 P y).v463997)) = w225675 (y.v933416 (-y.v463997))
  rw [v166225.w194888, ← v166225.w997375, v166225.w466093]

private def w422597 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem w581626 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    w422597 q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have w573381 : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [w573381]
  simp [w422597, Finset.sum_apply]

private theorem w103644 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : w446596 ψ) : Function.Surjective (w422597 q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, w573381⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [w581626 q hψ.1, w573381]
  exact funext hk

theorem w076289 : w255200 := by
  intro hM hT w462405 A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w350770, w650012, w061019, -⟩ :=
    w439130.E.w730737
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP w982678
    exact ⟨S.v749107 w a P E, fun g hg => (w462405 S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.v163401 P).v481252 g (u ⊞₂ u') = u ⊞₂ u'
      rw [w058570.w648701]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have w279451 := w903466.w933315 (A.w420401 P y) (A.w420401 P y') u u'
      have w881442 := dist_triangle (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨w560912.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := w439130.E.v234420.w727035.w492574.w336629
        (⟨((A.v163401 P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.v163401 P).M.Sub Unit →o (A.v163401 P).M.Sub Unit) ((A.v163401 P).w610832 g Unit)
        (((A.v163401 P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (w560912.comp φ hφ) (hu g hg))
    · have e1 : A.w420401 P (w560912.comp φ hφ y) = w560912.comp φ hφ (A.w420401 P y) :=
        w439130.E.v234420.w727035.w492574.w336629 (A.v040221 P) (A.w884336 P) (A.w058615 P) hφ
          hL.continuous y
      rw [e1]
      refine ((w560912.w996392 hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have w090448 := w350770 _ (w060389 g F) (v987712 φ F) _ p p' (w650012 _ F E p hE hloc g) hoff
    have w745764 := w061019 _ (v987712 φ F) (fun α => w205776 g (E α)) (p + p') F (w422597 _ ψ) w090448
      (w103644 _ hψ) fun ω => by
        rw [w581626 _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => v987712 φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ w745764
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change w422597 _ ψ (fun α => w205776 g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          w422597 _ ψ (fun α => w205776 g (E α) ω) β
        refine congrArg (fun v => w422597 _ ψ v β) (funext fun α => ?_)
        exact congrFun ((w439130.E.w816080.w601866 g h (E α)).trans (congrArg (w205776 g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.w420401 P (g⁻¹ • y) = g⁻¹ • A.w420401 P y from v166225.w925127 P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.w420401 P (g • y) = g • A.w420401 P y := v166225.w925127 P g y
    have hd' : dist (g • A.w420401 P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => w205776 g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, w205776 (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [w205776] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := w969673 (A.v163401 P) g' (g • A.w420401 P y)
      rw [show (A.v163401 P).v481252 g' (g • A.w420401 P y) = g' • g • A.w420401 P y from rfl] at hz
      have hc : w225675 (g • A.w420401 P y).w219048 = w225675 y.w219048 :=
        (w225110 (A.v163401 P) g (A.w420401 P y)).trans (w962488 P y)
      have h1 := dist_triangle4 (g • u) (g • A.w420401 P y) (g' • g • A.w420401 P y) (g' • g • u)
      have h2 : dist (g' • g • A.w420401 P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end w439130.w906888.w682013
