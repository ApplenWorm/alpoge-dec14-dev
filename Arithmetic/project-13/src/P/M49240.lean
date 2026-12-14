import P.M89280
import P.M19092
import P.M11860
import P.M20422
import P.M77512
import P.M12605
import P.M74183
import P.M10674
import P.M03765
import P.M99027
import P.M34584

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560
open w357961.w080701 (v908891 w294322)

namespace w279169
variable {Γ : Type}
theorem w135736 {E₁ E₂ E₃ E₄ : w131897 → Γ} (h : Indep (v908891 E₄ E₃) (v908891 E₂ E₁))
    (w175263 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : w294322 E₃ E₁) : w294322 (v908891 (v908891 E₄ E₃) (v908891 E₂ E₁))
        (v908891 (v908891 E₄ E₁) (v908891 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, v780494 (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      v780494 (fun ω => E₄ ω = a) * v780494 (fun ω => E₁ ω = b) *
               (v780494 (fun ω => E₂ ω = c) * v780494 fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, w175263.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (w080701.w063112.w262259 fun ω => by tauto)))
  ring

theorem w455801 (g : w354531) (E : w131897 → Γ) : w205776 g⁻¹ (w205776 g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end w279169
open w279169

theorem w703243 : w069964 := by
  intro K _ W Γ E x δ loc fix w946033
  have w118672 : ∀ a b : w354531, w205776 a E = w205776 b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (w205776 b⁻¹) e).trans (w455801 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have w560302 : ∀ a b : w354531, Indep (w205776 a E) (w205776 b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.w205776 b⁻¹
    rw [w455801] at h'
    have := w946033 (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := w080701.w063112.w334028 loc (loc.w205776 h)
    obtain ⟨g, I', w821279, w800454⟩ := w080701.w070184 I ∅
    rw [Finset.union_empty] at w821279
    have hg := w800454.v006956 (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := w946033 g (w080701.w188743 hg hE w821279)
    have d₂ := w560302 g h (w080701.w188743 hg hh w821279)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (v908891 (w205776 (g' * g) E) (w205776 g' E)) (v908891 (w205776 g E) E) := h
    have w026626 : dist x (g' • x) ≤ δ :=
      w946033 g' (h'.mono (w080701.w063112.w240671 _ _)
          (w080701.w063112.w240671 _ _))
    have w720062 : dist (g • x) ((g' * g) • x) ≤ δ :=
      w560302 _ g (h'.mono (w080701.w063112.w918754 _ _)
          (w080701.w063112.w918754 _ _))
    obtain ⟨γ, hγ⟩ := w080701.conj' (h'.1.v908891 h'.2.1)
        (((loc.w205776 (g' * g)).v908891 loc).v908891 ((loc.w205776 g).v908891 (loc.w205776 g')))
      (w135736 h' (h₂₁.w205776 g') h₂₁ (w080701.w063112.w846984 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (w118672 _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (w118672 _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := w118672 _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : w354531) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.w648701
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) =
        dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (w933315 _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((w933315 _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans w026626
    have q := w098123 (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end w439130.w906888.w682013

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466

namespace w881758

theorem w026064 {A : v166225} {n : ℕ} (S : v501792 A n) {y : A.M.F} (hy : S.w135607 y) (g : w354531) :
    S.w135607 (g • y) :=
  ⟨hy.1.v481252 g, w352097.w028290 hy.2.1 g, (A.w316874 g hy.1).trans_le hy.2.2⟩

end w881758

open w881758 in
theorem w537545 : w947767 := by
  classical
  intro hM hT w886503 A n S I y δ e m w285542 w350212
  have hK := hM S
  have w495259 : ∀ (P : A.w682678) (k : w354531), A.w420401 P (k • y) = k • A.w420401 P y := fun P k => A.w925127 P k y
  refine ⟨?_, fun w080981 h => ?_⟩
  · obtain ⟨w971503, hB1, h1⟩ := w350212
    obtain ⟨N₀, hN₀⟩ := w439130.E.v234420.w727035.v645675.v738330 S.W (fun P J => P ∉ w971503 →
        ∃ (Γ : Type) (V : w131897 → Γ) (w : (A.v163401 P).M.F), DependsOn V (J : Set v642603) ∧
        Indep V (w080701.w886509 I) ∧
        (∀ h : w354531, w205776 h V = V → h • w = w) ∧ (∀ g : w354531, Indep (w205776 g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.w420401 P y) w ≤ e)
      (fun P J J' w513829 hq hP => by
        obtain ⟨Γ, V, w, hE, w220781⟩ := hq hP
        exact ⟨Γ, V, w, w439130.E.v234420.w727035.v645675.w569948 hE w513829, w220781⟩)
      (fun P hP => by
        by_cases w982678 : P ∈ w971503
        · exact ⟨∅, fun h => absurd w982678 h⟩
        · obtain ⟨Γ, V, w, w418712, w220781⟩ := h1 P hP w982678
          obtain ⟨J, w513829⟩ := w418712.1
          exact ⟨J, fun _ => ⟨Γ, V, w, w513829, w418712, w220781⟩⟩)
    obtain ⟨g, K', hK', w169809⟩ := w080701.w070184 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have w110546 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have w469865 : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have w479898 : w439130.E.v234420.w846758 I g := ⟨(I ∪ N₀) \ I ∪ K', w110546, (w080701.w617952.renaming w169809).1⟩
    refine ⟨g, w479898, ?_⟩
    obtain ⟨-, -, w351038⟩ := hT S y (g • y) w285542 (w026064 S w285542 g)
    have w531862 : S.w953472 m fun P => ∃ (Γ : Type) (V : w131897 → Γ) (w : (A.v163401 P).M.F),
        DependsOn V (N₀ : Set v642603) ∧ Indep V (w080701.w886509 I) ∧
        (∀ h : w354531, w205776 h V = V → h • w = w) ∧
        (∀ g : w354531, Indep (w205776 g V) V → dist w (g • w) ≤ δ) ∧ dist (A.w420401 P y) w ≤ e :=
      ⟨w971503, hB1, fun P hP w982678 => hN₀ P hP w982678⟩
    refine hK.mono (hK.and w531862 w351038) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, w530810, w418712, hfix, w399197, hdist⟩, -, h2b, -⟩ := hQ
    rw [w495259 Q g] at h2b
    have w986361 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset v642603) : Set v642603) :=
      w439130.E.v234420.w727035.v645675.w569948 w530810 (Finset.subset_union_right.trans hsub)
    have w393345 := w439130.E.v234420.w727035.Indep.w536221 V I ((I ∪ N₀) \ I) K' g w110546 w469865 w986361 w169809 w418712
    refine ⟨Γ × Γ, w080701.v908891 (w205776 g V) V, w ⊞₂ g • w, w393345.2, fun h hh => ?_,
      fun g' => (w886503 (A.v163401 Q) V w δ w418712.1 hfix w399197).2 g g' w393345.1, ?_⟩
    · have hA : w205776 h (w205776 g V) = w205776 g V := congrArg (fun F : w131897 → Γ × Γ => fun ω => (F ω).1) hh
      have hB : w205776 h V = V := congrArg (fun F : w131897 → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have w731111 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change w205776 g⁻¹ (w205776 h (w205776 g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := w058570.w648701 (A.v163401 Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, w731111]
    · have w046396 := w903466.w933315 (A.w420401 Q y) (g • A.w420401 Q y) w (g • w)
      have w747348 := _root_.dist_smul g (A.w420401 Q y) w
      have w881442 := dist_triangle (A.w420401 Q (y ⊞₂ g • y)) (A.w420401 Q y ⊞₂ g • A.w420401 Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, w351038⟩ := hT S y (h • y) w285542 (w026064 S w285542 h)
    obtain ⟨P, w755951, ⟨Γ, V, x, w418712, hfix, w399197, hdist⟩, -, -, w590547, -⟩ :=
      hK.w701285 (hK.and w350212 w351038) w080981
    rw [w495259 P h] at w590547
    have hx := (w886503 (A.v163401 P) V x δ w418712.1 hfix w399197).1 h
    have a1 := dist_triangle4 (A.w420401 P y) x (h • x) (h • A.w420401 P y)
    have w747348 := _root_.dist_smul h x (A.w420401 P y)
    have w583709 := dist_comm x (A.w420401 P y)
    linarith

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466

namespace w901559

private theorem w112090 {L : Type*} [w694147 L] (u v : w560912 L) :
    u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

private theorem w074827 {A : v166225} (g : w354531) (y : A.M.F) :
    w903466.w225675 (y ⊞₂ g • y).w219048 ≤ 2 * w903466.w225675 y.w219048 := by
  have hg : dist (g • y).w219048 0 = dist y.w219048 0 := by
    change dist (A.tow058570.v481252 g y).w219048 0 = _
    rw [w560912.w219048, w560912.w219048, A.tow058570.w882102]
    change dist (A.tow058570.v481252 g (y.v933416 (-y.v463997))) 0 = _
    calc _ = dist (A.tow058570.v481252 g (y.v933416 (-y.v463997))) (A.tow058570.v481252 g 0) := by
          rw [A.tow058570.w396783]
      _ = _ := (A.tow058570.w342734 g).dist_eq _ _
  have hb := w903466.w933315 y.w219048 (g • y).w219048 0 0
  rw [w903466.w360789] at hb
  unfold w903466.w225675
  rw [← w112090]
  linarith

private theorem w908052 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end w901559

open w901559 in
theorem w652330 : w268143 := by
  intro hT w886503 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.w727006.nonneg
  have w270603 : 0 ≤ S.w894435 := by unfold v501792.w894435; positivity
  have w112052 : 0 ≤ S.v159054 := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨w971534, ly, w157196⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.w135607 y := ⟨w971534, ly.mono hρ, by linarith⟩
    have w399197 := (w886503 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.v159054 := by linarith
    have hle := hΦ.le y _ low hε fun l => w399197 (h l)
    have w456038 : a₁ * (2 * δ + 2 * e + S.v159054) ≤ a₁ * (2 * δ + 2 * (e + S.v159054)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨w971534, ly, w157196⟩ := hy
    have w109557 : 0 ≤ A.D y := A.w285291 w971534
    have w887066 : ρ ≤ S.w392597 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have w337119 : 2 ^ j * (2 * ρ) ≤ S.w392597 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have w750152 : 2 ^ j * ((2 * D + S.w894435) + S.w894435) ≤ S.w806956 := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.w894435) + S.w894435) = 2 ^ (j + 1) * (D + S.w894435) := by ring
      rw [e2]; exact hD
    have w866059 : D + S.w894435 ≤ S.w806956 := by nlinarith
    have low : S.w135607 y := ⟨w971534, ly.mono w887066, by linarith⟩
    obtain ⟨⟨g, hoff, w592570⟩, -⟩ := w886503 S I y δ e m low hsym
    have fg : A.w152852 (g • y) := w971534.v481252 g
    have w553964 : w904492.w327685 (g • y) ρ := w075803.w352097.w028290 ly g
    have Dg : A.D (g • y) = A.D y := A.w316874 g w971534
    have w152057 : S.w135607 (g • y) := ⟨fg, w553964.mono w887066, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low w152057
    have hb := hΦ.box y (g • y) low w152057
    have hi := hΦ.inv g y hoff low
    have w652651 : w904492.w327685 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box w553964
    have w094225 : A.D (y ⊞₂ g • y) ≤ 2 * D + S.w894435 := by linarith
    have w681963 : 0 ≤ 2 * e + S.v159054 := by linarith
    have w472162 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.w456622 + ((j : ℝ) + 1) * S.w456622 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.w894435) (√2 * δ) (2 * e + S.v159054) (m + S.w456622)
      ⟨w971534.box fg, w652651, w094225⟩ w337119 w750152 w592570 w472162 w681963 hm'
    rw [w908052] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := w903466.w225675 y.w219048
    have hY : 0 ≤ Y := w903466.w603083 _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have w456038 : (a₀ + j * a') * w903466.w225675 (y ⊞₂ g • y).w219048 ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (w074827 g y) hc
    have w475049 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end w439130.w906888.w682013

end

end
