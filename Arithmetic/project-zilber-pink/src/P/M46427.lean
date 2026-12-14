module
public import P.M66939
import P.M13641

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

namespace w400208

theorem w954852 (ha : w849085 n a) (t : ℝ≥0) : w849085 n fun i μ => min (a i μ) t := by
  obtain ⟨hm, -, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨t, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right _ (hanti m μ), fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

theorem w945975 (ha : w849085 n a) (i : ℕ) : w485894 p (w883580.v036057 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  have w743437 : MeasurableSet (v383305 p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (w925589 (p := p)).1.1
  refine ⟨(hm i).indicator w743437, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem w949666 (ha : w849085 n a) (t : ℝ≥0) (hE : w369767 E) :
    w225675 (w080701.v551651 W t (w255659 S n a) E) ≤ w225675 (w255659 S n (fun i μ => min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (L : w131897 → ZMod (p ^ 0)), w255659 S 0 c L = 0 := by
      intro c L
      simp [w255659, w381257]
    unfold w080701.v551651
    split_ifs with h
    · have hc : (fun ω => E ω + h.choose ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ => Subsingleton.elim _ _
      rw [h0, hc, w246748, w903466.v171606, w903466.w305512, w565168.w606451 (fun g _ => w834850 g), w903466.w986523]
      exact w903466.w603083 _
    · rw [w903466.w986523]
      exact w903466.w603083 _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨w056248, w044475, w845739⟩ := w794205 hE
    have w974735 := w115140.v645221 D t (fun i => w945975 ha i) (by have := S.w868376; omega)
      (ϱ := B + 1) (by positivity)
      (fun i μ => (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans (le_add_of_nonneg_right zero_le_one)))
      (w005909 S ha).eqv (fun L hL => w784825 S ha hL) w845739
    rw [w044475] at w974735
    have hcap : ((fun _ _ => t) ⊓ fun i => w883580.v036057 p (a i)) = fun i => w883580.v036057 p fun μ => min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ v383305 p
      · simp [w883580.v036057, Set.indicator_of_mem hμ, min_comm]
      · simp [w883580.v036057, Set.indicator_of_notMem hμ]
    have w752278 := (w784825 S (w954852 ha t) hE).v008408.2.1
    have hsq : w225675 (w080701.v551651 W t (w255659 S (m + 1) a) E) ^ 2 ≤
        w225675 (w255659 S (m + 1) (fun i μ => min (a i μ) t) E) ^ 2 := by
      rw [w752278]
      have hd := w794165 (w532075 W (m + 1) E) (w080701.v551651 W t (w255659 S (m + 1) a) E)
        (w901719 D (m + 1) ((fun _ _ => t) ⊓ fun i => w883580.v036057 p (a i)) E)
      rw [hcap] at w974735 hd
      nlinarith [sq_nonneg (w831518 (w532075 W (m + 1) E) (w080701.v551651 W t (w255659 S (m + 1) a) E)
        (w901719 D (m + 1) (fun i => w883580.v036057 p fun μ => min (a i μ) t) E))]
    nlinarith [w903466.w603083 (w080701.v551651 W t (w255659 S (m + 1) a) E),
      w903466.w603083 (w255659 S (m + 1) (fun i μ => min (a i μ) t) E)]

end w400208

theorem w519680 (ha : w849085 n a) (t : ℝ≥0) (hE : w369767 E) :
    w080701.v551651 W t (w255659 S n a) E = w255659 S n (fun i μ => min (a i μ) t) E := by
  have hC := w400208.w949666 S ha t hE
  have hb : w849085 n fun i μ => min (a i μ) t := w400208.w954852 ha t
  obtain ⟨E', w783851, hind⟩ := w080701.w264918 (ZMod (p ^ n)) hE.1
  have w711157 : w369767 (v908891 E E') := w250976.2 ⟨hE, w783851, hind.symm⟩
  set q := w255659 S n fun i μ => min (a i μ) t with hq
  set S' : w131897 → ZMod (p ^ n) := fun ω => E ω + E' ω with hS'
  set u := w255659 S n a E' ⊞₂ t • w851296 W S' with hu
  have hm : w080701.v551651 W t (w255659 S n a) E = w831599 E u := w295944 (W := W) (w005909 S ha).eqv t w711157
  rw [hm] at hC ⊢
  have w419551 : w762319 q := w005909 S hb
  have hbt : ∀ μ ∈ v383305 p, min (a 0 μ) t ≤ t := fun μ _ => min_le_right _ _
  have w674725 : Le q fun E => t • w851296 W E := w230951 S hb hbt
  have w791543 : Loc S' := by
    obtain ⟨I, hI⟩ := w711157.1
    refine ⟨I, ?_⟩
    intro x y hxy
    have h := hI hxy
    simp only [v908891, Prod.mk.injEq] at h
    simp only [hS', h.1, h.2]
  have w296595 : w704569 S' (v908891 E E') := w063112.w733382 (v908891 E E') fun z => z.1 + z.2
  have w961125 : v050344 (v908891 E E') (w255659 S n a E') := ((w005909 S ha).eqv.v062926 w783851).mono (w063112.w240671 E E')
  have w626607 : v050344 (v908891 E E') (t • w851296 W S') := w565168.w979112 ((w866599 (W := W) w791543).mono w296595) t
  have w920883 : v050344 (v908891 E E') u := w565168.w005887 w961125 w626607
  have L1 : w074979 0 q (v908891 E E') (fun z => z.1 + z.2) (t • w851296 W S') := by
    intro B hB hi
    have hiS : Indep B S' := hi.mono (w063112.w656511 B) w296595
    exact (dist_eq_zero.2 (w465249 S (fun z => z) hb hbt hB hiS)).le
  have w105275 : w074979 0 q (v908891 E E') (fun z => z.1 + z.2) u := by
    have h := w074979.box w419551 w626607 w961125 L1
    rwa [w903466.w661912 (t • w851296 W S')] at h
  have L2 : w074979 0 q (v908891 E E') (fun z => -z.2) (w255659 S n a E') := by
    intro B hB hi
    have w796412 : w369767 (v908891 B E') := w250976.2 ⟨hB, w783851, hi.mono (w063112.w656511 B) (w063112.w240671 E E')⟩
    have w109975 : w369767 (v908891 B fun ω => -E' ω) := w369767.w461396 w796412 (by
      intro ω ω'
      simp [v908891, Prod.mk.injEq, neg_inj])
    have h1 := w299219 S hb ha (fun i μ _ => min_le_left _ _) B (fun ω => -E' ω) w109975
    rw [w175288 S ha w783851] at h1
    exact (dist_eq_zero.2 h1).le
  have w803185 : w074979 0 q (v908891 E E') (fun z => -z.2) u := w074979.box w419551 w961125 w626607 L2
  have hshift : w074979 0 q (v908891 E E') Prod.fst u := by
    intro B hB hi
    obtain ⟨hB₁, hi₁⟩ := Indep.w381272 hB hi fun z => Equiv.addRight (-z.2)
    set B₁ : w131897 → ZMod (p ^ n) := fun ω => B ω + -E' ω with w366865
    have e1 : q (fun ω => B₁ ω + (E ω + E' ω)) ⊞₂ u = q B₁ ⊞₂ u := dist_le_zero.1 (w105275 B₁ hB₁ hi₁)
    have e2 : q B₁ ⊞₂ u = q B ⊞₂ u := dist_le_zero.1 (w803185 B hB hi)
    have hk : (fun ω => B ω + E ω) = fun ω => B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [w366865]
      abel
    show dist (q (fun ω => B ω + E ω) ⊞₂ u) (q B ⊞₂ u) ≤ 0
    rw [hk, e1, e2, dist_self]
  have hA : w225675 (q E) ^ 2 - 0 * w225675 (q E) ≤ w530770 (q E) u :=
    w504155 (f := Prod.fst) w419551 w674725 w711157.1 hE w920883 hshift
  have w941451 : q E ∈ {y : W.M.F | v050344 E y} := w419551.eqv.v062926 hE
  have hB : w530770 u (q E) ≤ w530770 (w831599 E u) (q E) :=
    (w304560 (w140289 E).1 (w140289 E).2 u).2.2.1 (q E) w941451
  have hd := w903466.v758105 (w831599 E u) (q E)
  rw [w903466.w044525 (q E) u] at hA
  have hsq : dist (w831599 E u) (q E) ^ 2 ≤ 0 := by
    nlinarith [w903466.w603083 (w831599 E u), w903466.w603083 (q E)]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w831599 E u) (y := q E)])

end w883580.Cone
