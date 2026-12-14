module

public import P.M12905
import P.M73810
import P.M63016

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {Γ : Type} [Group Γ]

def w668408 (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂w483066 (x d) (V d) ≤ ε

structure w860538 (a : w696799 Γ M) (V : ℕ → M.F) where
  N : w322504.{0} (w702044 p)
  mass : N.v296260 = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  w779923 : w322504.w976979 M N
  low : (ℕ → M.F) → N.F
  w850264 : ∀ x y, w668408 V x → w668408 V y → dist (low x) (low y) = w973788 U fun d => w831518 (V d) (x d) (y d)
  w654159 : ∀ u, w779923.w392085 u = low fun d => u ⊞₂ V d
  b : w696799 Γ N
  w125144 : ∀ g x, w668408 V x → b.w392085 g (low x) = low fun d => a.w392085 g (x d)
  w708410 : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (w779923.w779923 ι S) = w779923.w779923 ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, w530770 (V d) (v812354 p C z s) ≤ ∑ v ∈ C, w530770 (V d) (z v)) →
    w779923.w392085 (v812354 p C z s) = v812354 p C (fun v => w779923.w392085 (z v)) s

private theorem w668408.w615437 {V x : ℕ → M.F} (hx : w668408 V x) {N : ℕ → w322504.{0} (w702044 p)} {w779923 : ∀ d, w322504.w976979 M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, w322504.w344565 (w779923 d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : w560912.w307669 𝒰 fun d => (w779923 d).w392085 (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((w138473.w652214 (h d) (x d) A).trans hd)⟩

theorem w748869 (hM : M.v296260 = 1) (a : w696799 Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.w392085 g (V d) = V d) :
    Nonempty (w860538 a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (w138473.toF a).v670625 (V d)
  choose N w779923 V' b w578634 fix w163620 bot using fun d => w774941 (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := w322504.w544664 (hyperfilter ℕ) N M.v296260 fun d => (w779923 d).v296260.le
  obtain ⟨B, π, hπ, hB⟩ := w138473.w726949 U H (fun g => h𝒰 (h g)) fun d => w138473.toF (b d)
  have w031647 : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((w779923 d).w779923 ι S) = (w779923 d).w779923 ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (w163620 d (π g d) ι S).trans (congrArg (fun γ => (w779923 d).w779923 ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.w954380 w779923).v296260.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    w779923 := U.w954380 w779923
    low := fun x => U.v054060 fun d => (w779923 d).w392085 (x d) ⊞₂ V' d
    w850264 := fun x y hx hy => ?_
    w654159 := fun u => ?_
    b := w138473.w527711 B
    w125144 := fun g x hx => ?_
    w708410 := fun g ι _ S => (hB g ι _).trans (U.w987675 ((w031647 g).mono fun d hd => hd ι S))
    bot := fun C z s hz => w138473.w523226 C z s U w779923 (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (w364654 ?_).symm
    simpa only [w138473.w153796 (w578634 _)] using (U.w521594 Unit).w844922 (hx.w615437 w578634 h𝒰) (hy.w615437 w578634 h𝒰)
  · simp only [w138473.w419447 (w578634 _), U.w768032]
  · refine (U.w820520 (b := B) (fun d => (b d).w553964 (π g d)) (hB g Unit) (hx.w615437 w578634 h𝒰)).trans ?_
    refine (U.w521594 Unit).w369019 ((w031647 g).mono fun d hd => ?_)
    rw [w322504.w127528]
    exact congrArg₂ _ (w560912.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem w467757 {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, w483066 (x d) (V d) = w483066 y y') :
    w668408 V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((w138473.w124407 (w138473.w045709 y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem w312722 (V : ℕ → M.F) (u : M.F) : w668408 V fun d => u ⊞₂ V d :=
  w467757 (.of_forall fun d => w138473.w779071 (V d) u)
theorem w668408.congr {V x y : ℕ → M.F} (h : w668408 V x) (e : ∀ᶠ d in atTop, x d = y d) : w668408 V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem w469364 (V : ℕ → M.F) : w668408 V V := by simpa only [w305512] using w312722 V 0

private theorem w668408.v832321 {V x : ℕ → M.F} (h : w668408 V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.v296260), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [w138473.w869271 (x d) (V d) A]

namespace w860538
variable {a : w696799 Γ M} {V : ℕ → M.F} (T : w860538 a V)

private theorem w844922 {x y : ℕ → M.F} (hx : w668408 V x) (hy : w668408 V y) :
    Tendsto (fun d => w831518 (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.v832321
  obtain ⟨D, hD⟩ := hy.v832321
  rw [T.w850264 x y hx hy]
  refine w329950 (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (w794165 _ _ _)]
  linarith [w710531 (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem v999886 {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem v277031 {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem w321749 {x y : ℕ → M.F} (h : w668408 V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.v999886 (T.w844922 h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using w710531 (V d) (y d) (y d)) (w794165 _ _ _)
theorem w890511 : T.low V = 0 := by simpa only [w305512, w322504.w976979.w401747] using (T.w654159 0).symm
theorem w250846 (g : Γ) (u : M.F) : T.b.w392085 g (T.w779923.w392085 u) = T.w779923.w392085 (a.w392085 g u) :=
  w560912.ext (funext fun c => T.w708410 g Unit (u.step c))

private theorem w795797 {x : ℕ → M.F} (h : w668408 V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (w225675 (T.low x))) := by
  simpa only [w138473.w940390, T.w890511, w225675] using T.w844922 h (w469364 V)

theorem w977907 {x : ℕ → M.F} (h : w668408 V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    w225675 (T.low x) = r := T.v999886 (T.w795797 h) e

private theorem w826453 {x : ℕ → M.F} (hx : w668408 V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + w225675 u ^ 2 - w831518 (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (w530770 (T.low x) (T.w779923.w392085 u))) := by
  rw [w530770, w322504.w976979.w785356, T.w654159]
  exact ((((T.w795797 hx).pow 2).add_const _).sub ((T.w844922 hx (w312722 V u)).pow 2)).div_const 2

theorem w577069 {x : ℕ → M.F} (hx : w668408 V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ w530770 (x d) u - w530770 (V d) u) : r ≤ w530770 (T.low x) (T.w779923.w392085 u) :=
  T.v277031 tendsto_const_nhds (T.w826453 hx u) (h.mono fun _ hd => hd.trans (w138473.w185687 _ _ _))
theorem w515279 {x : ℕ → M.F} (h : w668408 V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).v463997 - (V d).v463997 = r) :
    (T.low x).v463997 = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).v463997 := fun c => by
    have := T.w577069 h (w560912.const c) (r := c * r) <| e.mono fun d hd => by
      rw [w044525, w044525 (V d), w560912.w120078, w560912.w120078, ← hd, mul_sub]
    rwa [w322504.w976979.w392085, w560912.w509320, w044525, w560912.w120078] at this
  linarith [key 1, key (-1)]
theorem w689340 {u u' : M.F} (h : ∀ᶠ d in atTop, w530770 (V d) (u ⊞₂ u') = w530770 (V d) u + w530770 (V d) u') :
    dist (T.w779923.w392085 u) (T.w779923.w392085 u') = dist u u' ∧ T.w779923.w392085 (u ⊞₂ u') = T.w779923.w392085 u ⊞₂ T.w779923.w392085 u' := by
  have iso : dist (T.w779923.w392085 u) (T.w779923.w392085 u') = dist u u' := by
    rw [T.w654159, T.w654159]
    exact T.v999886 (T.w844922 (w312722 V u) (w312722 V u')) (h.mono fun _ => w138473.w838769)
  exact ⟨iso, w560912.w615912 _ _ _ iso⟩
theorem w827884 (c : ℝ≥0) (u : M.F) : T.w779923.w392085 (c • u) = c • T.w779923.w392085 u := T.w779923.w547964 c u
theorem w153796 {x y : ℕ → M.F} (hx : w668408 V x) (hy : w668408 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, w530770 (V d) (x d ⊞₂ y d) = w530770 (V d) (x d) + w530770 (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.v999886 (T.w844922 hx hy) (h.mono fun _ hd => (w138473.w025078 hd.1).trans hd.2)
theorem w773631 {x y : ℕ → M.F} (hx : w668408 V x) (hy : w668408 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.v277031 (T.w844922 hx hy) tendsto_const_nhds (h.mono fun _ hd => (w710531 _ _ _).trans hd)
theorem w419447 {x y z : ℕ → M.F} (hx : w668408 V x) (hy : w668408 V y) (hz : w668408 V z)
    (h : ∀ᶠ d in atTop, w530770 (V d) (x d ⊞₂ y d) = w530770 (V d) (x d) + w530770 (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : w225675 (T.low z) ^ 2 = w225675 (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.w795797 hx).pow 2).const_mul 2).add (((T.w795797 hy).pow 2).const_mul 2)).sub
      ((T.w844922 hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.w795797 hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [w138473.w025078 hd.1]
      exact w138473.w075345 hd.1 hd.2
    rw [this, w909958, v758105]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ w225675 (T.low y) :=
    T.v277031 (T.w844922 hz hx) (T.w795797 hy) (h.mono fun _ hd => w138473.w417092 hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ w225675 (T.low x) :=
    T.v277031 (T.w844922 hz hy) (T.w795797 hx)
      (h.mono fun _ hd => w138473.w417092 ((w661912 _ _).trans hd.2))
  refine (w966426 ?_ ?_).symm
  · exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [v758105] at h₃ h₄
    linarith
theorem w214741 {x : ℕ → M.F} {u : M.F} (hx : w668408 V x) (hz : w668408 V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, w530770 (V d) (x d ⊞₂ u) = w530770 (V d) (x d) + w530770 (V d) u) :
    T.low x ⊞₂ T.w779923.w392085 u = T.low fun d => x d ⊞₂ u := by
  rw [T.w654159]
  refine T.w419447 hx (w312722 V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [w903466.v720974, w360789, zero_add, one_smul] using w296124 (V d) (x d) u hd 0 1
  exact ⟨by rw [e, w138473.w319931, w138473.w319931, hd, add_assoc], e⟩
theorem w762379 {n n' : M.F} (h : w560912.w880964 n n') (hk : ∀ᶠ d in atTop, w560912.w746031 n n' (V d)) :
    w560912.w880964 (T.w779923.w392085 n) (T.w779923.w392085 n') ∧ (∀ u, w560912.w746031 n n' u → w560912.w746031 (T.w779923.w392085 n) (T.w779923.w392085 n') (T.w779923.w392085 u)) ∧
    ∀ x, w668408 V x → (∀ᶠ d in atTop, w560912.w746031 n n' (x d)) → w560912.w746031 (T.w779923.w392085 n) (T.w779923.w392085 n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have w224517 : w560912.w880964 (T.w779923.w392085 n) (T.w779923.w392085 n') := by
    have := (T.w689340 (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, w087532, (h.w584887 _).1 hd]).2
    rw [zero, w322504.w976979.w401747] at this
    exact this.symm
  refine ⟨w224517, fun u hu => (w224517.w584887 _).2 (le_antisymm (w224517.w572674 _) ?_),
    fun x hx hx' => (w224517.w584887 _).2 (le_antisymm (w224517.w572674 _) ?_)⟩
  · linarith [(h.w584887 _).1 hu, T.w779923.w572674 u n, T.w779923.w572674 u n']
  · refine T.v277031 tendsto_const_nhds ((T.w826453 hx n).add (T.w826453 hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.w584887 _).1 h₁, (h.w584887 _).1 h₂, w138473.w185687 (V d) (x d) n, w138473.w185687 (V d) (x d) n']
end w860538

end w357961.w080701
