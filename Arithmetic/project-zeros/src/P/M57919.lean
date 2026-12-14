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
  w850264 : ∀ x y, w668408 V x → w668408 V y →
    dist (low x) (low y) = w973788 U fun d => w831518 (V d) (x d) (y d)
  w654159 : ∀ u, w779923.w392085 u = low fun d => u ⊞₂ V d
  b : w696799 Γ N
  w125144 : ∀ g x, w668408 V x → b.w392085 g (low x) = low fun d => a.w392085 g (x d)
  w708410 : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
    (b.hom g).app ι (w779923.w779923 ι S) = w779923.w779923 ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, w530770 (V d) (v812354 p C z s) ≤ ∑ v ∈ C, w530770 (V d) (z v)) →
    w779923.w392085 (v812354 p C z s) = v812354 p C (fun v => w779923.w392085 (z v)) s

theorem w748869 (hM : M.v296260 = 1) (a : w696799 Γ M) (V : ℕ → M.F)
    (h : ∀ g, ∀ᶠ d in atTop, a.w392085 g (V d) = V d) : Nonempty (w860538 a V) := by
  let H : ℕ → Subgroup Γ := fun d =>
    @MulAction.stabilizer Γ M.F _ (w138473.toF a).v670625 (V d)
  choose N w779923 V' b w578634 fix w163620 bot using fun d =>
    w774941 (a.comp (H d).subtype) (V d) fun g => g.2
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := w322504.w544664 𝒰 N M.v296260 fun d => (w779923 d).v296260.le
  obtain ⟨B, π, hπ, hB⟩ :=
    w138473.w726949 U H (fun g => h𝒰 (h g)) fun d => w138473.toF (b d)
  have w615437 : ∀ x, w668408 V x → w560912.w307669 𝒰 fun d => (w779923 d).w392085 (x d) ⊞₂ V' d := fun x hx ε hε => by
    obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
    refine ⟨A.toNNReal,
      h𝒰 (hA.mono fun d hd => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_)⟩
    rw [w560912.w387374, w138473.w109862 (w578634 d)]
    exact (integral_mono (w138473.w055887 (w138473.w045709 _ _) _)
      (w138473.w055887 (w138473.w045709 _ _) A) fun t =>
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [Real.le_coe_toNNReal A]) le_rfl) 2).trans hd
  refine ⟨{ N := Ω
            mass := tendsto_nhds_unique U.w702817
              (tendsto_const_nhds.congr fun d => ((w779923 d).v296260.trans hM).symm)
            U := 𝒰, hU := h𝒰, w779923 := U.w954380 w779923
            low := fun x => U.v054060 fun d => (w779923 d).w392085 (x d) ⊞₂ V' d
            w850264 := fun x y hx hy => ((((U.w521594 Unit).w844922 (w615437 x hx) (w615437 y hy)).congr
              fun d => w138473.w153796 (w578634 d) (x d) (y d)).limUnder_eq).symm
            w654159 := fun u => (U.w768032 w779923 u).trans
              (congrArg U.v054060 (funext fun d => (w138473.w419447 (w578634 d) u).symm))
            b := ⟨B.tow696799, B.w553964⟩
            w125144 := fun g x hx => ?_
            w708410 := fun g ι _ S => ?_
            bot := fun C z s hV => w138473.w523226 C z s U w779923
              (h𝒰 (hV.mono fun d hd => bot d C z s hd)) }⟩
  · refine (U.w820520 (b := B) (φ := fun d => (b d).hom (π g d)) (fun d => (b d).w553964 _)
      (hB g Unit) (w615437 x hx)).trans
        ((U.w521594 Unit).w369019 ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    rw [w322504.w127528]
    exact congrArg₂ (· ⊞₂ ·) (w560912.ext (funext fun c => w163620 d k Unit _)) (fix d k)
  · rw [U.w258618, U.w258618]
    refine (hB g ι _).trans (U.w987675 ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    exact w163620 d k ι S

theorem w467757 {V x : ℕ → M.F} {y y' : M.F}
    (h : ∀ᶠ d in atTop, w483066 (x d) (V d) = w483066 y y') : w668408 V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((w138473.w124407 (w138473.w045709 y y')).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨A, h.mono fun d hd => hd ▸ hA⟩

theorem w312722 (V : ℕ → M.F) (u : M.F) : w668408 V fun d => u ⊞₂ V d :=
  w467757 (Eventually.of_forall fun d => w138473.w779071 (V d) u)

theorem w668408.congr {V x y : ℕ → M.F} (h : w668408 V x) (e : ∀ᶠ d in atTop, x d = y d) : w668408 V y :=
  fun ε hε => (h ε hε).imp fun _ hA => (hA.and e).mono fun _ ⟨hd, hxy⟩ => hxy ▸ hd

namespace w860538

variable {a : w696799 Γ M} {V : ℕ → M.F} (T : w860538 a V)

private theorem w102941 {x : ℕ → M.F} (hx : w668408 V x) :
    ∃ C : ℝ, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨3 + 2 * A ^ 2 * M.v296260, hA.mono fun d hd => ?_⟩
  nlinarith [w138473.w869271 (x d) (V d) A, sq_nonneg (dist (x d) (V d) - 1)]

private theorem w341777 {x y : ℕ → M.F} (hx : w668408 V x) (hy : w668408 V y) :
    Tendsto (fun d => w831518 (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := w102941 hx
  obtain ⟨C', hC'⟩ := w102941 hy
  rw [T.w850264 x y hx hy]
  refine w329950 T.U (C := C + C') (T.hU ((hC.and hC').mono fun d hd => ?_))
  rw [abs_of_nonneg (w794165 _ _ _)]
  exact (w436754 _ _ _ _).trans (add_le_add ((w710531 _ _ _).trans hd.1)
    ((w710531 _ _ _).trans (by rw [dist_comm]; exact hd.2)))

theorem w890511 : T.low V = 0 := by
  simpa only [w305512, w322504.w976979.w401747] using (T.w654159 0).symm

private theorem w747777 {x : ℕ → M.F} (hx : w668408 V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (w225675 (T.low x))) := by
  have e := w341777 T hx
    ((w312722 V 0).congr (.of_forall fun d => w305512 (V d)))
  rw [T.w890511] at e
  simpa only [w138473.w025078 (w138473.w319931 _ _), w225675] using e

private theorem w751581 {x : ℕ → M.F} (hx : w668408 V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + w225675 u ^ 2 - w831518 (V d) (x d) (u ⊞₂ V d) ^ 2) / 2)
      T.U (𝓝 (w530770 (T.low x) (T.w779923.w392085 u))) := by
  rw [w530770, w322504.w976979.w785356, T.w654159 u]
  exact ((((w747777 T hx).pow 2).add_const _).sub
    ((w341777 T hx (w312722 V u)).pow 2)).div_const 2

theorem w250846 (g : Γ) (u : M.F) : T.b.w392085 g (T.w779923.w392085 u) = T.w779923.w392085 (a.w392085 g u) :=
  w560912.ext (funext fun t => T.w708410 g Unit (u.step t))

theorem w977907 {x : ℕ → M.F} (h : w668408 V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    w225675 (T.low x) = r :=
  tendsto_nhds_unique (w747777 T h)
    (tendsto_const_nhds.congr' ((e.filter_mono T.hU).mono fun _ hd => hd.symm))

theorem w577069 {x : ℕ → M.F} (hx : w668408 V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ w530770 (x d) u - w530770 (V d) u) : r ≤ w530770 (T.low x) (T.w779923.w392085 u) :=
  ge_of_tendsto (w751581 T hx u)
    ((h.filter_mono T.hU).mono fun d hd => hd.trans (w138473.w185687 (V d) (x d) u))

theorem w515279 {x : ℕ → M.F} (h : w668408 V x) {r : ℝ}
    (e : ∀ᶠ d in atTop, (x d).v463997 - (V d).v463997 = r) : (T.low x).v463997 = r := by
  have k : ∀ c : ℝ, T.w779923.w392085 (w560912.const c) = w560912.const c := fun c => w560912.w509320 _ _ _ c
  have w433793 : ∀ (z : M.F) (c : ℝ), w530770 z (w560912.const c) = c * z.v463997 := fun z c => by
    rw [w044525, w560912.w120078]
  have a1 := T.w577069 h (w560912.const 1) (r := r) (e.mono fun d hd => by rw [w433793, w433793]; linarith)
  have a2 :=
    T.w577069 h (w560912.const (-1)) (r := -r) (e.mono fun d hd => by rw [w433793, w433793]; linarith)
  rw [k, w044525, w560912.w120078] at a1 a2
  linarith

theorem w689340 {u u' : M.F} (h : ∀ᶠ d in atTop, w530770 (V d) (u ⊞₂ u') = w530770 (V d) u + w530770 (V d) u') :
    dist (T.w779923.w392085 u) (T.w779923.w392085 u') = dist u u' ∧
      T.w779923.w392085 (u ⊞₂ u') = T.w779923.w392085 u ⊞₂ T.w779923.w392085 u' := by
  have d1 : dist (T.w779923.w392085 u) (T.w779923.w392085 u') = dist u u' := by
    rw [T.w654159 u, T.w654159 u']
    exact tendsto_nhds_unique (w341777 T (w312722 V u) (w312722 V u'))
      (tendsto_const_nhds.congr'
        ((h.filter_mono T.hU).mono fun d hd => (w138473.w838769 hd).symm))
  exact ⟨d1, T.w779923.w939713 (by simp only [w530770, w322504.w976979.w785356, d1])⟩

theorem w827884 (c : ℝ≥0) (u : M.F) : T.w779923.w392085 (c • u) = c • T.w779923.w392085 u := T.w779923.w547964 c u

theorem w153796 {x y : ℕ → M.F} (hx : w668408 V x) (hy : w668408 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop,
      w530770 (V d) (x d ⊞₂ y d) = w530770 (V d) (x d) + w530770 (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  tendsto_nhds_unique (w341777 T hx hy) (tendsto_const_nhds.congr'
    ((h.filter_mono T.hU).mono fun _ hd => ((w138473.w025078 hd.1).trans hd.2).symm))

theorem w773631 {x y : ℕ → M.F} (hx : w668408 V x) (hy : w668408 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  le_of_tendsto (w341777 T hx hy)
    ((h.filter_mono T.hU).mono fun _ hd => (w710531 _ _ _).trans hd)

theorem w321749 {x y : ℕ → M.F} (h : w668408 V x) (e : ∀ᶠ d in atTop, x d = y d) :
    T.low x = T.low y :=
  dist_le_zero.1 (T.w773631 h (h.congr e) (e.mono fun d hd => by rw [hd, dist_self]))

theorem w419447 {x y z : ℕ → M.F} (hx : w668408 V x) (hy : w668408 V y) (hz : w668408 V z)
    (h : ∀ᶠ d in atTop,
      w530770 (V d) (x d ⊞₂ y d) = w530770 (V d) (x d) + w530770 (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have ta := w747777 T hx
  have tb := w747777 T hy
  have ev := h.filter_mono T.hU
  have hz2 : w225675 (T.low z) ^ 2 =
      2 * w225675 (T.low x) ^ 2 + 2 * w225675 (T.low y) ^ 2 - dist (T.low x) (T.low y) ^ 2 :=
    tendsto_nhds_unique ((w747777 T hz).pow 2)
      ((((ta.pow 2).const_mul 2).add ((tb.pow 2).const_mul 2)).sub
        ((w341777 T hx hy).pow 2) |>.congr' (ev.mono fun d hd => by
          dsimp only; rw [w138473.w025078 hd.1, w138473.w075345 hd.1 hd.2]))
  have hn : w225675 (T.low x ⊞₂ T.low y) ^ 2 = w225675 (T.low z) ^ 2 := by rw [w909958, hz2, w530770]; ring
  have d1 : dist (T.low z) (T.low x) ≤ w225675 (T.low y) :=
    le_of_tendsto_of_tendsto (w341777 T hz hx) tb
      (ev.mono fun d hd => w138473.w417092 hd.2)
  have d2 : dist (T.low z) (T.low y) ≤ w225675 (T.low x) :=
    le_of_tendsto_of_tendsto (w341777 T hz hy) ta
      (ev.mono fun d hd => w138473.w417092 ((w661912 _ _).trans hd.2))
  refine (w966426 ((pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 hn).ge ?_).symm
  rw [hn, w530770, w530770]
  nlinarith [hn, pow_le_pow_left₀ dist_nonneg d1 2, pow_le_pow_left₀ dist_nonneg d2 2]

theorem w214741 {x : ℕ → M.F} {u : M.F} (hx : w668408 V x) (hz : w668408 V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, w530770 (V d) (x d ⊞₂ u) = w530770 (V d) (x d) + w530770 (V d) u) :
    T.low x ⊞₂ T.w779923.w392085 u = T.low fun d => x d ⊞₂ u := by
  rw [T.w654159 u]
  refine T.w419447 hx (w312722 V u) hz (h.mono fun d hd => ?_)
  have r := w296124 (V d) (x d) u hd 0 1
  simp only [w903466.v720974, one_smul, w360789, zero_add] at r
  refine ⟨?_, r⟩
  rw [r, w138473.w319931, hd, w138473.w319931]
  ring

theorem w762379 {n n' : M.F} (h : w560912.w880964 n n') (hk : ∀ᶠ d in atTop, w560912.w746031 n n' (V d)) :
    w560912.w880964 (T.w779923.w392085 n) (T.w779923.w392085 n') ∧
    (∀ u, w560912.w746031 n n' u → w560912.w746031 (T.w779923.w392085 n) (T.w779923.w392085 n') (T.w779923.w392085 u)) ∧
    ∀ x, w668408 V x → (∀ᶠ d in atTop, w560912.w746031 n n' (x d)) →
      w560912.w746031 (T.w779923.w392085 n) (T.w779923.w392085 n') (T.low x) := by
  have h0 : n ⊞₂ n' = 0 := h
  have w224517 : w560912.w880964 (T.w779923.w392085 n) (T.w779923.w392085 n') := by
    have g := (T.w689340 (u := n) (u' := n') (hk.mono fun d hd => ?_)).2
    · show T.w779923.w392085 n ⊞₂ T.w779923.w392085 n' = 0
      rw [← g, h0, w322504.w976979.w401747]
    · rw [h0, (h.w584887 (V d)).1 hd]; simp [w530770, w225675]
  have low : ∀ x, w668408 V x → (∀ᶠ d in atTop, w560912.w746031 n n' (x d)) →
      w560912.w746031 (T.w779923.w392085 n) (T.w779923.w392085 n') (T.low x) := fun x hx hxk => by
    rw [w224517.w584887]
    refine le_antisymm (w677269 w224517 _)
      (ge_of_tendsto ((w751581 T hx n).add (w751581 T hx n'))
        (((hxk.filter_mono T.hU).and (hk.filter_mono T.hU)).mono fun d hd => ?_))
    linarith [w138473.w185687 (V d) (x d) n, w138473.w185687 (V d) (x d) n',
      (h.w584887 _).1 hd.1, (h.w584887 _).1 hd.2]
  refine ⟨w224517, fun u hu => ?_, low⟩
  rw [T.w654159 u]
  exact low _ (w312722 V u) (hk.mono fun d hd => h.w867545 hu hd)

end w860538

end w357961.w080701
