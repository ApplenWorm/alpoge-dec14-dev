module

public import P.M19597
public import P.M44720

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w000164
open w903466 v767560
variable {K : Type} [Field K] {G : Type} [Group G]

section w510657
variable {M : w322504.{0} K} {b b' : M.F} {c : ℕ → w904492.v174840 M} (hc : ∀ n, w195637 b b' (n + 1) (c n))
include hc

theorem w466886 : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.v296260)).add (w560912.w829514 b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).v591684 n.succ_ne_zero) lim

theorem w497803 (h : w560912.w880964 b b') (x : M.F) :
    Tendsto (fun n => w530770 ((c n).w954380.w392085 x) b) atTop (𝓝 (w530770 x b)) ∧
      Tendsto (fun n => w530770 ((c n).w954380.w392085 x) b') atTop (𝓝 (-w530770 x b)) := by
  have lim := (w466886 hc).const_mul (2 * w225675 x)
  rw [mul_zero] at lim
  have w596958 : ∀ n, |w530770 ((c n).w954380.w392085 x) b - w530770 x b| ≤ 2 * w225675 x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |w530770 ((c n).w954380.w392085 x) b' - -w530770 x b| ≤ 2 * w225675 x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (w366186 ((c n).w954380.w392085 x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (w366186 ((c n).w954380.w392085 x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (w366186 x (δ • (c n).z) b)
    have h₄ := (((c n).w224517.smul δ).w584887 _).1 ((c n).w224517.w305559 (w379489 (c n) x) δ)
    have h₅ : w530770 ((c n).w954380.w392085 x) (δ • (c n).z) = w530770 x (δ • (c n).z) := by
      rw [w659468, w659468, (c n).w693109]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).w954380.w785356] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (w596958 n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (w596958 n).2) lim)⟩

theorem w540916 (h : w560912.w880964 b b') {N : w322504.{0} K} {g : w322504.w976979 M N} {V' : N.F} (hg : w322504.w344565 g b V')
    (n : ℕ) (x y : M.F) : dist (g.w392085 x) (g.w392085 y) ≤ dist ((c n).w954380.w392085 x) ((c n).w954380.w392085 y) := by
  obtain rfl := w592801 hg h
  have factor := fun w => (hc n).w593536 n.succ_ne_zero g hg.w224517 (hg.w360990 w).le (hg.w990904 w)
  rw [← factor x, ← factor y]
  simpa using g.w178083.dist_le_mul _ _
end w510657

theorem w402005 {M N P : w322504.{0} K} {g : w322504.w976979 M N} {D : w322504.w976979 M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : w322504.w344565 g V V') (w224517 : w560912.w880964 (D.w392085 V) W) (w990904 : ∀ x, w560912.w746031 (D.w392085 V) W (D.w392085 x))
    (w360990 : ∀ x, w530770 (D.w392085 x) (D.w392085 V) = w530770 x V)
    (le : ∀ x y, dist (g.w392085 x) (g.w392085 y) ≤ dist (D.w392085 x) (D.w392085 y)) : w322504.w344565 D V W := by
  refine ⟨w224517, w990904, w360990, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.w392085 (r • V ⊞₂ w) = D.w392085 w ⊞₂ r • D.w392085 V := fun r w => by
    rw [w661912, D.w939713, D.w547964]
    rw [D.w547964, w659468, w659468, w360990]
  have ge : dist (D.w392085 x) (D.w392085 y) ≤ dist (g.w392085 x) (g.w392085 y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (w224517.smul r).w933315 (w224517.w305559 (w990904 x) r) (w224517.w305559 (w990904 y) r), ← box, ← box]
    simpa using D.w178083.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem w690321 (S : w456370 K G) (b b' : S.src.M.F) (h : w560912.w880964 (S.d.w392085 b) (S.d.w392085 b'))
    (hb : ∀ g, S.src.a.w392085 g b = b) (hb' : ∀ g, S.src.a.w392085 g b' = b') :
    ∃ (T : w456370 K G) (E : Ext S T) (c : w202324 S.src.a T.src.a), w322504.w344565 c.tow976979 b (E.i.w392085 b') ∧
      (∀ x, w560912.w746031 b b' x → c.w392085 x = E.i.w392085 x) ∧
      ∀ x, w530770 (S.d.w392085 x) (S.d.w392085 b) ≤ w530770 x b → w560912.w746031 (S.d.w392085 b) (S.d.w392085 b') (S.d.w392085 x) →
        T.d.w392085 (c.w392085 x) = E.i'.w392085 (S.d.w392085 x) := by
  have ho : w560912.w880964 b b' := w350751 S.d.tow976979 h
  choose c hc using fun n : ℕ => w362411 ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := w196043 (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.v296260 = 1 := fun _ => S.src.one
  obtain ⟨D, w779923, w392085⟩ := E.U.w209083 one Set.univ univ_mem fun n _ => (c n).w954380
  have w983705 := fun x => (w392085 x (fun n => (c n).w954380.w392085 x) fun _ _ => rfl).1
  have lim := fun x => (w392085 x (fun n => (c n).w954380.w392085 x) fun _ _ => rfl).2
  have w163620 : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.w779923 ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.w779923 ι A) := fun g ι _ A => by
    rw [w779923 ι A _ fun _ _ => rfl, E.act]
    symm
    refine (w779923 ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).v144756 ho S.src.a g (hb g) (hb' g)
    exact (w643814 (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, w560912.w746031 b b' x → D.w392085 x = E.i.w392085 x := fun x hx => by
    rw [lim, E.w555642]
    exact congrArg _ (funext fun n => w995140 (c n) ((hc n).w990904 x hx))
  have prod : ∀ x, w530770 (D.w392085 x) (E.i.w392085 b) = w530770 x b ∧ w530770 (D.w392085 x) (E.i.w392085 b') = -w530770 x b := fun x => by
    rw [lim, E.w555642, E.w555642]
    exact ⟨tendsto_nhds_unique (E.U.w826453 one (w983705 x) (v970510.const b))
        ((w497803 hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.w826453 one (w983705 x) (v970510.const b'))
        ((w497803 hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have w224517 : w560912.w880964 (E.i.w392085 b) (E.i.w392085 b') := (w253856 _ _).2 ho
  rw [← fix b ho.w472739] at prod w224517
  obtain ⟨N, g, V', hg⟩ := S.src.M.w528901 b
  refine ⟨T, E.toExt, ⟨D, w163620⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine w402005 hg w224517 (fun x => (w224517.w584887 _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.w844922 one (w983705 x) (w983705 y)) fun n => w540916 hc ho hg n x y
  · refine (congrArg T.d.w392085 (lim x)).trans ?_
    rw [E.w370537 (w983705 x), E.w153684]
    exact congrArg _ (funext fun n => (hc n).w593536 n.succ_ne_zero S.d.tow976979 h hip hx)

theorem w630060 (O : v011500 K G) (V : O.M.F) (hV : ∀ g, O.a.w392085 g V = V) :
    ∃ (O' : v011500 K G) (c : w202324 O.a O'.a) (V' : O'.M.F),
      w322504.w344565 c.tow976979 V V' ∧ ∀ g, O'.a.w392085 g V' = V' := by
  obtain ⟨N, d, V', a', w779923, w163620, fix, -⟩ := O.M.w066405 V ⟨O.a.tow696799, O.a.w553964⟩ hV
  exact ⟨⟨N, ⟨a'.tow696799, a'.w553964⟩, d.v296260.trans O.one⟩, ⟨d, w163620⟩, V', w779923, fix⟩

end w357961.w080701.w000164
