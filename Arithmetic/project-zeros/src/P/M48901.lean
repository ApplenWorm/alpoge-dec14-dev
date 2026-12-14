module

public import P.M44720
public import P.M07125
import P.M26448
import P.M08945

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → w921064 p := (w435568 ι).choose
structure v981940 (ι : ℕ ↪ ℕ) (S T : w456370 K (w921064 p)) where
  E : Ext S T
  E' : Ext S (T.v163401 (w121142 p ι))
  w529857 : ∀ x y t, (∀ᶠ n in atTop, w530770 (S.src.a.w392085 (approx p ι n) x) y = t) →
    w530770 (E'.i.w392085 x) (E.i.w392085 y) = t
  w815992 : ∀ x y t, (∀ᶠ n in atTop, w530770 (S.tgt.a.w392085 (approx p ι n) x) y = t) →
    w530770 (E'.i'.w392085 x) (E.i'.w392085 y) = t
private theorem w349758 {M Ω : w322504.{0} K} (U : w335341 (hyperfilter ℕ) (fun _ => M) Ω) (one : M.v296260 = 1)
    {x : ℕ → M.F} (hx : v970510 (hyperfilter ℕ) (N := fun _ => M) x) (y : M.F) {t : ℝ}
    (h : ∀ᶠ n in atTop, w530770 (x n) y = t) : w530770 (U.lim x) (U.lim fun _ => y) = t :=
  tendsto_nhds_unique (U.w826453 (fun _ => one) hx (v970510.const y))
    (tendsto_const_nhds.congr' (Eventually.mono (Nat.hyperfilter_le_atTop h) fun _ e => e.symm))
theorem w083346 (ι : ℕ ↪ ℕ) (S : w456370 K (w921064 p)) : ∃ T, Nonempty (v981940 ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := w196043 (hyperfilter ℕ) S
  have hc (g : w921064 p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      approx p ι n * g * (approx p ι n)⁻¹ = w121142 p ι g := Nat.hyperfilter_le_atTop
        ((w435568 ι).choose_spec.2.2.1 g)
  obtain ⟨j, hj⟩ := w082983.w050913 ⟨E.U, E.act⟩ (approx p ι) (w121142 p ι) hc
  obtain ⟨j', hj'⟩ := w082983.w050913 ⟨E.U', E.act'⟩ (approx p ι) (w121142 p ι) hc
  refine ⟨T, ⟨E.toExt, ⟨j, j', fun x => ?_⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · change T.d.w392085 (j.w392085 x) = j'.w392085 (S.d.w392085 x)
    rw [(hj x).2, E.w370537 (hj x).1, (hj' _).2]
    simp only [w202324.w861383]
  · show w530770 (j.w392085 x) _ = t
    rw [(hj x).2, E.w555642]; exact w349758 E.U S.src.one (hj x).1 y h
  · show w530770 (j'.w392085 x) _ = t
    rw [(hj' x).2, E.w153684]; exact w349758 E.U' S.tgt.one (hj' x).1 y h
section w076759
variable {ι : ℕ ↪ ℕ} {O P : v011500 K (w921064 p)} (i : w024512 O.a P.a)
  (j : w024512 O.a (P.a.comp (w121142 p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, w530770 (O.a.w392085 (approx p ι n) x) y = t) → w530770 (j.w392085 x) (i.w392085 y) = t)
include h
private theorem w322617 {x y} (e : ∀ᶠ n in atTop, O.a.w392085 (approx p ι n) x = y) :
    j.w392085 x = i.w392085 y := by
  obtain ⟨n, hn⟩ := e.exists
  have hxy : w530770 (j.w392085 x) (i.w392085 y) = w530770 y y := h x y _ (e.mono fun m hm => by rw [hm])
  have hx : w530770 (j.w392085 x) (j.w392085 x) = w530770 y y :=
    (w314965 _ _ x x).trans (hn ▸ (w314965 _ _ x x).symm)
  have hy : w530770 (i.w392085 y) (i.w392085 y) = w530770 y y := w314965 _ _ y y
  simp only [w530770, dist_self] at hx hy hxy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
private theorem w867067 (X : v287062 O.a) : (X.w386463 j).Eqv ((X.w386463 i).v163401 ι) := by
  refine ⟨w322617 i j h ?_, w322617 i j h ?_⟩ <;> unfold approx
  · filter_upwards [(w435568 ι).choose_spec.1 (e p 0)] with n hn
    rw [X.w062493 _ _ (v107074 0), hn]
  · filter_upwards [(w435568 ι).choose_spec.2.1 _ (w689043 (p := p) 0)] with n hn
    rw [X.w985462 _ _ (w689043 0)]
    exact congrArg X.H hn
end w076759
private theorem w104253 {M : w322504.{0} K} (a : w696799 G M) (g : G) (x y : M.F) :
    w530770 (a.w392085 g x) y = w530770 x (a.w392085 g⁻¹ y) := by
  conv_lhs => rw [← a.w312175 y, ← mul_inv_cancel g, a.w444935]
  exact w314965 _ _ x _
namespace v981940
variable {ι : ℕ ↪ ℕ} {S T : w456370 K (w921064 p)} (σ : v981940 ι S T)
theorem v048702 (X : v287062 S.src.a) : (X.w386463 σ.E'.i).Eqv ((X.w386463 σ.E.i).v163401 ι) :=
  w867067 σ.E.i σ.E'.i σ.w529857 X
theorem w130443 (X : v287062 S.tgt.a) : (X.w386463 σ.E'.i').Eqv ((X.w386463 σ.E.i').v163401 ι) :=
  w867067 σ.E.i' σ.E'.i' σ.w815992 X
theorem w625158 (X : v287062 S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, w864331 p n v = 0 → w736061 p ψ → ψ v ≠ 0 → w560912.w911999 (X.F v) (X.H ψ) A) (v ψ)
    (w573381 : w864331 p (ι n) v = 0) (hψ : w736061 p ψ) (h' : ψ v ≠ 0) :
    w560912.w911999 ((X.w386463 σ.E.i).F v) ((X.w386463 σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have zero : ∀ᶠ m in atTop, w530770 (S.src.a.w392085 (approx p ι m) (w560912.v777704 A)) (X.F v) = 0 ∧
      w530770 (S.src.a.w392085 (approx p ι m) (w560912.v777704 A)) (X.H ψ) = 0 := by
    unfold approx
    filter_upwards [(w435568 ι).choose_spec.2.1 _ (w689043 (p := p) n)] with m hm
    generalize (w435568 (p := p) ι).choose m = g at hm ⊢
    have w961853 : v ≠ 0 := fun e => h' (by rw [e, map_zero])
    have hw : w864331 p n ((g⁻¹ : w921064 p).1 v) = 0 := by
      change w246182 g (w864331 p n) v = 0
      rw [hm, w404810, w573381]
    have hw' : w246182 g⁻¹ ψ ((g⁻¹ : w921064 p).1 v) ≠ 0 := by
      change ψ ((g⁻¹ : w921064 p).1.symm ((g⁻¹ : w921064 p).1 v)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
    rw [w104253, w104253, X.w062493 _ _ w961853, X.w985462 _ _ hψ]
    exact X.w901310 (.inr (w689043 n)) h hw (hψ.w246182 _) hw'
  have hA : w560912.v777704 (σ.E'.i.hom.app Unit A) = σ.E'.i.w392085 (w560912.v777704 A) := (w778365 _ _ A).symm
  change w530770 _ (σ.E.i.w392085 _) + w530770 _ (σ.E.i.w392085 _) = 0
  rw [hA, σ.w529857 _ _ _ (zero.mono fun _ e => e.1),
    σ.w529857 _ _ _ (zero.mono fun _ e => e.2), add_zero]
end v981940
def w024512.v496864 {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
    (i : w024512 (a.comp (v918804 p)) b) : w024512 a (b.comp (v918804 p)) where
  hom := i.hom
  w553964 := i.w553964
  w163620 g ι _ S := by
    have h := i.w163620 (v918804 p g) ι S
    simp only [w696799.comp, w867115] at h
    exact h
def Ext.v496864 {S T : w456370 K (w921064 p)} (E : Ext (S.v163401 (v918804 p)) T) : Ext S (T.v163401 (v918804 p)) :=
  ⟨E.i.v496864, E.i'.v496864, E.comm⟩
theorem w630060 (O : v011500 K G) (V : O.M.F) (hV : ∀ g, O.a.w392085 g V = V) :
    ∃ (O' : v011500 K G) (c : w202324 O.a O'.a) (V' : O'.M.F),
      w322504.w344565 c.tow976979 V V' ∧ ∀ g, O'.a.w392085 g V' = V' :=
  w000164.w630060 O V hV
theorem w871867 {M N : w322504.{0} K} {c : w322504.w976979 M N} {V V'} (h : w322504.w344565 c V V')
    {x x' : M.F} (ho : w560912.w880964 x x') (hk : w560912.w746031 x x' V) : w560912.w880964 (c.w392085 x) (c.w392085 x') ∧
      w560912.w746031 (c.w392085 x) (c.w392085 x') (c.w392085 V) ∧ w560912.w746031 (c.w392085 x) (c.w392085 x') V' :=
  w000164.w871867 h ho hk
theorem w690321 (S : w456370 K G) (b b' : S.src.M.F) (h : w560912.w880964 (S.d.w392085 b) (S.d.w392085 b'))
    (hb : ∀ g, S.src.a.w392085 g b = b) (hb' : ∀ g, S.src.a.w392085 g b' = b') :
    ∃ (T : w456370 K G) (E : Ext S T) (c : w202324 S.src.a T.src.a),
      w322504.w344565 c.tow976979 b (E.i.w392085 b') ∧ (∀ x, w560912.w746031 b b' x → c.w392085 x = E.i.w392085 x) ∧
      ∀ x, w530770 (S.d.w392085 x) (S.d.w392085 b) ≤ w530770 x b → w560912.w746031 (S.d.w392085 b) (S.d.w392085 b') (S.d.w392085 x) →
        T.d.w392085 (c.w392085 x) = E.i'.w392085 (S.d.w392085 x) :=
  w000164.w690321 S b b' h hb hb'
theorem v480167 (O : ℕ → v011500 K G) (d : ∀ n, w202324 (O n).a (O (n + 1)).a) :
    ∃ (Ω : v011500 K G) (l : ∀ n, w202324 (O n).a Ω.a),
      (∀ n x, (l (n + 1)).w392085 ((d n).w392085 x) = (l n).w392085 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).w392085 (x m) ∧ y (m + 1) = (d m).w392085 (y m) ∧ w530770 (x m) (y m) = t) →
        w530770 ((l n).w392085 (x n)) ((l n).w392085 (y n)) = t :=
  w082983.v480167 O d
theorem w811712 (S : ℕ → w456370 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : w456370 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  w082983.w811712 S E

end w357961.w080701
