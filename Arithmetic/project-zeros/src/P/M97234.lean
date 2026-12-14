module

public import P.M83083
public import P.M40657
public import P.M79256
public import P.M34779
public import P.M98724
public import P.M19620
public import P.M27767
public import P.M03472
public import P.M68071
public import P.M28661
public import P.M62551
public import P.M72875
public import P.M74183
public import P.M67268
public import P.M17602

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w595988
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w735453

theorem w847754 (E : w541013 L) {Γ σ : Type} (Z : w131897 → Γ) (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, w357961.w080701.v050344 Z (u i) ∧ w521195 (u i)) :
    w357961.w080701.v050344 Z (w381257 s u) ∧ w521195 (w381257 s u) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [w357961.w080701.w093033]
    exact congrArg (w381257 s) (funext fun i => (hu i).1 g hg)
  · unfold w381257
    generalize s.toList = l
    induction l with
    | nil => exact (w883580.Field.v690086.w061133.v643380 E.w.tov166225 Z).2
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact (w883580.Field.Ext.w038301 E.w.tov166225.toExt).2.1 _ _ (hu i).2 ih

theorem w511164 (E : w541013 L) (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q)
    (hres : ∀ j, Loc (E.v163401 (j + 1) X) ∧ w704569 (E.v163401 (j + 1) X) X) :
    (E.v911147 σ r X).v463997 = 0 ∧ w357961.w080701.v050344 X (E.v911147 σ r X) ∧ w521195 (E.v911147 σ r X) := by
  have hpp : ∀ j, w883580.Field.v690086.w950391 E.w.tov166225 ((σ j - σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) X)) :=
    fun j => (w883580.Field.v690086.w690848 (hres j).1).smul _
  refine ⟨?_, w847754 E X _ _ fun j => ⟨?_, (hpp j).w252960⟩⟩
  · unfold w541013.v911147
    rw [w883580.Field.v690086.w586851]
    exact Finset.sum_eq_zero fun j _ => (hpp j).w745794
  · intro g hg
    rw [smul_comm g, ((w357961.w080701.w866599 (hres j).1).mono (hres j).2) g hg]

theorem w496440 (E : w541013 L) {q : ℕ} (X : w131897 → w778835 E.w.D q) (hX : Loc X) (k : ℕ) :
    Loc (E.v163401 k X) ∧ w704569 (E.v163401 k X) X := by
  refine ⟨hX.comp fun x => w909024 (E.w.v072991 1) (E.P ^ k) (w136914 (E.w.v072991 1) x), fun ω ω' h => ?_⟩
  show w909024 (E.w.v072991 1) (E.P ^ k) (w136914 (E.w.v072991 1) (X ω)) = w909024 (E.w.v072991 1) (E.P ^ k) (w136914 (E.w.v072991 1) (X ω'))
  rw [h]

theorem w698093 (E : w541013 L) (F : E.w168529)
    (hres : ∀ j, Loc (E.v163401 (j + 1) F.X.w110366) ∧ w704569 (E.v163401 (j + 1) F.X.w110366) F.X.w110366) :
    F.σ 0 * H F.X.V ≤ E.S.b (w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) := by
  have hU := F.X.w405995
  have w911548 : w369767 F.X.w110366 := w357961.w080701.w063112.w812984 hU
  have hV : w369767 F.X.V := w357961.w080701.w063112.w812984 (w357961.w080701.w063112.w949131 hU)
  have w418712 : w357961.w080701.Indep F.X.w110366 F.X.V :=
    (w357961.w080701.w369767.v255836 hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have w161318 : w369767 (v908891 F.X.V F.X.w110366) :=
    w357961.w080701.w188164.w160262 (w357961.w080701.w181844.w291054 w911548 hV w418712)
  have w193832 : Loc F.X.V := hV.1
  have w732630 : 0 ≤ F.σ 0 := by
    have := F.w208730 (Nat.zero_le F.r)
    rw [F.w871329 F.r le_rfl] at this
    exact this
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  set y := w851296 E.w.W F.X.V with hy
  set x := E.v911147 F.σ F.r F.X.w110366 with hx
  obtain ⟨hxm, w941451, w254376⟩ := w511164 E F.σ F.r F.X.w110366 hres
  have w361864 : w883580.Field.v690086.w950391 E.w.tov166225 y := w883580.Field.v690086.w690848 w193832
  have w043907 : w357961.w080701.v050344 F.X.V y := w357961.w080701.w866599 w193832
  obtain ⟨u', hu', w339905, w431140, w012985⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w161318 t
  have hkx : w560912.w746031 (t • y) u' x := w012985 x w254376 w941451
  have w026327 : w560912.w746031 (t • y) u' y := w431140 y w043907
  have w815496 := w920300.w379801.w345585 E.S (w361864.smul t) hu' w339905 hkx w026327 hxm w361864.w745794
  have w584364 : F.w391006 = x ⊞₂ t • y := rfl
  rw [w584364, w815496]
  have hbase : w530770 y x ≤ E.S.b y (E.S.v885041 x) := by
    have := (E.S.v485645.w429547 y x).1
    rwa [w883580.w738729 w361864.w745794, w883580.w738729 hxm] at this
  have hyx : w530770 y x = 0 := by
    have h2 := w883580.Field.v690086.w061133.w833850 E.w.tov166225 w418712 (a := x) (a' := 0) (b := 0) (b' := y)
      ⟨w941451, w254376⟩ (w883580.Field.v690086.w061133.v643380 E.w.tov166225 F.X.w110366)
      (w883580.Field.v690086.w061133.v643380 E.w.tov166225 F.X.V) ⟨w043907, w361864.w252960⟩
    rw [w903466.w044525]
    simpa using h2
  have w315725 : w530770 y (t • y) = F.σ 0 * H F.X.V := by
    rw [w903466.w659468, w903466.w206583, hy, w357961.w080701.w761826 w193832, ht, Real.coe_toNNReal _ w732630]
  linarith

end w735453

theorem w322587 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.w751549.le (inv_nonneg.2 (pow_pos w019127 k).le)
  have := w735453.w698093 E F fun j =>
    w735453.w496440 E F.X.w110366 (w357961.w080701.w063112.w812984 F.X.w405995).1 (j + 1)
  linarith

end w920300.w541013.w595988

end
