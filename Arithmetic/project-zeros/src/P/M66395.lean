module
public import P.M31020
public import P.M57454
public import P.M33499
public import P.M31794
public import P.M05742
public import P.M75316
public import P.M95453
public import P.M62551
public import P.M50030

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

namespace w562218

theorem w833748 : DependsOn (v558972 (p := p) ι r) ((w490805 (p ^ (0 + 1)) ι (r + 1) : Finset v642603) : Set v642603) := by
  intro ω ω' h
  funext l
  exact w108994 (p := p) (m := 0) (ι := ι) (l := (l : ℕ))
    (I := w490805 (p ^ (0 + 1)) ι (r + 1)) (Finset.mem_image.2 ⟨l, Finset.mem_range.2 l.isLt, rfl⟩) h

theorem w536067 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) (v : v617641) :
    w964890 (w490805 (p ^ (0 + 1)) ι (r + 1)) (v749107 S U lam ι r v) := by
  have h1 : w964890 (w490805 (p ^ (0 + 1)) ι (r + 1)) (w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v) :=
    v050344.w658189 (w119199 S (w100935 hW hUo hUI) w885789 v) w833748
  have h2 := (S.w358224 (ι := ι) w112801 0 (r + 1)).2.2
  exact (w070183 _).1.box _ h1 _ ((w070183 _).1.smul _ _ h2)

theorem w859194 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) (v : v617641) :
    w521195 (v749107 S U lam ι r v) := by
  obtain ⟨w339905, hN, hL⟩ := S.w358224 (ι := ι) w112801 0 (r + 1)
  have w811480 : w964890 (w490805 (p ^ (0 + 1)) ι (r + 1)) (S.w975828 (w868153 U) ι (low p 0 (r + 1))) :=
    w816222.w280326 S w112801.pf le_rfl
  have w830813 : w521195 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) := by
    rw [w816222.w267166 S w112801.pf]
    exact (w816222.w122478 (fun l => w816222.w182975 S w112801.pf (w816222.w575947 l)) (r + 1)).1
  exact (w524001 (w352282.w309608 w339905) ⟨hN, ⟨_, hL⟩⟩ ⟨w830813, ⟨_, w811480⟩⟩
    (w328026 S (w100935 hW hUo hUI) w885789 v) (w415094 S hW hUo hUI w112801 v) _).1

end w562218

open w562218 in
theorem w043260 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    {u v : v617641} (huv : v617641.v500975 p u ≠ v617641.v500975 p v) {y : W.M.F}
    (hy : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w932892 W y) :
    w560912.w746031 (v749107 S U lam ι r u) (v749107 S U lam ι r v) y :=
  (w838467 (w852526 S hW hUo hUI w112801 huv)
    ⟨w859194 S hW hUo hUI w112801 u, w352282.w078698.2 (w536067 S hW hUo hUI w112801 u)⟩
    ⟨w859194 S hW hUo hUI w112801 v, w352282.w078698.2 (w536067 S hW hUo hUI w112801 v)⟩ hy).1

end w920300.w047857.w204877
