module
public import P.M46995
public import P.M00577
public import P.M18887
public import P.M50030
public import P.M62551
public import P.M95453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w082010
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → v617641}
theorem w561350 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    {a : w228079 r} (ha : w192414 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : v617641) :
    w560912.w746031 (S.w379132 (w868153 U) lam ι 0 (r + 1)) (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (w497057 S 1 a (w931268 ι r) w) := by
  have w825371 := (S.w358224 (ι := ι) w112801 0 (r + 1)).1
  have h1 := w920300.w150398.w617264 S (ι := ι) w112801 ha haU w
  have h2 := w920300.w150398.w165925 S (ι := ι) w112801 ha haU w
  have h3 := w825371.w572674 (w497057 S 1 a (w931268 ι r) w)
  refine w560912.w746031.symm ?_
  rw [w825371.w584887]
  change 0 ≤ w530770 (w497057 S 1 a (w931268 ι r) w) _ at h1 h2
  linarith

theorem w035148 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    {y : W.M.F} (hy : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w932892 W y) :
    w560912.w746031 (S.w379132 (w868153 U) lam ι 0 (r + 1)) (S.w975828 (w868153 U) ι (low p 0 (r + 1))) y := by
  obtain ⟨w339905, hN, hL⟩ := S.w358224 (ι := ι) w112801 0 (r + 1)
  have w811480 : w964890 (w490805 (p ^ (0 + 1)) ι (r + 1)) (S.w975828 (w868153 U) ι (low p 0 (r + 1))) :=
    w816222.w280326 S w112801.pf le_rfl
  have w830813 : w521195 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) := by
    rw [w816222.w267166 S w112801.pf]
    exact (w816222.w122478 (fun l => w816222.w182975 S w112801.pf (w816222.w575947 l)) (r + 1)).1
  exact (w838467 (w352282.w309608 w339905) ⟨hN, w352282.w078698.2 hL⟩ ⟨w830813, w352282.w078698.2 w811480⟩ hy).1

end w920300.w047857.w082010
