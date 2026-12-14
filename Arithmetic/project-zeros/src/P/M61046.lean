module
public import P.M87529
public import P.M29038
public import P.M16781
public import P.M27275
public import P.M30762
public import P.M29295
public import P.M75375

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

def w068121 (v : w702044 p) : GL (Fin 2) (w702044 p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two_of])

def w229661 (c : Fin (r + 1) → ℕ → ℝ≥0) : W.M.F := w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 ι r α ω) 1

structure w752289 (ξ : w672285 W (m + 1)) (c : Fin (r + 1) → ℕ → ℝ≥0) (η : w250134 p W.M) : Prop where
  w361703 : η.w106031
  fib : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 →
    η.v892529 ((s : w702044 p) : OnePoint (w702044 p)) = ξ (w223371 ι r) (w846005 r (WittVector.teichmuller p (s : w702044 p))) (v133105 (m + 1) c)
  w175322 : w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) (w225003 hφ (X := X) r).up η =
    -w530770 (w225003 hφ (X := X) r).w807418 (w229661 (U := U) (m := m) S ι c)
  w171322 : w628217.v748064 OnePoint.infty (w225003 hφ (X := X) r).w807418 η = -w530770 (w225003 hφ (X := X) r).up (w229661 (U := U) (m := m) S ι c)
  dg : η.v201174 ≤ -w530770 (w225003 hφ (X := X) r).up (w229661 (U := U) (m := m) S ι c) - w530770 (w225003 hφ (X := X) r).w807418 (w229661 (U := U) (m := m) S ι c)

theorem w483057 (hr : 1 ≤ r) (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c) :
    ∃ η : w250134 p W.M, w752289 S ι hφ (X := X) (U := U) ξ c η := by
  have hκ : 0 < w025060 p (w868153 U) (w868153 U) := ok.pos
  have h1 : (w285353 r) 1 = 1 := by
    unfold w285353
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hk : -w285353 r ≠ 0 := by
    intro h
    have h' := congrArg (fun f : ℕ →₀ ℤ => f 1) h
    simp [Finsupp.neg_apply, h1] at h'
  have hat : ∀ a, (w225003 hφ (X := X) r).up.v008408 {a} = 0 := fun a => by
    show (w322504.w842033 φ (hφ Unit) (X.v945348 (-w285353 r)).up).v008408 {a} = 0
    rw [w322504.w186187]
    exact w920300.w047857.w345092 X hκ hk a
  obtain ⟨w070485, w070265⟩ := w755675.w555384 S ι hφ (r := r) hU hUI ok hX
  obtain ⟨η, hfin, w423081, h0, hinf, w375690⟩ := w920300.w047857.w703451 (N := w225003 hφ (X := X) r) hat w070485 w070265
    (w755675.w049334 S ι hU hUI hc) (w755675.w942285 S ι hφ hU hUI ok hX hc)
    (fun s => ξ (w223371 ι r) (w846005 r (WittVector.teichmuller p s)) (v133105 (m + 1) c))
    (fun s => w799971 S ι hφ hU hUI ok hξ hX hc s)
  exact ⟨η, hfin, fun s hs => w423081 s (Units.ne_zero s) hs, h0, hinf, w375690⟩

end w920300.w047857.w365845
