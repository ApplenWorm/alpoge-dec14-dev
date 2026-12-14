module
public import P.M61046
public import P.M28524
public import P.M79874
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import P.M12329
import P.M93186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857

namespace w850109

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem w733925 : w369767 fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω := by
  have h := w536483 (ι := ι) (1 : w234091 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
      fun ω α => w223371 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [w223371]
    rw [w151609.w981806]
  rwa [e] at h

omit [NeZero p] in
theorem w987195 (x : v608917 p) : w012146 (w846005 r x) := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix (w846005 r x)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, w507908, map_one]
    exact isUnit_one
  exact Matrix.linearIndependent_rows_of_isUnit unit

omit [NeZero p] in
theorem w486098 (v : ℤ) : (w846005 r v).map (Int.cast : ℤ → v608917 p) = w846005 r (v : v608917 p) := by
  ext i l
  simp [w846005, Matrix.map_apply]

omit [Fact p.Prime] [NeZero p] in
theorem w218004 {n : ℕ} (v : ℤ) (Z : Fin (r + 1) → ZMod (p ^ n)) (α : Fin (r + 1)) :
    w786356 (v : ZMod (p ^ n)) Z α = ∑ β, ((w846005 r v α β : ℤ) : ZMod (p ^ n)) * Z β := by
  simp [w786356, Matrix.mulVec, dotProduct, w846005]

omit [NeZero p] in
theorem w368769 (s : w702044 p) (v : ℤ) :
    (WittVector.teichmuller p s + ((v : ℤ) : v608917 p)).coeff 0 =
      (WittVector.teichmuller p (s + (v : w702044 p))).coeff 0 := by
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  congr 1
  exact map_intCast (WittVector.constantCoeff (p := p) (R := w702044 p)) v

omit [NeZero p] in
theorem w916568 [DecidableEq (w702044 p)] (v s : w702044 p) :
    w068121 v • (s : OnePoint (w702044 p)) = ((s + v : w702044 p) : OnePoint (w702044 p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [w068121, Matrix.GeneralLinearGroup.mkOfDetNeZero]

end w850109

open w850109

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem w989525 (hic : w948984 p (w908345 c U)) (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    {η : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ c η) {g : w328301} {v : ℤ}
    (hg : w205776 g (fun ω α => w223371 (m := m) ι r α ω) = fun ω => w786356 (v : ZMod (p ^ (m + 1))) ((fun ω α => w223371 (m := m) ι r α ω) ω)) :
    w628217.hom (W.act.hom g) (W.w610832 g Unit) η = w628217.w091073 (w068121 (v : w702044 p)) η := by
  have hunif := w733925 (p := p) (m := m) (r := r) ι
  have e : (fun ω α => ∑ β, ((w846005 r v α β : ℤ) : ZMod (p ^ (m + 1))) * w223371 (m := m) ι r β ω) =
      fun ω => w786356 (v : ZMod (p ^ (m + 1))) (fun α => w223371 (m := m) ι r α ω) := by
    funext ω α
    rw [w218004]
  have w315701 : w369767 fun ω α => ∑ β, ((w846005 r v α β : ℤ) : ZMod (p ^ (m + 1))) * w223371 (m := m) ι r β ω := by
    rw [e]
    exact w137077.w954222 hunif _
  have hL : (fun α => w205776 g (w223371 (m := m) ι r α)) =
      fun α ω => ∑ β, ((w846005 r v α β : ℤ) : ZMod (p ^ (m + 1))) * w223371 (m := m) ι r β ω := by
    funext α ω
    have h1 := congrFun (congrFun hg ω) α
    exact h1.trans (congrFun (congrFun e ω) α).symm
  have key : ∀ s : w702044 p, s ≠ 0 → s ≠ 1 → s + (v : w702044 p) ≠ 0 → s + (v : w702044 p) ≠ 1 →
      (w628217.hom (W.act.hom g) (W.w610832 g Unit) η).v892529 (s : OnePoint (w702044 p)) =
        (w628217.w091073 (w068121 (v : w702044 p)) η).v892529 (s : OnePoint (w702044 p)) := by
    intro s h0 h1 w918091 w860464
    rw [w628217.w884748, w628217.w154097, w916568]
    have e1 := hη.fib (Units.mk0 s h0) h1
    have e2 := hη.fib (Units.mk0 (s + (v : w702044 p)) w918091) w860464
    simp only [Units.val_mk0] at e1 e2
    rw [e1, e2]
    change g • ξ (w223371 ι r) (w846005 r (WittVector.teichmuller p s)) (v133105 (m + 1) c) = _
    rw [hξ.2.w163620 _ _ _ _ hunif (w987195 _), hL,
      hξ.2.pull (w223371 ι r) (w846005 r v) (w846005 r (WittVector.teichmuller p s)) _ hunif w315701 (w987195 _),
      w486098, w700195]
    exact w636973 S hU hUI ok hξ hc hic hunif (w368769 s v)
  haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
  set w403721 := w628217.hom (W.act.hom g) (W.w610832 g Unit) η with w512697
  set w001776 := w628217.w091073 (w068121 (v : w702044 p)) η with w887064
  have w000881 : ∀ᶠ s in Filter.cofinite, w403721.v892529 s = w001776.v892529 s := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p)),
      ((-(v : w702044 p) : w702044 p) : OnePoint (w702044 p)), ((1 - (v : w702044 p) : w702044 p) : OnePoint (w702044 p))} :
        Set (OnePoint (w702044 p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, w570428, w074350⟩ := hmem
      refine hs (key t (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])) (fun h => w570428 ?_) (fun h => w074350 ?_))
      · rw [eq_neg_of_add_eq_zero_left h]
      · rw [eq_sub_of_add_eq h]
  have w206190 : w530770 w403721 w001776 = w530770 w403721 w403721 :=
    tendsto_nhds_unique (w628217.w784594 (ξ := w403721) (η := w001776))
      ((w628217.w784594 (ξ := w403721) (η := w403721)).congr' (w000881.mono fun s hs => by
        show w530770 (w403721.v892529 s) (w403721.v892529 s) = w530770 (w403721.v892529 s) (w001776.v892529 s)
        rw [hs]))
  have w209487 : w530770 w403721 w001776 = w530770 w001776 w001776 :=
    tendsto_nhds_unique (w628217.w784594 (ξ := w403721) (η := w001776))
      ((w628217.w784594 (ξ := w001776) (η := w001776)).congr' (w000881.mono fun s hs => by
        show w530770 (w001776.v892529 s) (w001776.v892529 s) = w530770 (w403721.v892529 s) (w001776.v892529 s)
        rw [hs]))
  have hd : dist w403721 w001776 ^ 2 = 0 := by
    rw [v758105, ← w206583, ← w206583]
    linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

end w920300.w047857.w365845
