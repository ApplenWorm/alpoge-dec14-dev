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

namespace w324488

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

end w324488

open w324488

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem w408525 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {a a' : Fin (r + 1) → ℕ → ℝ≥0} (ha : w228431 (m + 1) a) (ha' : w228431 (m + 1) a') (w334065 : w948984 p (w908345 a' U))
    {η η' : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ a η)
    (w018422 : w752289 S ι hφ (X := X) (U := U) ξ a' η')
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1))} (w512847 : w369767 Z) {g g' : w328301} {v₀ w641753 : ℤ}
    (hg : w205776 g (fun ω α => w223371 (m := m) ι r α ω) = fun ω => w786356 (v₀ : ZMod (p ^ (m + 1))) (Z ω))
    (hg' : w205776 g' (fun ω α => w223371 (m := m) ι r α ω) = fun ω => w786356 (w641753 : ZMod (p ^ (m + 1))) (Z ω)) :
    w530770 (w628217.w091073 (w068121 (-(v₀ : w702044 p))) (w628217.hom (W.act.hom g) (W.w610832 g Unit) η))
             (w628217.w091073 (w068121 (-(w641753 : w702044 p))) (w628217.hom (W.act.hom g') (W.w610832 g' Unit) η')) =
      w183652 p (m + 1) (w908345 a U) (w908345 a' U) := by
  have hunif := w324488.w733925 (p := p) (m := m) (r := r) ι
  have hZ' : w369767 fun ω α => (fun (α : Fin (r + 1)) ω => Z ω α) α ω := w512847
  have w315701 : ∀ v : ℤ, w369767 fun ω α => ∑ β, ((w846005 r v α β : ℤ) : ZMod (p ^ (m + 1))) *
      (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
    intro v
    have e : (fun ω α => ∑ β, ((w846005 r v α β : ℤ) : ZMod (p ^ (m + 1))) *
        (fun (α : Fin (r + 1)) ω => Z ω α) β ω) = fun ω => w786356 (v : ZMod (p ^ (m + 1))) (Z ω) := by
      funext ω α
      exact (w324488.w218004 v (Z ω) α).symm
    rw [e]
    exact w137077.w954222 w512847 _
  have key : ∀ {b : Fin (r + 1) → ℕ → ℝ≥0} {ζ : w250134 p W.M}, w752289 S ι hφ (X := X) (U := U) ξ b ζ →
      ∀ {k : w328301} {v : ℤ}, w205776 k (fun ω α => w223371 (m := m) ι r α ω) =
        (fun ω => w786356 (v : ZMod (p ^ (m + 1))) (Z ω)) →
      ∀ t : w702044 p, t + -(v : w702044 p) ≠ 0 → t + -(v : w702044 p) ≠ 1 →
      (w628217.w091073 (w068121 (-(v : w702044 p))) (w628217.hom (W.act.hom k) (W.w610832 k Unit) ζ)).v892529 (t : OnePoint (w702044 p)) =
        ξ (fun (α : Fin (r + 1)) ω => Z ω α)
          (w846005 r (WittVector.teichmuller p (t + -(v : w702044 p)) + ((v : ℤ) : v608917 p))) (v133105 (m + 1) b) := by
    intro b ζ hζ k v hk t w183632 hne1
    have hL : (fun α => w205776 k (w223371 (m := m) ι r α)) =
        fun α ω => ∑ β, ((w846005 r v α β : ℤ) : ZMod (p ^ (m + 1))) * (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
      funext α ω
      have h1 := congrFun (congrFun hk ω) α
      exact h1.trans (w324488.w218004 v (Z ω) α)
    rw [w628217.w154097, w324488.w916568, w628217.w884748]
    have e1 := hζ.fib (Units.mk0 (t + -(v : w702044 p)) w183632) hne1
    simp only [Units.val_mk0] at e1
    rw [e1]
    change k • ξ (w223371 ι r) (w846005 r (WittVector.teichmuller p (t + -(v : w702044 p)))) (v133105 (m + 1) b) = _
    rw [hξ.2.w163620 _ _ _ _ hunif (w324488.w987195 _), hL,
      hξ.2.pull (fun (α : Fin (r + 1)) ω => Z ω α) (w846005 r v)
        (w846005 r (WittVector.teichmuller p (t + -(v : w702044 p)))) _ hZ' (w315701 v) (w324488.w987195 _),
      w324488.w486098, w700195]
  haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have w000881 : ∀ᶠ s in Filter.cofinite,
      w530770 ((w628217.w091073 (w068121 (-(v₀ : w702044 p))) (w628217.hom (W.act.hom g) (W.w610832 g Unit) η)).v892529 s)
        ((w628217.w091073 (w068121 (-(w641753 : w702044 p))) (w628217.hom (W.act.hom g') (W.w610832 g' Unit) η')).v892529 s) =
      w183652 p (m + 1) (w908345 a U) (w908345 a' U) := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((v₀ : w702044 p) : OnePoint (w702044 p)),
      (((v₀ : w702044 p) + 1 : w702044 p) : OnePoint (w702044 p)), ((w641753 : w702044 p) : OnePoint (w702044 p)),
      (((w641753 : w702044 p) + 1 : w702044 p) : OnePoint (w702044 p))} : Set (OnePoint (w702044 p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, w570428, w074350⟩ := hmem
      apply hs
      have a0 : t + -(v₀ : w702044 p) ≠ 0 := fun h => n0 (by rw [show t = (v₀ : w702044 p) by linear_combination h])
      have a1 : t + -(v₀ : w702044 p) ≠ 1 := fun h => n1 (by rw [show t = (v₀ : w702044 p) + 1 by linear_combination h])
      have w277002 : t + -(w641753 : w702044 p) ≠ 0 := fun h => w570428 (by rw [show t = (w641753 : w702044 p) by linear_combination h])
      have w747348 : t + -(w641753 : w702044 p) ≠ 1 := fun h => w074350 (by rw [show t = (w641753 : w702044 p) + 1 by linear_combination h])
      have hx : (WittVector.teichmuller p (t + -(w641753 : w702044 p)) + ((w641753 : ℤ) : v608917 p)).coeff 0 =
          (WittVector.teichmuller p (t + -(v₀ : w702044 p)) + ((v₀ : ℤ) : v608917 p)).coeff 0 := by
        rw [w324488.w368769, w324488.w368769, neg_add_cancel_right, neg_add_cancel_right]
      rw [key hη hg t a0 a1, key w018422 hg' t w277002 w747348, w636973 S hU hUI ok hξ ha' w334065 hZ' hx]
      exact w121437 S hU hUI ok hξ ha ha' hZ' _
  refine tendsto_nhds_unique (w628217.w784594 _ _) ?_
  exact tendsto_const_nhds.congr' (w000881.mono fun s hs => hs.symm)

end w920300.w047857.w365845
