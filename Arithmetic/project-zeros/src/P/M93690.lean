module
public import P.M27275
public import P.M05742
public import P.M79874
public import P.M41928
public import P.M44948
public import P.M13273
public import P.M50049
public import P.M93186
public import P.M12329

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w508392
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

theorem w401044 (hU : IsOpen U) (hUI : U ⊆ v383305 p) {ξ : w672285 W (m + 1)}
    (hξ : w092834 S U lam m ξ) {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) :
    w085783 S (m + 1) (w908345 c U) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 1 = ξ (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m)) (w846005 r (1 : v608917 p)) (v133105 (m + 1) c) := by
  have w512847 : w369767 fun ω (l : Fin (r + 1)) => w357546 ι (v663444 (l : ℕ) : w617383 p m) ω := by
    have h := w536483 (p := p) (ι := ι) (1 : w234091 p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
        fun ω (l : Fin (r + 1)) => w357546 ι (v663444 (l : ℕ) : w617383 p m) ω := by
      funext ω l
      rw [w151609.w981806]
    rwa [e] at h
  have w167635 : ∀ (α : Fin (r + 1)) (ω : w131897),
      w786356 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m) ω) α =
        ∑ β, ((w846005 r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * w357546 ι (v663444 (β : ℕ) : w617383 p m) ω := by
    intro α ω
    simp [w786356, w846005, Matrix.mulVec, dotProduct]
  have hE := w137077.w954222 w512847 ((1 : ℤ) : ZMod (p ^ (m + 1)))
  have w745764 : w369767 fun ω (α : Fin (r + 1)) =>
      ∑ β, ((w846005 r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * w357546 ι (v663444 (β : ℕ) : w617383 p m) ω := by
    convert hE using 1
    funext ω α
    exact (w167635 α ω).symm
  have hframe : w012146 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) := by
    have e : (fun (α l : Fin (r + 1)) => ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) α l).coeff 0) =
        fun α => Pi.basisFun (w702044 p) (Fin (r + 1)) α := by
      funext α l
      rw [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
      by_cases h : α = l
      · subst h
        simp
      · simp [h, Ne.symm h]
    unfold w012146
    rw [e]
    exact (Pi.basisFun (w702044 p) (Fin (r + 1))).linearIndependent
  have w841431 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) * (w846005 r (1 : ℤ)).map (Int.cast : ℤ → v608917 p) =
      w846005 r (1 : v608917 p) := by
    rw [Matrix.one_mul]
    ext i l
    simp [w846005, Matrix.map_apply]
  have w275348 := hξ.2.pull (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m)) (w846005 r (1 : ℤ))
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) (v133105 (m + 1) c) w512847 w745764 hframe
  unfold w085783
  rw [w382380 S hc hU hUI hE,
    ← hξ.2.base (fun (α : Fin (r + 1)) ω => w786356 ((1 : ℤ) : ZMod (p ^ (m + 1)))
      (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m) ω) α) (v133105 (m + 1) c) hE,
    ← w841431]
  refine (congrArg (fun E : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1)) => ξ E 1 (v133105 (m + 1) c))
    (funext fun α => funext fun ω => w167635 α ω)).trans ?_
  convert w275348 using 1

end w920300.w047857.w508392
