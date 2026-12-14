module
public import P.M27275
public import P.M05742
public import P.M44948
public import P.M13273
public import P.M93690
public import P.M00089
public import P.M12171
public import P.M43241
public import P.M14801
public import P.M18601
public import P.M00706

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

def w223371 (r : ℕ) : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1)) := fun l => w357546 ι (v663444 l : w617383 p m)

def w154551 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) 1

def w285353 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ)

def w225003 (r : ℕ) : w816164 W.M := (X.v945348 (-w285353 r)).map hφ

namespace w369667

theorem w589298 {L : Type} [w694147 L] {x x' : ℕ → w560912 L} {y : w560912 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, w623087 (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : w775657 p x' y) :
    w775657 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', (hc.and hc').mono fun D hD => ?_⟩
  rw [add_div]
  exact hD.1.trans hD.2

theorem w575456 {ξ : w672285 W (m + 1)} (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (l : Fin (r + 1)) :
    w849707 (S.v248192 (w868153 U) (m + 1)) ξ (w223371 ι r) l ((X.w110838 l).map hφ) := by
  obtain ⟨N, hN, w974735, hdn⟩ := hξ.1.2 ι Fin.valEmbedding l (Pi.single l 1) (by simp)
  have hsum : (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
      (v663444 (Fin.valEmbedding k) : w617383 p m)) = v663444 (l : ℕ) := by
    simp [Pi.single_apply, ite_smul]
  have w512847 : Function.update (fun k : Fin (r + 1) => w357546 ι (v663444 (Fin.valEmbedding k) : w617383 p m)) l
      (w357546 ι (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
        (v663444 (Fin.valEmbedding k) : w617383 p m))) = w223371 ι r := by
    rw [hsum]
    funext k
    by_cases hk : k = l
    · subst hk
      simp [w223371]
    · simp [Function.update_of_ne hk, w223371]
  rw [w512847] at hN
  have hNe : N = (X.w110838 l).map hφ := by
    apply w816164.ext
    · rw [w974735, hsum]
      show _ = w322504.w842033 φ (hφ Unit) (X.w110838 (l : ℕ)).up
      rw [X.w778701]
      exact (hX _ (Or.inl (Submodule.fg_span_singleton _))).symm
    · rw [hdn]
      show _ = w322504.w842033 φ (hφ Unit) (X.w110838 (l : ℕ)).w807418
      rw [X.w198644]
      exact (hX _ (Or.inr (w995239 _ _))).symm
  exact hNe ▸ hN

theorem w386649 {ξ : w672285 W (m + 1)} (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (s : (w702044 p)ˣ)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) (j : ℕ) (hj : j ≤ r + 1) :
    w775657 p (fun D => w287216 (w508392.w390967 (fun l => (X.w110838 l).map hφ) p D (w717125 D s) j) •
        ξ (w223371 ι r) (w846005 r (1 : v608917 p)) a)
      (ξ (w223371 ι r) (w508392.w533174 r (WittVector.teichmuller p (s : w702044 p)) j) a) := by
  have ht : IsUnit (WittVector.teichmuller p (s : w702044 p)) := s.isUnit.map (WittVector.teichmuller p)
  induction j with
  | zero =>
    have h0 : w508392.w533174 r (WittVector.teichmuller p (s : w702044 p)) 0 = w846005 r (1 : v608917 p) := by
      ext i l
      simp [w508392.w533174]
    refine ⟨0, Filter.Eventually.of_forall fun D => ?_⟩
    simp only [w508392.w390967, map_one, one_smul, h0, zero_div]
    exact w623087.v419109 _ le_rfl
  | succ j ih =>
    have w693883 : j < r + 1 := by omega
    obtain ⟨c, hc⟩ := ih (by omega)
    have w378092 := (w575456 S ι hφ hξ hX ⟨j, w693883⟩).2
      (w508392.w533174 r (WittVector.teichmuller p (s : w702044 p)) j) a (s ^ j)
      (w508392.w568316 ht j)
    have w890153 : w419834 (⟨j, w693883⟩ : Fin (r + 1)) (s ^ j)
        (w508392.w533174 r (WittVector.teichmuller p (s : w702044 p)) j) =
        w508392.w533174 r (WittVector.teichmuller p (s : w702044 p)) (j + 1) := by
      ext i l
      simp only [w419834, w508392.w533174, Matrix.of_apply]
      by_cases hl : (l : ℕ) = j
      · have hl' : l = ⟨j, w693883⟩ := Fin.ext hl
        subst hl'
        simp [Units.val_pow_eq_pow_val, map_pow]
      · have hl' : l ≠ ⟨j, w693883⟩ := fun h => hl (by simp [h])
        have hlt : ((l : ℕ) < j + 1) ↔ ((l : ℕ) < j) := by omega
        simp only [hl', if_false, hlt]
    rw [w890153] at w378092
    refine w589298 ⟨c, hc.mono fun D hD => ?_⟩ w378092
    have w796801 : w508392.w390967 (fun l => (X.w110838 l).map hφ) p D (w717125 D s) (j + 1) =
        ((X.w110838 j).map hφ).tor p D (w717125 D (s ^ j)) *
          w508392.w390967 (fun l => (X.w110838 l).map hφ) p D (w717125 D s) j := by
      simp [w508392.w390967, w717125, map_pow]
    rw [w796801, map_mul, mul_smul]
    exact w623087.smul _ hD

end w369667

open w369667 in
theorem w799971 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) {ξ : w672285 W (m + 1)}
    (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) (s : (w702044 p)ˣ) :
    w775657 p (fun D => w287216 ((w225003 hφ (X := X) r).tor p D (w717125 D s))⁻¹ •
        w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 ι r α ω) 1)
      (ξ (w223371 ι r) (w846005 r (WittVector.teichmuller p (s : w702044 p))) (v133105 (m + 1) c)) := by
  have ht : IsUnit (WittVector.teichmuller p (s : w702044 p)) := s.isUnit.map (WittVector.teichmuller p)
  obtain ⟨y, hy, hyΦ⟩ := w508392.w002208 S ι hφ hU hUI ok hX hc
  have w390621 : w169362 hφ y = w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 ι r α ω) 1 := hyΦ
  have hstart : w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 ι r α ω) 1 =
      ξ (w223371 ι r) (w846005 r (1 : v608917 p)) (v133105 (m + 1) c) :=
    w508392.w401044 S ι hU hUI hξ hc
  have hfin : ξ (w223371 ι r) (w508392.w533174 r (WittVector.teichmuller p (s : w702044 p)) (r + 1))
      (v133105 (m + 1) c) = ξ (w223371 ι r) (w846005 r (WittVector.teichmuller p (s : w702044 p))) (v133105 (m + 1) c) :=
    w508392.w297475 S ι hξ ht (v133105 (m + 1) c)
  have hchain := w386649 S ι hφ hξ hX s (v133105 (m + 1) c) (r + 1) le_rfl
  rw [hfin] at hchain
  obtain ⟨c₀, hc₀⟩ := w508392.w940442 X r hy (fun D => w717125 D s)
  refine w589298 ⟨c₀, hc₀.mono fun D hD => ?_⟩ hchain
  have h1 := (w088271 hφ).2 (hD ())
  rw [w166058, w166058, w390621, map_inv, w816164.w383202 _ hφ, w508392.w767189 hφ, hstart] at h1
  rw [hstart]
  exact h1

theorem w136110 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) :
    (w225003 hφ (X := X) r).w807418 =
        w085783 S (m + 1) (fun i => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0 ∧
      (w225003 hφ (X := X) r).w807418 = w541456 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) := by
  have hdn : (w225003 hφ (X := X) r).w807418 = w322504.w842033 φ (hφ Unit) (X.v945348 (w285353 r)).up := by
    show w322504.w842033 φ (hφ Unit) (X.v945348 (-w285353 r)).w807418 = _
    rw [X.w439379]
    rfl
  have hb : w085783 S (m + 1) (fun i => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))
      (fun ω α => w223371 ι r α ω) 0 = w322504.w842033 φ (hφ Unit) (X.v945348 (w285353 r)).up :=
    w508392.w163965 S ι hφ hU hUI ok hX (fun i => (i : ℕ))
  have hinf : w541456 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) =
      w085783 S (m + 1) (fun i => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0 := by
    unfold w541456 w085783 w786356
    have hUT : (v993865 r (m + 1) (w868153 U) ∘ Fin.rev) = fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U) := by
      funext i
      have hi : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
      simp only [Function.comp, v993865, Fin.val_rev, hi]
    rw [hUT]
    congr 1
    funext ω
    simp [w582252]
  exact ⟨hdn.trans hb.symm, hdn.trans (hb.symm.trans hinf.symm)⟩

theorem w366275 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) :
    (w225003 hφ (X := X) r).up ⊞₂ w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0 =
      w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0 := by
  have hV : w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0 =
      w322504.w842033 φ (hφ Unit) (X.v945348 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ))).up :=
    w508392.w163965 S ι hφ hU hUI ok hX (fun _ => r)
  have hUt : w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0 =
      w322504.w842033 φ (hφ Unit) (X.v945348 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ))).up :=
    w508392.w163965 S ι hφ hU hUI ok hX (fun l => r - (l : ℕ))
  have hk : -w285353 r + ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ) =
      ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ) := by
    rw [w285353, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finsupp.single_sub, Nat.cast_sub (Nat.lt_succ_iff.mp l.2)]
  rw [hV, hUt, ← hk, w472317 X, w322504.w127528]
  rfl

theorem w483975 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) :
    w560912.w746031 (w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0)
        (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up)
        (w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 ι r α ω) 1) ∧
      w560912.w746031 (w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0)
        (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up) (w225003 hφ (X := X) r).up :=
  w508392.w576919 S ι hφ hU hUI ok hX hc

end w920300.w047857
