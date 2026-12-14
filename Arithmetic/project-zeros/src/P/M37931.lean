module
public import P.M87529

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w381245
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

section w710782

variable {p : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)}

private theorem w472942 {R : Type*} [CommRing R] (r : ℕ) : w846005 r (0 : R) = 1 := by
  ext i l
  simp only [w846005, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · rcases lt_or_gt_of_ne (fun e : (l : ℕ) = i => h (Fin.ext e.symm)) with hl | hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]

private theorem w654730 {n r : ℕ} (x : Fin (r + 1) → ZMod (p ^ n)) :
    w786356 ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [w786356, w472942]

private theorem w288712 (r : ℕ) (l : Fin (r + 1)) : w285353 r (l : ℕ) = l := by
  unfold w285353
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem w444932 (r m : ℕ) (α : Fin (r + 1)) :
    (v663444 (α : ℕ) : w617383 p m) ∈ w796965 p m (-w285353 r) (-(α : ℤ)) := by
  unfold w796965
  simp only [v663444]
  refine Finsupp.single_mem_supported _ _ ?_
  show (-w285353 r) (α : ℕ) = -(α : ℤ)
  rw [Finsupp.neg_apply, w288712]

private theorem w492662 (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    w735106 (-w285353 r) (v642264 (v663444 (α : ℕ) : w617383 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => v642264 (v663444 (α : ℕ) : w617383 p m) i ⊓ w796965 p m _ d)
    (-(α : ℤ)))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (w444932 r m α)))

private theorem w884232 (m : ℕ) (a : ℕ) : w820074 (v663444 a : w617383 p m) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b a) h
  simp [w135277, v663444, w117678] at h1

private theorem w526875 {M : w322504.{0} (w702044 p)} (N : w816164 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.w746031 (u α)) : N.w746031 (w381257 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.w746031 (u α)) → N.w746031 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.w224517.w426290 N.w224517.w472739 0
    | cons a l ih =>
      intro hl
      exact N.w224517.w867545 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem w951126 {M : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom M.tov747052} (hφ : w322504.w289513 φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    w322504.w842033 φ (hφ Unit) (w381257 s u) = w381257 s fun i => w322504.w842033 φ (hφ Unit) (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp [w322504.w608777]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, w322504.w127528, ih]

private theorem w685834 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ v383305 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    w883580.v036057 p (w908345 c U α j - w908345 c U α (j + 1)) = (c α j - c α (j + 1)) • w868153 U := by
  funext μ
  simp only [w883580.v036057, w908345, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [w357961.w560388.w868153, hμ]

end w710782

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

theorem w986498 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : w228431 (m + 1) y) :
    w560912.w746031 (w225003 hφ (X := X) r).up (w225003 hφ (X := X) r).w807418
      (w085783 S (m + 1) (w908345 y U) (fun ω α => w223371 ι r α ω) 0) := by
  classical
  have hγ : w727035 p (w868153 U) := w018765 hU.measurableSet hUI
  have w028350 : (X.v945348 (-w285353 r)).w746031 (w381257 Finset.univ fun α : Fin (r + 1) =>
      w381257 (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (v642264 (v663444 (α : ℕ) : w617383 p m) (j + 1))) :=
    w526875 _ _ _ fun α _ => w526875 _ _ _ fun j _ =>
      (X.v945348 _).w224517.w426290 (X.w834862 (.inl (w616680 _ _)) (w492662 r m α (j + 1))) _
  have w102701 : w322504.w842033 φ (hφ Unit) (w381257 Finset.univ fun α : Fin (r + 1) =>
      w381257 (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (v642264 (v663444 (α : ℕ) : w617383 p m) (j + 1))) =
      w085783 S (m + 1) (w908345 y U) (fun ω α => w223371 ι r α ω) 0 := by
    rw [w951126]
    unfold w085783 w883580.Cone.v896483
    congr 1
    funext α
    rw [w951126]
    unfold w883580.w255659 w381257
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (v642264 (v663444 (α : ℕ) : w617383 p m) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : w820074 (v663444 (α : ℕ) : w617383 p m) := w884232 m _
    have hE : (fun ω => w786356 ((0 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => w223371 ι r l ω) α) =
        w357546 ι (v663444 (α : ℕ) : w617383 p m) := by
      funext ω
      rw [w654730]
      rfl
    rw [w322504.w919229, hX (v642264 (v663444 (α : ℕ) : w617383 p m) (j + 1)) (Or.inl hN), S.w530185 hN, S.w930692 hγ hu hj',
      w685834 hUI, ← S.w501587 hγ _ hj' (w308142 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm
  rw [← w102701]
  exact (w080701.w391645 φ (hφ Unit)).2 w028350

end w920300.w047857.w381245
