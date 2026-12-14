module
public import P.M87529
public import P.M29038
public import P.M27275
public import P.M33825
public import P.M82133
public import P.M93186
public import P.M76533
public import P.M23717
public import P.M75375
public import P.M50433
public import P.M44548
public import P.M94311
public import P.M92575

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace w920300.w047857.w365845.w755675.w823036
open w357961 w357961.w080701 w357961.w560388 w903466

theorem w394533 {K : Type} [Field K] {M : w322504.{0} K} {σ : Type} {s : Finset σ} {u v : σ → M.F}
    (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  unfold w381257
  rw [List.map_congr_left (fun i hi => h i (Finset.mem_toList.1 hi))]

theorem w150059 {K : Type} [Field K] {M M' : w322504.{0} K} {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ)
    {σ : Type} (s : Finset σ) (u : σ → M.F) : w169362 h (w381257 s u) = w381257 s fun i => w169362 h (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => exact w322504.w608777 _ _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w322504.w127528 _ _ _ _).trans (congrArg (w169362 h (u i) ⊞₂ ·) ih)

variable {p : ℕ} [Fact p.Prime]

theorem w849279 {Ω : w322504.{0} (w702044 p)} (N : w816164 Ω) : N.w746031 0 := (N.w224517.w584887 0).2 (by simp)

theorem w096304 {Ω : w322504.{0} (w702044 p)} {N : w816164 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.v286093 p D c y) (hc : 0 ≤ c)
    (a : ℝ≥0) : N.v286093 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using w816164.v286093.w574338 (N := N) (p := p) (D := D) (w849279 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [w560912.w927538 ha, w560912.w927538 ha, e]
    exact h1

theorem w942820 {Ω : w322504.{0} (w702044 p)} {N : w816164 Ω} {y : Ω.F} (h : w509634 N p fun _ (_ : Unit) => y) (a : ℝ≥0) :
    w509634 N p fun _ (_ : Unit) => a • y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => w096304 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem w336526 {Ω : w322504.{0} (w702044 p)} {N : w816164 Ω} {σ : Type} (s : Finset σ) {u : σ → Ω.F}
    (h : ∀ i, w509634 N p fun _ (_ : Unit) => u i) : w509634 N p fun _ (_ : Unit) => w381257 s u := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => exact w509634.w574338 fun _ _ => w849279 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (h i).box ih

theorem w461237 {M M' : w322504.{0} (w702044 p)} {N : w816164 M} {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) {y : M.F}
    (hy : w509634 N p fun _ (_ : Unit) => y) : w509634 (N.map h) p fun _ (_ : Unit) => w169362 h y := by
  obtain ⟨c, hc⟩ := hy
  exact ⟨c, hc.mono fun D hD i => (w816164.v286093.v274980 h).2 (hD i)⟩

def w828161 {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : w617383 p m :=
  ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ZMod (p ^ (m + 1))) • (v663444 l : w617383 p m)

theorem w617242 {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : (w828161 (p := p) (m := m) r i) i = 1 := by
  simp [w828161, Finsupp.finset_sum_apply, Finsupp.single_apply, Fin.val_inj]

theorem w049636 {m : ℕ} (ι : ℕ ↪ ℕ) (r : ℕ) (i : Fin (r + 1)) :
    (fun ω => w786356 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => w223371 (p := p) (m := m) ι r β ω) i) =
      w357546 ι (w828161 (p := p) (m := m) r i) := by
  funext ω
  rw [w828161, w357546, w703576.w514360]
  simp [w786356, w846005, Matrix.mulVec, dotProduct, w223371, w357961.w080701.v957874]

theorem w919433 {U : Set ℝ} (hUI : U ⊆ v383305 p) {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (i : Fin (r + 1)) (k : ℕ) :
    w883580.v036057 p (w908345 c U i k - w908345 c U i (k + 1)) = (c i k - c i (k + 1)) • w357961.w560388.w868153 U := by
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ, w908345, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have hU : μ ∉ U := fun h => hμ (hUI h)
    simp [w883580.v036057, hμ, w357961.w560388.w868153, hU]

end w920300.w047857.w365845.w755675.w823036

namespace w920300.w047857.w365845.w755675
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w942285 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c) :
    w509634 (w225003 hφ (X := X) r) p fun _ (_ : Unit) => w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 ι r α ω) 1 := by
  classical
  have hcell : ∀ α : Fin (r + 1), ∀ k ∈ Finset.range (m + 1),
      S.G (w883580.v036057 p (w908345 c U α k - w908345 c U α (k + 1))) (m + 1) (k + 1)
          (fun ω => w786356 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => w223371 ι r β ω) α) =
        w169362 hφ ((c α k - c α (k + 1)) • X.ζ (v642264 (w823036.w828161 (p := p) (m := m) r α) (k + 1))) := by
    intro α k hk
    have hk' : k + 1 ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hu : w820074 (w823036.w828161 (p := p) (m := m) r α) := w616397 (w823036.w617242 r α)
    have hfg : (v642264 (w823036.w828161 (p := p) (m := m) r α) (k + 1)).FG := Submodule.fg_span_singleton _
    rw [w823036.w919433 hUI, w823036.w049636]
    show _ = w322504.w842033 φ (hφ Unit) _
    rw [w322504.w919229, hX _ (Or.inl hfg), S.w530185 hfg, S.w930692 ok.pf hu hk',
      S.w501587 ok.pf _ hk' (w308142 (ι := ι) hu)]
  have key : w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 ι r α ω) 1 =
      w169362 hφ (w381257 Finset.univ fun α : Fin (r + 1) => w381257 (Finset.range (m + 1)) fun k =>
        (c α k - c α (k + 1)) • X.ζ (v642264 (w823036.w828161 (p := p) (m := m) r α) (k + 1))) := by
    rw [w823036.w150059, w085783, w883580.Cone.v896483]
    refine w823036.w394533 fun α _ => ?_
    rw [w823036.w150059, w883580.w255659]
    exact w823036.w394533 (hcell α)
  rw [key]
  exact w823036.w461237 (N := X.v945348 (-w285353 r)) hφ
    (w823036.w336526 _ fun α => w823036.w336526 _ fun k => w823036.w942820 (w920300.w047857.w598833 X _ _ _) _)

end w920300.w047857.w365845.w755675

end
