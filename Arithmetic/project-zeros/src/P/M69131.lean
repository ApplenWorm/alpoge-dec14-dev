module
public import P.M27275
public import P.M05742
public import P.M44948
public import P.M13273

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w508392.w352262
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

section w500049

variable {p : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)}

private theorem w111485 (N : w816164 Ω) : N.w746031 0 := (N.w224517.w584887 0).2 (by simp)

private theorem w278479 {N : w816164 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.v286093 p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.v286093 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using w816164.v286093.w574338 (N := N) (p := p) (D := D) (w111485 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [w560912.w927538 ha, w560912.w927538 ha, e]
    exact h1

private theorem w261176 {N : w816164 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : w509634 N p y) (a : ℝ≥0) :
    w509634 N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => w278479 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

private theorem w659292 {N : w816164 Ω} {σ : Type} (s : Finset σ) (u : σ → Ω.F)
    (hu : ∀ i, w509634 N p fun _ (_ : Unit) => u i) : w509634 N p fun _ (_ : Unit) => w381257 s u := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => exact w509634.w574338 fun _ _ => w111485 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hu i).box ih

private theorem w350059 {M : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom M.tov747052} (hφ : w322504.w289513 φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    w322504.w842033 φ (hφ Unit) (w381257 s u) = w381257 s fun i => w322504.w842033 φ (hφ Unit) (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp [w322504.w608777]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, w322504.w127528, ih]

private theorem w862703 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : w131897) :
    w080701.v489398 q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * w080701.v489398 q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w080701.v489398]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, w080701.w964112, w080701.w246463]
    simp only [ih]

private def w112768 (p r m : ℕ) (α : Fin (r + 1)) : w617383 p m :=
  ∑ l : Fin (r + 1), w846005 r (1 : ZMod (p ^ (m + 1))) α l • (v663444 (l : ℕ) : w617383 p m)

private theorem w269261 (r m : ℕ) (α : Fin (r + 1)) : w112768 p r m α (α : ℕ) = 1 := by
  unfold w112768
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [w846005, v663444]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [v663444, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem w109089 (r m : ℕ) (α : Fin (r + 1)) : w820074 (w112768 p r m α) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [w135277, Finsupp.mapRange_apply, w269261, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [w117678] at h1

private theorem w269298 (ι : ℕ ↪ ℕ) (r m : ℕ) (α : Fin (r + 1)) :
    (fun ω => w786356 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m) ω) α) =
      w357546 ι (w112768 p r m α) := by
  funext ω
  simp only [w357546, w112768, w862703, w786356, Matrix.mulVec, dotProduct, Int.cast_one]

private theorem w834816 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ v383305 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    w883580.v036057 p (w908345 c U α j - w908345 c U α (j + 1)) = (c α j - c α (j + 1)) • w868153 U := by
  funext μ
  simp only [w883580.v036057, w908345, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [w357961.w560388.w868153, hμ]


private theorem w283126 {M : w322504.{0} (w702044 p)} (N : w816164 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.w746031 (u α)) : N.w746031 (w381257 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.w746031 (u α)) → N.w746031 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.w224517.w426290 N.w224517.w472739 0
    | cons a l ih =>
      intro hl
      exact N.w224517.w867545 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private def w851230 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem w405122 (r : ℕ) (l : Fin (r + 1)) : w851230 r (l : ℕ) = r := by
  unfold w851230
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem w530679 (r m : ℕ) (α : Fin (r + 1)) : w112768 p r m α ∈ w796965 p m (w851230 r) (r : ℤ) := by
  unfold w112768 w796965
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (w405122 r l)

private theorem w950806 (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    w735106 (w851230 r) (v642264 (w112768 p r m α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => v642264 (w112768 p r m α) i ⊓ w796965 p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (w530679 r m α)))

end w500049

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

theorem w802286 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) :
    ∃ y : Ω.F, (X.v945348 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).w746031 y ∧
      w169362 hφ y = w085783 S (m + 1) (w908345 c U) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 1 := by
  classical
  have hγ : w727035 p (w868153 U) := w018765 hU.measurableSet hUI
  refine ⟨w381257 Finset.univ fun α : Fin (r + 1) => w381257 (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (v642264 (w112768 p r m α) (j + 1)), ?_, ?_⟩
  · exact w283126 _ _ _ fun α _ => w283126 _ _ _ fun j _ =>
      (X.v945348 _).w224517.w426290 (X.w834862 (.inl (w616680 _ _)) (w950806 r m α (j + 1))) _
  · show w322504.w842033 φ (hφ Unit) _ = _
    rw [w350059]
    unfold w085783 w883580.Cone.v896483
    congr 1
    funext α
    rw [w350059]
    unfold w883580.w255659 w381257
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (v642264 (w112768 p r m α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : w820074 (w112768 p r m α) := w109089 r m α
    have hE := w269298 (p := p) ι r m α
    rw [w322504.w919229, hX (v642264 (w112768 p r m α) (j + 1)) (Or.inl hN), S.w530185 hN, S.w930692 hγ hu hj',
      w834816 hUI, ← S.w501587 hγ _ hj' (w308142 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

end w920300.w047857.w508392.w352262
