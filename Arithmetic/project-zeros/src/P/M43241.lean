module
public import P.M27275
public import P.M05742
public import P.M44948
public import P.M13273

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w508392
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

section w361136

variable {p : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)}

private theorem w450431 (N : w816164 Ω) : N.w746031 0 := (N.w224517.w584887 0).2 (by simp)

private theorem w264452 {N : w816164 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.v286093 p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.v286093 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using w816164.v286093.w574338 (N := N) (p := p) (D := D) (w450431 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [w560912.w927538 ha, w560912.w927538 ha, e]
    exact h1

private theorem w953587 {N : w816164 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : w509634 N p y) (a : ℝ≥0) :
    w509634 N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => w264452 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

private theorem w248059 {N : w816164 Ω} {σ : Type} (s : Finset σ) (u : σ → Ω.F)
    (hu : ∀ i, w509634 N p fun _ (_ : Unit) => u i) : w509634 N p fun _ (_ : Unit) => w381257 s u := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => exact w509634.w574338 fun _ _ => w450431 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hu i).box ih

private theorem w865994 {M : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom M.tov747052} (hφ : w322504.w289513 φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    w322504.w842033 φ (hφ Unit) (w381257 s u) = w381257 s fun i => w322504.w842033 φ (hφ Unit) (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp [w322504.w608777]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, w322504.w127528, ih]

private theorem w814705 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : w131897) :
    w080701.v489398 q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * w080701.v489398 q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w080701.v489398]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, w080701.w964112, w080701.w246463]
    simp only [ih]

private def w868257 (p r m : ℕ) (α : Fin (r + 1)) : w617383 p m :=
  ∑ l : Fin (r + 1), w846005 r (1 : ZMod (p ^ (m + 1))) α l • (v663444 (l : ℕ) : w617383 p m)

private theorem w864403 (r m : ℕ) (α : Fin (r + 1)) : w868257 p r m α (α : ℕ) = 1 := by
  unfold w868257
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [w846005, v663444]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [v663444, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem w632483 (r m : ℕ) (α : Fin (r + 1)) : w820074 (w868257 p r m α) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [w135277, Finsupp.mapRange_apply, w864403, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [w117678] at h1

private theorem w923676 (ι : ℕ ↪ ℕ) (r m : ℕ) (α : Fin (r + 1)) :
    (fun ω => w786356 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m) ω) α) =
      w357546 ι (w868257 p r m α) := by
  funext ω
  simp only [w357546, w868257, w814705, w786356, Matrix.mulVec, dotProduct, Int.cast_one]

private theorem w469979 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ v383305 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    w883580.v036057 p (w908345 c U α j - w908345 c U α (j + 1)) = (c α j - c α (j + 1)) • w868153 U := by
  funext μ
  simp only [w883580.v036057, w908345, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [w357961.w560388.w868153, hμ]

end w361136

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

theorem w002208 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) :
    ∃ y : Ω.F, (∀ k, w509634 (X.v945348 k) p fun _ (_ : Unit) => y) ∧
      w169362 hφ y = w085783 S (m + 1) (w908345 c U) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 1 := by
  classical
  have hγ : w727035 p (w868153 U) := w018765 hU.measurableSet hUI
  refine ⟨w381257 Finset.univ fun α : Fin (r + 1) => w381257 (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (v642264 (w868257 p r m α) (j + 1)), fun k => ?_, ?_⟩
  · exact w248059 _ _ fun α => w248059 _ _ fun j =>
      w953587 (w598833 X k (w868257 p r m α) (j + 1)) _
  · show w322504.w842033 φ (hφ Unit) _ = _
    rw [w865994]
    unfold w085783 w883580.Cone.v896483
    congr 1
    funext α
    rw [w865994]
    unfold w883580.w255659 w381257
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (v642264 (w868257 p r m α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : w820074 (w868257 p r m α) := w632483 r m α
    have hE := w923676 (p := p) ι r m α
    rw [w322504.w919229, hX (v642264 (w868257 p r m α) (j + 1)) (Or.inl hN), S.w530185 hN, S.w930692 hγ hu hj',
      w469979 hUI, ← S.w501587 hγ _ hj' (w308142 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

end w920300.w047857.w508392
