module
public import P.M31020

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w396527
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857.w204877

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

private theorem w276108 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (k : ℕ) {E : w131897 → ZMod (p ^ 1)} (hE : w369767 E) :
    w883580.w255659 S 1 (k • w883580.Cone.w398937 1 γ) E = (k : ℝ≥0) • S.G γ 1 1 E := by
  unfold w883580.w255659
  rw [Finset.range_one, w068635]
  have h1 : (k • w883580.Cone.w398937 1 γ) 0 - (k • w883580.Cone.w398937 1 γ) (0 + 1) = (k : ℝ≥0) • γ := by
    funext μ
    simp [w883580.Cone.w398937, nsmul_eq_mul]
  have h2 : w883580.v036057 p ((k : ℝ≥0) • γ) = (k : ℝ≥0) • γ := by
    funext μ
    by_cases hμ : μ ∈ v383305 p
    · simp [w883580.v036057, hμ]
    · simp [w883580.v036057, hμ, hγ.2 μ hμ]
  rw [h1, h2]
  exact S.w501587 hγ _ le_rfl hE

omit [Fact p.Prime] in
private theorem w513114 {a : w617383 p 0} {d : ℕ} (ha : a ∈ w357961.w560388.low p 0 d) :
    w357961.w560388.v642264 a 1 ≤ w357961.w560388.low p 0 d := by
  unfold w357961.w560388.v642264
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [Fact p.Prime] in
private theorem w124075 {l d : ℕ} (h : l < d) : (v663444 l : w617383 p 0) ∈ w357961.w560388.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem w439745 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (k : Fin (r + 1) → ℕ) (A : Fin (r + 1) → w617383 p 0)
    (hA : ∀ α, w820074 (A α)) (E : w131897 → Fin (r + 1) → ZMod (p ^ 1))
    (hE : ∀ α, (fun ω => E ω α) = w357546 ι (A α)) :
    w883580.Cone.v896483 S 1 (fun α => k α • w883580.Cone.w398937 1 γ) E =
      w381257 Finset.univ fun α => (k α : ℝ≥0) • S.w975828 γ ι (w357961.w560388.v642264 (A α) 1) := by
  unfold w883580.Cone.v896483
  congr 1
  funext α
  have w413653 : w369767 fun ω => E ω α := by
    rw [hE α]
    exact w308142 (hA α)
  rw [w276108 S hγ _ w413653, S.w930692 hγ (hA α) le_rfl, hE α]

private theorem w884232 (l : ℕ) : w820074 (v663444 l : w617383 p 0) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [w135277, w117678] at h1

private def w963380 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : w617383 p 0 :=
  ∑ l : Fin (r + 1), (w846005 r (v : ZMod (p ^ (0 + 1))) α l) • (v663444 (l : ℕ) : w617383 p 0)

omit [Fact p.Prime] in
private theorem w685365 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (w963380 (p := p) r v α) (α : ℕ) = 1 := by
  unfold w963380
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [w846005]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem w913481 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : w820074 (w963380 (p := p) r v α) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [w135277, Finsupp.mapRange_apply, w685365, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [w117678] at h1

omit [Fact p.Prime] in
private theorem w301085 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    w963380 (p := p) r v α ∈ w357961.w560388.low p 0 (r + 1) := by
  unfold w963380
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (w124075 l.2)

omit [Fact p.Prime] in
private theorem w316752 (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => w786356 (v : ZMod (p ^ 1)) (v558972 ι r ω) α) = w357546 ι (w963380 (p := p) r v α) := by
  funext ω
  unfold w963380 w357546
  rw [w703576.w514360]
  simp [v957874, w786356, Matrix.mulVec, dotProduct, w204877.v558972]

theorem w086250 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) (v : v617641) :
    ∃ (c : Fin (r + 1) → ℝ≥0) (N : Fin (r + 1) → w943200 p 0), (∀ i, N i ≤ low p 0 (r + 1)) ∧
      w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v = w381257 Finset.univ fun i => c i • S.w975828 (w868153 U) ι (N i) := by
  have hγ : w727035 p (w868153 U) := w018765 hUo.measurableSet hUI
  cases v with
  | none =>
    refine ⟨fun α => ((r - (Fin.rev α : ℕ) : ℕ) : ℝ≥0), fun α => w357961.w560388.v642264 (v663444 (α : ℕ)) 1,
      fun α => w513114 (w124075 α.2), ?_⟩
    exact w439745 S hγ (fun α => r - (Fin.rev α : ℕ)) (fun α => v663444 (α : ℕ))
      (fun α => w884232 α) (v558972 ι r) (fun α => rfl)
  | some v =>
    refine ⟨fun α => ((r - (α : ℕ) : ℕ) : ℝ≥0), fun α => w357961.w560388.v642264 (w963380 r v α) 1,
      fun α => w513114 (w301085 r v α), ?_⟩
    exact w439745 S hγ (fun α => r - (α : ℕ)) (w963380 r v) (w913481 r v) _ (w316752 v)

end w920300.w047857.w396527
