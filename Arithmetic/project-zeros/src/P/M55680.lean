module

public import P.M60266
public import P.M33384

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w600648

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {w : w883580.w178017}

private theorem w473373 {Γ Δ : Type} {X : w131897 → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

private theorem w407505 {Γ Δ : Type} {X : w131897 → Γ} (hX : Loc X) (f : Γ → Δ) :
    v050344 X (w851296 w.A.tow058570 (f ∘ X)) := by
  intro g hg
  refine w866599 (w473373 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

private theorem w983550 {n n' : w.A.M.F} (h : w560912.w880964 n n') (u : ℕ → w.A.M.F) (l : List ℕ)
    (hu : ∀ i ∈ l, w560912.w746031 n n' (u i)) :
    w560912.w746031 n n' (List.foldr (fun a b => box a b) 0 (l.map u)) ∧
      w530770 n (List.foldr (fun a b => box a b) 0 (l.map u)) = (l.map fun i => w530770 n (u i)).sum := by
  induction l with
  | nil => exact ⟨h.w906249 0, by simp [w087532]⟩
  | cons a l ih =>
    obtain ⟨hk, hs⟩ := ih fun i hi => hu i (by simp [hi])
    have ha := hu a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.w867545 ha hk, by rw [h.w772878 ha hk, hs]⟩

theorem w238166 (B : w036615) : (w036615.v480196 w.A.tow058570 B).v463997 = 0 := by
  have hIs : B.Is (Quotient.mk'' : w131897 → Quotient B.v910903) := Setoid.ker_mk_eq B.v910903
  rw [(w036615.w224517 (W := w.A.tow058570) B).v463997, hIs.top, neg_eq_zero]
  exact (w.A.tow058570.w292090 (w437213 hIs.v807956)).1

theorem w311396 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : w131897 → Γ) (hX : w369767 X) (B : w036615) (hB : B.Is X) :
    w530770 ((v211162 (w := w) m v T).Y X) (w036615.v480196 w.A.tow058570 B) =
      -∑ i ∈ Finset.range m, H (fun o => w694338 v i (T (X o))) := by
  have w168011 : Loc X := hX.1
  have w698479 := w036615.w224517 (W := w.A.tow058570) B
  have w917051 : w560912.w746031 (w036615.top w.A.tow058570 B) (w036615.v480196 w.A.tow058570 B)
      ((v211162 (w := w) m v T).Y X) :=
    w036615.w626181 (w352282.w576648 hB (w076037 v T X hX))
  rw [w698479.w860340 w917051, w044525]
  congr 1
  have hk : ∀ i ∈ (Finset.range m).toList, w560912.w746031 (w036615.top w.A.tow058570 B)
      (w036615.v480196 w.A.tow058570 B) (w851296 w.A.tow058570 fun o => w694338 v i (T (X o))) :=
    fun i _ => w036615.w626181 (w352282.w576648 hB (w407505 w168011 (fun x => w694338 v i (T x))))
  change w530770 _ (w381257 (Finset.range m) fun i => w851296 w.A.tow058570 fun o => w694338 v i (T (X o))) = _
  unfold w381257
  rw [(w983550 w698479 _ _ hk).2, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.top]
  exact w040912 w168011 (w352282.w733382 X (fun x => w694338 v i (T x)))

end w920300.Filter.w600648
