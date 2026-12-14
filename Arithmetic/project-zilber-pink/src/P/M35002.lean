module
public import P.M87540
public import P.M28274
public import P.M34458
import P.M98724
import P.M68071
import P.M30734
import P.M79006

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w088508
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w398724 (w : w178017 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, w521195 (u i)) : w521195 (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, w521195 (u i)) → w521195 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.w175832
      exact w357961.w080701.w368836.w019281
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.w038301 w.tov166225.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w185167 (w : w178017 L) {Δ : Type} {Z : w131897 → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, w080701.v050344 Z (u i)) : w080701.v050344 Z (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, w080701.v050344 Z (u i)) →
      w080701.v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact w834850 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact w181844.w005887 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w772663 (hH : w416668 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.w668408 N), (∀ α, K.v886155 (N α)) →
    ∀ (w046264 : ∀ α, w131897 → w778835 w.D (N α)) {Δ : Type} [Fintype Δ] (X : w131897 → Δ), w369767 X →
      w369767 (fun o => fun α : {α // α ≠ α₀} => w046264 α o) →
      Indep (fun o => fun α : {α // α ≠ α₀} => w046264 α o) X →
    ∀ L₀ : w131897 → w778835 w.D (N α₀), w369767 L₀ → Indep L₀ (fun o => (X o, fun α : {α // α ≠ α₀} => w046264 α o)) →
      w530770 (w.w420401 p (K.U.w978769 N hN (Function.update w046264 α₀ L₀))) (w851296 (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g w465045 σ p κ _ _ K α₀ N _ hN _ w046264 Δ _ X w651203 w222182 w375411 L₀ w680285 w366799 => ?_⟩
  classical
  haveI : w.W.IsDense := Ext.w175832 w.tov166225.toExt
  set w000418 : w131897 → ∀ α : {α // α ≠ α₀}, w778835 w.D (N α) := fun o α => w046264 α o with w073727
  set w415331 := Function.update w046264 α₀ L₀ with w903711
  set T : w131897 → ∀ α, w778835 w.D (N α) := fun o α => w415331 α o with hT
  have h1 : Indep L₀ (v908891 X w000418) := w366799
  have h2 : Indep X (v908891 L₀ w000418) := (Indep.v084743 h1 w375411.symm).2
  have w860469 : w704569 T (v908891 L₀ w000418) := by
    intro o o' h
    simp only [v908891, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, w903711, Function.update_self, h.1]
    · simp only [hT, w903711, Function.update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have w029736 : Indep X T := h2.mono (fun _ _ h => h) w860469
  obtain ⟨B, hBX, w777230⟩ := w369767.w503276 w651203 w029736
  have hunif : ∀ α, w369767 (w415331 α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [w903711] using w680285
    · rw [w903711, Function.update_of_ne hα]
      exact ((w834876 (E := fun α : {α // α ≠ α₀} => w046264 α.1)).mp w222182).1 ⟨α, hα⟩
  set y := K.U.w978769 N hN w415331 with hy
  have w328037 : w521195 y := by
    rw [hy]; unfold w883580.Field.v690086.w178017.w613840.w978769
    exact w398724 w _ fun α _ => (K.U.w277285 α (N α) _ _).w252960 (w415331 α) (hunif α)
  have w726112 : w080701.v050344 T y := by
    rw [hy]; unfold w883580.Field.v690086.w178017.w613840.w978769
    exact w185167 w _ fun α _ =>
      ((K.U.w277285 α (N α) _ _).fix (w415331 α) (hunif α)).mono (fun o o' h => congrFun h α)
  have htop : B.top w.W = w851296 w.W X := w036615.Is.top (W := w.W) hBX
  have w339905 : w560912.w880964 (B.top w.W) (B.v480196 w.W) := w979953 w.tov166225 B
  have w151475 : w950391 w.tov166225 (B.top w.W) := htop ▸ w690848 hBX.v807956
  have w090764 : w950391 w.tov166225 (B.v480196 w.W) := w242078 B
  have hk := w708877 w.tov166225 B w328037 (v050344.v187697 (W := w.W) w726112 w777230)
  have hr : w560912.w880964 (w.tov166225.w420401 p (B.top w.W)) (w.tov166225.w420401 p (B.v480196 w.W)) := by
    simpa only [one_smul] using w122012 w.tov166225 p B 1
  have hrk := w965826 w.tov166225 p w151475 w090764 w339905 w339905 hk.1 hr
  have w418967 : w.w420401 p (B.top w.W) = w851296 (w.A.res p.1.P) X := by
    rw [htop]; exact w405871 w.tov166225 p w651203.1
  rw [← w418967]
  have := hrk.2.1
  rw [w044525 y, hk.2.1] at this
  exact this.le

end w883580.Field.v690086.w993584.w088508
