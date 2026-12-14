module
public import P.M28274
public import P.M11483
public import P.M47972
import P.M31661
import P.M51880
import P.M53282
import P.M14136
import P.M98724
import P.M59638
import P.M34779
import P.M03106
import P.M30734
import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w590952
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w851520 (p : v921748 L) {Γ₁ : Type} {W₁ : w131897 → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, w131897 → Θ α} (hV : w369767 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : w521195 Λ) (w961707 : w080701.v050344 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, w131897 → Γ α} (hE : ∀ α, w704569 (E α) W₁) (w952469 : w380137 E) (s : κ → ℝ≥0) :
    (w.v485645 p).b (Λ ⊞₂ w851296 w.W fun o α => V α o)
        ((w.v485645 p).v885041 (w883580.w392675 w.W (fun α => v908891 (E α) (V α)) s)) ≤
      (w.v485645 p).b Λ ((w.v485645 p).v885041 (w883580.w392675 w.W (fun α => v908891 (E α) (V α)) s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  haveI : w.W.IsDense := Ext.w175832 w.tov166225.toExt
  set z := w883580.w392675 w.W (fun α => v908891 (E α) (V α)) s with hz
  obtain ⟨B, w648258, w777230⟩ := w369767.w503276 hV hVW
  have htop : B.top w.W = w851296 w.W (fun o α => V α o) := w036615.Is.top (W := w.W) w648258
  have w339905 : w560912.w880964 (B.top w.W) (B.v480196 w.W) := w993584.w979953 w.tov166225 B
  have hsum' : B.v480196 w.W ⊞₂ B.top w.W = 0 := by rw [w661912]; exact w339905
  have w151475 : w950391 w.tov166225 (B.top w.W) := htop ▸ w690848 w648258.v807956
  have w090764 : w950391 w.tov166225 (B.v480196 w.W) := w242078 B
  have w008460 : (B.top w.W).v463997 = 0 := w151475.w745794
  have w315921 : (B.v480196 w.W).v463997 = 0 := w090764.w745794
  have w459685 := w993584.w708877 w.tov166225 B hΛ (v050344.v187697 (W := w.W) w961707 w777230)
  have hx0 : (Λ ⊞₂ B.top w.W).v463997 = 0 := by rw [w560912.w115079, hΛ.v463997, w008460, add_zero]
  have hxk : w560912.w746031 (B.top w.W) (B.v480196 w.W) (Λ ⊞₂ B.top w.W) :=
    w993584.w342815 w.tov166225 B w459685.1 (w560912.w880964.w472739 w339905)
  have hip : w530770 (Λ ⊞₂ B.top w.W) (B.v480196 w.W) + w530770 (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
    have := (w560912.w880964.w584887 w339905 _).1 hxk; linarith
  have w777486 := w506898 (w.v485645 p) (x := Λ ⊞₂ B.top w.W) hx0 w315921 w008460 hsum'
    (w090764.w362735 (w448696 _) p w151475) hip (w528661.w247495 (w.v485645 p) z)
  rw [w560912.w880964.w527326 w339905 w459685.1] at w777486
  have w300225 : ∀ α, Loc (E α) := fun α => hW₁.w966344 (hE α)
  have w990265 : ∀ α, w704569 (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
  have w532732 : ∀ α, Loc (V α) := fun α => hV.1.w966344 (w990265 α)
  have w333658 : z.v463997 = 0 := by
    rw [hz, w883580.w392675, w586851]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [w560912.w064075, (w690848 (h := w.tov166225) ((w300225 α).v908891 (w532732 α))).w745794, mul_zero]
  have hb := w982185.w099375 w.tov166225 p (B.v480196 w.W) z
  rw [w738729 w315921, w738729 w333658] at hb
  have w286148 : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ w530770 (B.v480196 w.W) (w851296 w.W (v908891 (E α) (V α))) := by
    intro α
    have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (w990265 α)
    rw [(w878789 (W := w.W) hind).1]
    have h1 := w828581 (B.v480196 w.W) (w851296 w.W (E α)) (w851296 w.W (V α))
    have w897846 : w530770 (B.v480196 w.W) (w851296 w.W (E α)) = 0 :=
      (w993584.w708877 w.tov166225 B (w690848 (w300225 α)).w252960
        (v050344.v187697 (W := w.W) ((w866599 (W := w.W) (w300225 α)).mono (hE α)) w777230)).2.2
    have w774620 := w993584.w392941 w.tov166225 B (w352282.w576648 (W := w.W) w648258 ((w866599 (W := w.W) (w532732 α)).mono (w990265 α)))
    have hVs := (w560912.w880964.w584887 w339905 _).1 w774620
    have w509353 : w530770 (w851296 w.W (V α)) (B.top w.W) = H (V α) := by
      rw [w044525, htop]; exact w040912 hV.1 (w990265 α)
    have hH := w883580.w340130 (w532732 α)
    rw [w044525 (B.v480196 w.W) (w851296 w.W (V α))] at h1
    linarith
  have w800715 : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ w530770 (B.v480196 w.W) z := by
    refine le_trans ?_ (w080701.w667358 (B.v480196 w.W) Finset.univ _)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [w659468]
    have := mul_le_mul_of_nonneg_left (w286148 α) (NNReal.coe_nonneg (s α))
    linarith
  rw [← htop]
  linarith

end w883580.Field.v690086.w590952
