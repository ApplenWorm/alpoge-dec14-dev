module

public import P.M01645
public import P.M90789
public import P.M80661
public import P.M50030
public import P.M59184
public import P.M61418
public import P.M88747
public import P.M62551
public import P.M70893
public import P.M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w137839

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem w783185 {F : w131897 → σ → ZMod (p ^ n)} (hF : w369767 F) (α : σ) :
    w369767 fun ω => F ω α :=
  ((w834876 (E := fun α ω => F ω α)).1 hF).1 α

theorem w629380 {s : ℕ → ℝ → ℝ≥0} (hs : w849085 n s) {u u₀ : (w131897 → σ → ZMod (p ^ n)) → W.M.F}
    {δ δ₀ : ℝ} (hu : Eqv u) (hfix : ∀ E, w369767 E → v050344 E (u E))
    (hle : w838105 δ u fun E => v896483 S n (fun _ => s) E)
    (w407711 : Eqv u₀) (hc₀ : ∀ E, w369767 E → w962033 (u₀ E) = 0) (hN₀ : ∀ E, w369767 E → w521195 (u₀ E))
    (hf₀ : ∀ E, w369767 E → v050344 E (u₀ E)) (hd₀ : ∀ E, w369767 E → dist (u E) (u₀ E) ≤ δ₀)
    {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) {Γ : Type} {V : w131897 → Γ} (hV : Loc V) :
    w530770 (u E) (w851296 W V) ≤ w530770 (v896483 S n (fun _ => s) E) (w851296 W V) + (δ + 3 * δ₀) * w225675 (w851296 W V) := by
  clear hu hfix w407711 hc₀
  obtain ⟨ρ, hρ⟩ := hs.2.1
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have w055607 : DependsOn (v908891 E V) ((I₁ ∪ I₂ : Finset v642603) : Set v642603) :=
    w063112.w020749 hI₁ hI₂
  obtain ⟨C, J, w213934, hC, w413845⟩ := w945056 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have w839042 : DependsOn C (J : Set v642603) := w063112.w963161 w413845
  have w500892 : Indep C (v908891 E V) := w188743 w839042 w055607 w213934.symm
  have hCE : Indep C E :=
    w500892.mono (w063112.w656511 C) (w063112.w918754 E V)
  have w634210 : Indep C V :=
    w500892.mono (w063112.w656511 C) (w063112.w240671 E V)
  have w323116 : w369767 (v908891 C E) := w250976.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, w948971⟩ : ∃ A : w131897 → σ → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : w369767 (v908891 A C) := by
    have h := w369767.w153800 w323116.swap (fun c => -c)
    rw [w948971]
    simpa only [sub_eq_add_neg] using h
  have hCA : w369767 (v908891 C A) := hAC.swap
  have hA : w369767 A := hAC.v206528
  have w056778 : Indep A C := hAC.v255836
  have w469562 : Indep E C := hCE.symm
  have w379295 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [w948971]
    exact sub_add_cancel (E ω) (C ω)
  have w988657 : (fun ω => C ω + A ω) = E := by
    funext ω
    rw [w948971]
    exact add_sub_cancel (C ω) (E ω)
  have hB : ∀ _ : σ, w849085 n s := fun _ => hs
  have hNB := w339247 S hB
  have w819716 : w521195 (v896483 S n (fun _ => s) A) := hNB.w252960 A hA
  have w115139 : v050344 A (v896483 S n (fun _ => s) A) := w320221 S hB hA
  have w813826 : w521195 (v896483 S n (fun _ => s) E) := hNB.w252960 E hE
  have w739239 : v050344 E (v896483 S n (fun _ => s) E) := w320221 S hB hE
  have w737560 : v050344 V (w851296 W V) := w866599 ⟨I₂, hI₂⟩
  have w415848 : w521195 (u₀ C) := hN₀ C hC
  have hfC : v050344 C (u₀ C) := hf₀ C hC
  have w807590 : v050344 C (ρ • w851296 W C) := w181844.w979112 (w866599 hC.1) ρ
  have hδ₀ : 0 ≤ δ₀ := dist_nonneg.trans (hd₀ C hC)
  have w869904 : 0 ≤ w225675 (w851296 W V) := w903466.w603083 (w851296 W V)
  have hpos : 0 ≤ w530770 (v896483 S n (fun _ => s) A) (w851296 W V) := by
    rw [w903466.w044525]
    show 0 ≤ w530770 (w851296 W V) (w381257 Finset.univ fun α => w255659 S n s fun ω => A ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (w667358 (w851296 W V) Finset.univ _)
    rw [w903466.w044525]
    exact w086207 S hs (w783185 hA α) (w737560.w982659 ⟨I₂, hI₂⟩)
  have h1 : w530770 (u E) (w851296 W V) ≤ w530770 (u E ⊞₂ v896483 S n (fun _ => s) A) (w851296 W V) := by
    have hb := w903466.w828581 (w851296 W V) (u E) (v896483 S n (fun _ => s) A)
    rw [w903466.w044525 (w851296 W V) (u E), w903466.w044525 (w851296 W V) (v896483 S n (fun _ => s) A),
      w903466.w044525 (w851296 W V)] at hb
    linarith
  have h2 : w530770 (u E ⊞₂ v896483 S n (fun _ => s) A) (w851296 W V) ≤
      w530770 (u C ⊞₂ v896483 S n (fun _ => s) A) (w851296 W V) + δ * w225675 (w851296 W V) := by
    have hd : dist (u E ⊞₂ v896483 S n (fun _ => s) A) (u C ⊞₂ v896483 S n (fun _ => s) A) ≤ δ := by
      have h := hle C A hCA
      rw [w988657] at h
      exact h
    have hl := w903466.w000746 (w851296 W V) (u E ⊞₂ v896483 S n (fun _ => s) A)
      (u C ⊞₂ v896483 S n (fun _ => s) A)
    rw [w903466.w044525 (w851296 W V), w903466.w044525 (w851296 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd w869904
    linarith
  have h2' : w530770 (u C ⊞₂ v896483 S n (fun _ => s) A) (w851296 W V) ≤
      w530770 (u₀ C ⊞₂ v896483 S n (fun _ => s) A) (w851296 W V) + δ₀ * w225675 (w851296 W V) := by
    have hd : dist (u C ⊞₂ v896483 S n (fun _ => s) A) (u₀ C ⊞₂ v896483 S n (fun _ => s) A) ≤ δ₀ := by
      have h := w903466.w933315 (u C) (v896483 S n (fun _ => s) A) (u₀ C) (v896483 S n (fun _ => s) A)
      rw [dist_self, add_zero] at h
      exact h.trans (hd₀ C hC)
    have hl := w903466.w000746 (w851296 W V) (u C ⊞₂ v896483 S n (fun _ => s) A)
      (u₀ C ⊞₂ v896483 S n (fun _ => s) A)
    rw [w903466.w044525 (w851296 W V), w903466.w044525 (w851296 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd w869904
    linarith
  have h0 : w530770 (ρ • w851296 W C) (w851296 W V) = 0 :=
    w145035 w634210 (w521195.smul (w386961 hC.1) ρ) w807590 w737560
  have h3 : w530770 (u₀ C ⊞₂ v896483 S n (fun _ => s) A) (w851296 W V) ≤
      w530770 ((u₀ C ⊞₂ v896483 S n (fun _ => s) A) ⊞₂ ρ • w851296 W C) (w851296 W V) := by
    have hb := w903466.w828581 (w851296 W V) (u₀ C ⊞₂ v896483 S n (fun _ => s) A) (ρ • w851296 W C)
    rw [w903466.w044525 (w851296 W V) (u₀ C ⊞₂ v896483 S n (fun _ => s) A), w903466.w044525 (w851296 W V) (ρ • w851296 W C),
      w903466.w044525 (w851296 W V)] at hb
    linarith
  have e1 : (u₀ C ⊞₂ v896483 S n (fun _ => s) A) ⊞₂ ρ • w851296 W C =
      u₀ C ⊞₂ (v896483 S n (fun _ => s) A ⊞₂ ρ • w851296 W C) := by
    rw [w903466.w661912 (u₀ C) (v896483 S n (fun _ => s) A), ← (w408906 w056778 w819716 w115139 hfC w807590).2]
    exact w181844.w867783 w056778 w819716 w115139 hfC w807590
  have e2 : v896483 S n (fun _ => s) A ⊞₂ ρ • w851296 W C = v896483 S n (fun _ => s) E ⊞₂ ρ • w851296 W C := by
    have h := w717079 S hB (fun _ μ _ => hρ 0 μ) A C hAC
    rw [w379295] at h
    exact h.symm
  have w694113 : u₀ C ⊞₂ (v896483 S n (fun _ => s) E ⊞₂ ρ • w851296 W C) =
      v896483 S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • w851296 W C) :=
    (w181844.w867783 w469562 w813826 w739239 hfC w807590).symm
  have w601808 : w851296 W C = w851296 W (w886509 J) :=
    (w036615.Is.top w413845).symm.trans
      (w036615.Is.top ((w063112.w420725).2 (w787874 J)))
  have hX : w521195 (u₀ C ⊞₂ ρ • w851296 W C) := by
    have hk := w964890.w990904 (W := W) (hfC.w658189 w839042)
    have w195721 : w748083 (w851296 W (w886509 J)) :=
      ⟨J, (w866599 (w063112.w977788 J)).w658189 (w063112.w866709 J)⟩
    have h := (w524001 (w616543 J) ⟨w386961 (w063112.w977788 J), w195721⟩
      ⟨w114564.w555029 J, ⟨J, w114564.w732726 J⟩⟩ w415848 hk ρ).1
    rw [w601808]
    exact h
  have w711305 : v050344 C (u₀ C ⊞₂ ρ • w851296 W C) := w181844.w005887 hfC w807590
  have h5 : w530770 (v896483 S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • w851296 W C)) (w851296 W V) =
      w530770 (v896483 S n (fun _ => s) E) (w851296 W V) := by
    rw [w903466.w661912]
    exact w352282.w437832 w500892 hX w711305 (w739239.mono (w063112.w918754 E V))
      (w737560.mono (w063112.w240671 E V))
  rw [e1, e2, w694113, h5] at h3
  have w728137 : 0 ≤ δ₀ * w225675 (w851296 W V) := mul_nonneg hδ₀ w869904
  have hsplit : (δ + 3 * δ₀) * w225675 (w851296 W V) = δ * w225675 (w851296 W V) + δ₀ * w225675 (w851296 W V) + 2 * (δ₀ * w225675 (w851296 W V)) := by
    ring
  rw [hsplit]
  linarith

end w920300.v468098.w137839
