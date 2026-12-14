module
public import P.M19487
public import P.M05742
public import P.M50049
public import P.M90789
public import P.M58996
public import P.M01645
public import P.M62594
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

namespace w920300.w651662.w693728

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w080701.w063112 w357961.w560388 w903466 v767560 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w321081 {u : (w131897 → Fin (r + 1) → ZMod (p ^ n)) → W.M.F}
    (hN : ∀ E, w369767 E → w521195 (u E)) (hfix : ∀ E, w369767 E → v050344 E (u E)) {η : ℕ → ℝ → ℝ≥0}
    (hη : w849085 n η) {ρ : ℝ≥0} (w036693 : ∀ m μ, η m μ ≤ ρ)
    (hshift : ∀ E D' : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 (v908891 E D') →
      u E ⊞₂ v896483 S n (fun _ => η) D' = u (fun o => E o - D' o) ⊞₂ v896483 S n (fun _ => η) D')
    {E : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hE : w369767 E) {Γ : Type} {V : w131897 → Γ} (hV : Loc V)
    {Y : W.M.F} (hY : v050344 V Y) :
    w530770 (u E) Y ≤ w530770 (v896483 S n (fun _ => η) E) Y := by
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have w736808 : DependsOn (v908891 E V) ((I₁ ∪ I₂ : Finset v642603) : Set v642603) :=
    w063112.w020749 hI₁ hI₂
  obtain ⟨C, J, w213934, hC, w413845⟩ := w945056 (Fin (r + 1) → ZMod (p ^ n)) (I₁ ∪ I₂)
  have w839042 : DependsOn C (J : Set v642603) := w063112.w963161 w413845
  have w500892 : Indep C (v908891 E V) := w188743 w839042 w736808 w213934.symm
  have hCE : Indep C E :=
    w500892.mono (w063112.w656511 C) (w063112.w918754 E V)
  have w634210 : Indep C V :=
    w500892.mono (w063112.w656511 C) (w063112.w240671 E V)
  have w323116 : w369767 (v908891 C E) := w250976.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, w948971⟩ : ∃ A : w131897 → Fin (r + 1) → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have w120795 : w369767 (v908891 A E) := by
    have h := w369767.w381272 w323116 (fun e => Equiv.subLeft e)
    rw [w948971]
    simpa only [Equiv.subLeft_apply] using h
  have w129952 : w369767 (v908891 E A) := w120795.swap
  have hAC : w369767 (v908891 A C) := by
    have h := w369767.w153800 w323116.swap (fun c => -c)
    rw [w948971]
    simpa only [sub_eq_add_neg] using h
  have hA : w369767 A := hAC.v206528
  have w056778 : Indep A C := hAC.v255836
  have w469562 : Indep E C := hCE.symm
  have w358378 : (fun ω => E ω - A ω) = C := by
    funext ω
    rw [w948971]
    exact sub_sub_cancel (E ω) (C ω)
  have w379295 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [w948971]
    exact sub_add_cancel (E ω) (C ω)
  have w546710 := w339247 S (fun _ : Fin (r + 1) => hη)
  have w589877 : w521195 (v896483 S n (fun _ => η) A) := w546710.w252960 A hA
  have w066804 : v050344 A (v896483 S n (fun _ => η) A) := w546710.eqv.v062926 hA
  have w001964 : w521195 (v896483 S n (fun _ => η) E) := w546710.w252960 E hE
  have w806578 : v050344 E (v896483 S n (fun _ => η) E) := w546710.eqv.v062926 hE
  have w415848 : w521195 (u C) := hN C hC
  have hfC : v050344 C (u C) := hfix C hC
  have w807590 : v050344 C (ρ • w851296 W C) := w181844.w979112 (w866599 hC.1) ρ
  have w238798 : ∀ α, w369767 fun ω => A ω α :=
    fun α => ((w834876 (E := fun α ω => A ω α)).1 hA).1 α
  have hpos : 0 ≤ w530770 (v896483 S n (fun _ => η) A) Y := by
    rw [w903466.w044525]
    refine le_trans ?_ (w667358 _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [w903466.w044525]
    exact w086207 S hη (w238798 α) (hY.w982659 ⟨I₂, hI₂⟩)
  have h1 : w530770 (u E) Y ≤ w530770 (u E ⊞₂ v896483 S n (fun _ => η) A) Y := by
    have hb := w903466.w828581 Y (u E) (v896483 S n (fun _ => η) A)
    rw [w903466.w044525 Y (u E), w903466.w044525 Y (v896483 S n (fun _ => η) A), w903466.w044525 Y] at hb
    linarith
  have h2 : u E ⊞₂ v896483 S n (fun _ => η) A = u C ⊞₂ v896483 S n (fun _ => η) A := by
    have hd := hshift E A w129952
    rw [w358378] at hd
    exact hd
  have h3 : w530770 (u C ⊞₂ v896483 S n (fun _ => η) A) Y ≤
      w530770 ((u C ⊞₂ v896483 S n (fun _ => η) A) ⊞₂ ρ • w851296 W C) Y := by
    have hb := w903466.w828581 Y (u C ⊞₂ v896483 S n (fun _ => η) A) (ρ • w851296 W C)
    have h0 : w530770 (ρ • w851296 W C) Y = 0 := w145035 w634210 (w521195.smul (w386961 hC.1) ρ) w807590 hY
    rw [w903466.w044525 Y (u C ⊞₂ v896483 S n (fun _ => η) A), w903466.w044525 Y (ρ • w851296 W C),
      w903466.w044525 Y] at hb
    linarith
  have e1 : (u C ⊞₂ v896483 S n (fun _ => η) A) ⊞₂ ρ • w851296 W C =
      u C ⊞₂ (v896483 S n (fun _ => η) A ⊞₂ ρ • w851296 W C) := by
    rw [w903466.w661912 (u C) (v896483 S n (fun _ => η) A), ← (w408906 w056778 w589877 w066804 hfC w807590).2]
    exact w181844.w867783 w056778 w589877 w066804 hfC w807590
  have e2 : v896483 S n (fun _ => η) A ⊞₂ ρ • w851296 W C = v896483 S n (fun _ => η) E ⊞₂ ρ • w851296 W C := by
    have h := w717079 S (fun _ : Fin (r + 1) => hη) (fun _ μ _ => w036693 0 μ) A C hAC
    rw [w379295] at h
    exact h.symm
  have w694113 : u C ⊞₂ (v896483 S n (fun _ => η) E ⊞₂ ρ • w851296 W C) =
      v896483 S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • w851296 W C) :=
    (w181844.w867783 w469562 w001964 w806578 hfC w807590).symm
  have w601808 : w851296 W C = w851296 W (w886509 J) :=
    (w036615.Is.top w413845).symm.trans
      (w036615.Is.top ((w063112.w420725).2 (w787874 J)))
  have hX : w521195 (u C ⊞₂ ρ • w851296 W C) := by
    have hk := w964890.w990904 (W := W) (hfC.w658189 w839042)
    have w195721 : w748083 (w851296 W (w886509 J)) :=
      ⟨J, (w866599 (w063112.w977788 J)).w658189 (w063112.w866709 J)⟩
    have h := (w524001 (w616543 J) ⟨w386961 (w063112.w977788 J), w195721⟩
      ⟨w114564.w555029 J, ⟨J, w114564.w732726 J⟩⟩ w415848 hk ρ).1
    rw [w601808]
    exact h
  have w711305 : v050344 C (u C ⊞₂ ρ • w851296 W C) := w181844.w005887 hfC w807590
  have h5 : w530770 (v896483 S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • w851296 W C)) Y = w530770 (v896483 S n (fun _ => η) E) Y := by
    rw [w903466.w661912]
    exact w352282.w437832 w500892 hX w711305 (w806578.mono (w063112.w918754 E V))
      (hY.mono (w063112.w240671 E V))
  rw [e1, e2, w694113, h5] at h3
  rw [h2] at h1
  linarith

def w839386 (s : ZMod (p ^ n)) : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) where
  toFun := w786356 s
  invFun := w786356 (-s)
  left_inv x := by
    simp only [w786356, Matrix.mulVec_mulVec, w700195, neg_add_cancel, w582252, Matrix.one_mulVec]
  right_inv x := by
    simp only [w786356, Matrix.mulVec_mulVec, w700195, add_neg_cancel, w582252, Matrix.one_mulVec]

theorem w909289 (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)))
    {E E' : w131897 → Fin (r + 1) → ZMod (p ^ n)} (h : w369767 (v908891 E E')) :
    w369767 (v908891 (fun ω => e (E ω)) fun ω => e (E' ω)) := by
  have h1 := w369767.w381272 h (fun _ => e)
  have h2 := w369767.w381272 h1.swap (fun _ => e)
  exact h2.swap

theorem w325653 {t : w228079 r} (ht : w192414 n t) {η : ℕ → ℝ → ℝ≥0} (hη : w849085 n η)
    (hle : ∀ i m μ, t i m μ ≤ η m μ) (v : v617641) (E D' : w131897 → Fin (r + 1) → ZMod (p ^ n))
    (w193190 : w369767 (v908891 E D')) :
    w497057 S n t E v ⊞₂ v896483 S n (fun _ => η) D' =
      w497057 S n t (fun o => E o - D' o) v ⊞₂ v896483 S n (fun _ => η) D' := by
  have w286148 : w369767 (v908891 (fun o => E o - D' o) D') := by
    have h' := w369767.w153800 w193190 (fun d => -d)
    simpa only [sub_eq_add_neg] using h'
  have hD : w369767 D' := w286148.swap.v206528
  cases v with
  | none =>
    have hL := w086902 S (A := t ∘ Fin.rev) (B := fun _ => η) (fun i => ht _) (fun _ => hη)
      (fun α i μ _ => hle _ i μ) _ _ w286148
    simp only [sub_add_cancel] at hL
    simp only [w497057, w541456]
    exact hL
  | some v =>
    have w704184 : w192414 n (fun _ : Fin (r + 1) => η) := fun _ => hη
    have hc := w974247 S w704184 (fun _ => rfl) hD (some v)
    have hp := w909289 (w839386 (r := r) (v : ZMod (p ^ n))) w286148
    have hL := w086902 S (A := t) (B := fun _ => η) ht (fun _ => hη) (fun α i μ _ => hle α i μ) _ _ hp
    simp only [w839386, Equiv.coe_fn_mk, w786356, ← Matrix.mulVec_add, sub_add_cancel] at hL
    simp only [w497057, w085783, w786356] at hc ⊢
    rw [← hc]
    exact hL

theorem w797204 (w512847 : w369767 Z) {t : w228079 r} (ht : w192414 n t) {η : ℕ → ℝ → ℝ≥0}
    (hη : w883580.w849085 n η) (hle : ∀ i m μ, t i m μ ≤ η m μ) (u : v617641) {Γ : Type} {V : w131897 → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : v050344 V Y) :
    w530770 (w497057 S n t Z u) Y ≤ w530770 (w883580.Cone.v896483 S n (fun _ => η) Z) Y := by
  obtain ⟨ρ, hρ⟩ := hη.2.1
  exact w321081 S (u := fun E => w497057 S n t E u) (fun E hE => w328026 S ht hE u)
    (fun E hE => w119199 S ht hE u) hη hρ (w325653 S ht hη hle u) w512847 hV hY

end w920300.w651662.w693728
