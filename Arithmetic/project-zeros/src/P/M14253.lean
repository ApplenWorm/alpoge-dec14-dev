module

public import P.M90789
public import P.M58996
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

namespace w920300.v476208

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

theorem w022869 {u : (w131897 → ZMod (p ^ n)) → W.M.F} (hu : Eqv u)
    (w850081 : ∀ E, w369767 E → (u E).v463997 = 0) (hN : ∀ E, w369767 E → w521195 (u E))
    (hfix : ∀ E, w369767 E → v050344 E (u E)) {η : ℕ → ℝ → ℝ≥0} (hη : w849085 n η) {ρ : ℝ≥0}
    (w036693 : ∀ m μ, η m μ ≤ ρ) {δ : ℝ}
    (hshift : ∀ E D' : w131897 → ZMod (p ^ n), w369767 (v908891 E D') →
      dist (u E ⊞₂ w255659 S n η D') (u (fun o => E o - D' o) ⊞₂ w255659 S n η D') ≤ δ)
    {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {Γ : Type} {V : w131897 → Γ} (hV : Loc V) :
    w530770 (u E) (w851296 W V) ≤ w530770 (w255659 S n η E) (w851296 W V) + δ * w225675 (w851296 W V) := by
  clear hu w850081
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have w736808 : DependsOn (v908891 E V) ((I₁ ∪ I₂ : Finset v642603) : Set v642603) :=
    w063112.w020749 hI₁ hI₂
  obtain ⟨C, J, w213934, hC, w413845⟩ := w945056 (ZMod (p ^ n)) (I₁ ∪ I₂)
  have w839042 : DependsOn C (J : Set v642603) := w063112.w963161 w413845
  have w500892 : Indep C (v908891 E V) := w188743 w839042 w736808 w213934.symm
  have hCE : Indep C E :=
    w500892.mono (w063112.w656511 C) (w063112.w918754 E V)
  have w634210 : Indep C V :=
    w500892.mono (w063112.w656511 C) (w063112.w240671 E V)
  have w323116 : w369767 (v908891 C E) := w250976.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, w948971⟩ : ∃ A : w131897 → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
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
  have w379295 : (fun ω => A ω + id (C ω)) = E := by
    funext ω
    rw [w948971]
    exact sub_add_cancel (E ω) (C ω)
  have w546710 := w005909 S hη
  have w589877 : w521195 (w255659 S n η A) := w546710.w252960 A hA
  have w066804 : v050344 A (w255659 S n η A) := w546710.eqv.v062926 hA
  have w001964 : w521195 (w255659 S n η E) := w546710.w252960 E hE
  have w806578 : v050344 E (w255659 S n η E) := w546710.eqv.v062926 hE
  have w737560 : v050344 V (w851296 W V) := w866599 ⟨I₂, hI₂⟩
  have w415848 : w521195 (u C) := hN C hC
  have hfC : v050344 C (u C) := hfix C hC
  have w807590 : v050344 C (ρ • w851296 W C) := w181844.w979112 (w866599 hC.1) ρ
  have h1 : w530770 (u E) (w851296 W V) ≤ w530770 (u E ⊞₂ w255659 S n η A) (w851296 W V) := by
    have hb := w903466.w828581 (w851296 W V) (u E) (w255659 S n η A)
    have hp := w086207 S hη hA (u := w851296 W V) (w737560.w982659 ⟨I₂, hI₂⟩)
    rw [w903466.w044525 (w851296 W V) (u E), w903466.w044525 (w851296 W V) (w255659 S n η A),
      w903466.w044525 (w851296 W V)] at hb
    linarith
  have h2 : w530770 (u E ⊞₂ w255659 S n η A) (w851296 W V) ≤
      w530770 (u C ⊞₂ w255659 S n η A) (w851296 W V) + δ * w225675 (w851296 W V) := by
    have hd := hshift E A w129952
    rw [w358378] at hd
    have hl := w903466.w000746 (w851296 W V) (u E ⊞₂ w255659 S n η A) (u C ⊞₂ w255659 S n η A)
    rw [w903466.w044525 (w851296 W V), w903466.w044525 (w851296 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd (w903466.w603083 (w851296 W V))
    linarith
  have h0 : w530770 (ρ • w851296 W C) (w851296 W V) = 0 :=
    w145035 w634210 (w521195.smul (w386961 hC.1) ρ) w807590 w737560
  have h3 : w530770 (u C ⊞₂ w255659 S n η A) (w851296 W V) ≤
      w530770 ((u C ⊞₂ w255659 S n η A) ⊞₂ ρ • w851296 W C) (w851296 W V) := by
    have hb := w903466.w828581 (w851296 W V) (u C ⊞₂ w255659 S n η A) (ρ • w851296 W C)
    rw [w903466.w044525 (w851296 W V) (u C ⊞₂ w255659 S n η A), w903466.w044525 (w851296 W V) (ρ • w851296 W C),
      w903466.w044525 (w851296 W V)] at hb
    linarith
  have e1 : (u C ⊞₂ w255659 S n η A) ⊞₂ ρ • w851296 W C = u C ⊞₂ (w255659 S n η A ⊞₂ ρ • w851296 W C) := by
    rw [w903466.w661912 (u C) (w255659 S n η A), ← (w408906 w056778 w589877 w066804 hfC w807590).2]
    exact w181844.w867783 w056778 w589877 w066804 hfC w807590
  have e2 : w255659 S n η A ⊞₂ ρ • w851296 W C = w255659 S n η E ⊞₂ ρ • w851296 W C := by
    have h := w465249 S id hη (fun μ _ => w036693 0 μ) hA w056778
    rw [w379295] at h
    exact h.symm
  have w694113 : u C ⊞₂ (w255659 S n η E ⊞₂ ρ • w851296 W C) = w255659 S n η E ⊞₂ (u C ⊞₂ ρ • w851296 W C) :=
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
  have h5 : w530770 (w255659 S n η E ⊞₂ (u C ⊞₂ ρ • w851296 W C)) (w851296 W V) = w530770 (w255659 S n η E) (w851296 W V) := by
    rw [w903466.w661912]
    exact w352282.w437832 w500892 hX w711305 (w806578.mono (w063112.w918754 E V))
      (w737560.mono (w063112.w240671 E V))
  rw [e1, e2, w694113, h5] at h3
  linarith

theorem w674235 {ξ η : ℕ → ℝ → ℝ≥0} (hξ : w849085 n ξ) (hη : w849085 n η)
    (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {Γ : Type} {V : w131897 → Γ}
    (hV : Loc V) :
    w530770 (w255659 S n ξ E) (w851296 W V) ≤ w530770 (w255659 S n η E) (w851296 W V) := by
  obtain ⟨B, hB⟩ := hη.2.1
  have hL := w299219 S hξ hη (fun i μ _ => hle i μ)
  have w704338 := w005909 S hξ
  have h := w022869 S w704338.eqv (fun E' w745764 => (w704338.w252960 E' w745764).v463997) w704338.w252960
    (fun E' w745764 => w704338.eqv.v062926 w745764) hη hB (δ := 0) ?_ hE hV
  · simpa using h
  · intro E' D' w193190
    have w286148 : w369767 (v908891 (fun o => E' o - D' o) D') := by
      have h' := w369767.w153800 w193190 (fun d => -d)
      simpa only [sub_eq_add_neg] using h'
    have h' := hL _ _ w286148
    simp only [sub_add_cancel] at h'
    rw [h', dist_self]

end w920300.v476208
