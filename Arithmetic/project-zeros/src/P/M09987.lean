module
public import P.M08298
import P.M84161
import P.M01722
import P.M94734
import P.M89781
import P.M74183
import P.M70893
import P.M68071
import P.M10674
import P.M94857
import P.M77547
import P.M20625
import P.M22129
import P.M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w712561

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem w065301 {Θ Λ : Type} {Y : w131897 → Θ} {Z : w131897 → Λ} (h : w704569 Y Z) {u : w.A.M.F}
    (hu : v050344 Y u) : v050344 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

private theorem w815253 {A : w131897 → ∀ α, ZMod (q' α)} {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {D : w131897 → ∀ α, ZMod (q'' α)} (hA : w369767 A) (hI : Indep A D) :
    (v780494 fun ω => ∃ α ∈ (Finset.univ : Finset σ), q' α ≤ (A ω α).val + (D ω α).val) ≤
      ∑ α, (q'' α : ℝ) / q' α := by
  refine (w883580.w370327 Finset.univ
    (fun α ω => q' α ≤ (A ω α).val + (D ω α).val)).trans (Finset.sum_le_sum fun α _ => ?_)
  have w238798 : w369767 fun ω => A ω α := ((w834876 (E := fun α ω => A ω α)).1 hA).1 α
  have w984921 : Indep (fun ω => A ω α) (fun ω => ((D ω α).val : ℤ)) :=
    hI.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by rw [h])
  have hV : ∀ ω, |((((D ω α).val : ℤ)) : ℝ)| ≤ (q'' α : ℝ) := by
    intro ω
    have := ZMod.val_lt (D ω α)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  refine le_trans (v724198.w344807 fun ω hω => ?_) (w401992 w238798 w984921 hV)
  intro heq
  simp only [w136914, v156606] at heq
  have h1 := ZMod.val_lt (A ω α + (((D ω α).val : ℤ) : ZMod (q' α)))
  omega

private theorem w331344 {Γ Δ : Type} [Fintype Γ] {D : w131897 → Δ} {C₁ C₂ : w131897 → Γ} (hD : Loc D)
    (h₁ : Loc C₁) (h₂ : Loc C₂) {τ h : ℝ} (hτ : 0 ≤ τ) (hpr : (v780494 fun o => C₁ o ≠ C₂ o) ≤ τ)
    (hh : Real.log (Fintype.card Γ) ≤ h) :
    dist (w851296 w.A.tow058570 (v908891 D C₁)) (w851296 w.A.tow058570 (v908891 D C₂)) ≤ 2 * w001460 τ h := by
  have w641926 : Loc (v908891 D C₁) := v724198.w863886 hD h₁ Prod.mk
  have w369588 : Loc (v908891 D C₂) := v724198.w863886 hD h₂ Prod.mk
  have hP : Loc (v908891 (v908891 D C₁) (v908891 D C₂)) := v724198.w863886 w641926 w369588 Prod.mk
  have e1 : H (v908891 (v908891 D C₁) (v908891 D C₂)) = H (v908891 C₁ (v908891 D C₂)) :=
    w900294 hP (v724198.w863886 h₁ w369588 Prod.mk)
      (fun ω ω' he => by
        simp only [v908891, Prod.mk.injEq] at he ⊢
        exact ⟨⟨he.2.1, he.1⟩, he.2⟩)
      (fun ω ω' he => by
        simp only [v908891, Prod.mk.injEq] at he ⊢
        exact ⟨he.1.2, he.2⟩)
  have e2 : H (v908891 (v908891 D C₁) (v908891 D C₂)) = H (v908891 C₂ (v908891 D C₁)) :=
    w900294 hP (v724198.w863886 h₂ w641926 Prod.mk)
      (fun ω ω' he => by
        simp only [v908891, Prod.mk.injEq] at he ⊢
        exact ⟨he.2, ⟨he.2.1, he.1⟩⟩)
      (fun ω ω' he => by
        simp only [v908891, Prod.mk.injEq] at he ⊢
        exact ⟨he.2.2, he.1⟩)
  have w463900 : Real.log ((Finset.univ : Finset Γ).card : ℝ) ≤ h := by rw [Finset.card_univ]; exact hh
  have w456038 := w006618 h₁ w369588 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hpr w463900
  have w713911 : (v780494 fun o => C₂ o ≠ C₁ o) ≤ τ := by
    simpa only [ne_comm] using hpr
  have w475049 := w006618 h₂ w641926 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ w713911 w463900
  rw [← e1] at w456038
  rw [← e2] at w475049
  have w532320 : 0 ≤ w001460 τ h := Real.sqrt_nonneg _
  have s1 : √(H (v908891 (v908891 D C₁) (v908891 D C₂)) - H (v908891 D C₂)) ≤ w001460 τ h :=
    (Real.sqrt_le_sqrt w456038).trans_eq (Real.sqrt_sq w532320)
  have s2 : √(H (v908891 (v908891 D C₁) (v908891 D C₂)) - H (v908891 D C₁)) ≤ w001460 τ h :=
    (Real.sqrt_le_sqrt w475049).trans_eq (Real.sqrt_sq w532320)
  have hd := w626059 (W := w.A.tow058570) w641926 w369588
  linarith

theorem w663962 (ρ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => w961946 a d) (v243971 ρ q' y)
      (w889322.v361912 fun α => (w889322.w780036 ρ : w889322 w (ZMod (q'' α))))
      (2 * ρ * w001460 (∑ α, (q'' α : ℝ) / q' α) S) := by
  classical
  refine ⟨fun d => ⟨fun a a' he => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod (q' α)), ?_⟩⟩,
    fun A D w727257 => ?_⟩
  · have := congrFun he α
    simp only [w961946] at this
    exact add_right_cancel this
  · funext α
    simp [w961946]
  obtain ⟨w020695, w575570, w551370⟩ := w250976.1 w727257
  obtain ⟨C, w792005, w690237⟩ := w264918 (∀ α, ZMod (q α)) w727257.1
  have hT : w369767 fun o => (C o, (A o, D o)) := w250976.2 ⟨w792005, w727257, w690237⟩
  let e1 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun r => (r.1.2, (r.1.1, r.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w857782 : w369767 fun o => ((A o, C o), D o) := w063112.w523873 hT e1
  obtain ⟨hAC, -, w028399⟩ := w250976.1 w857782
  let e2 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((w961946 p.2.1 p.2.2,
        fun α => w961946 p.1 p.2.1 α - ((w961946 p.2.1 p.2.2 α).val : ZMod (q α))), p.2.2)
      invFun := fun r => (fun α => r.1.2 α + ((r.1.1 α).val : ZMod (q α)) -
          ((r.1.1 α - ((r.2 α).val : ZMod (q' α))).val : ZMod (q α)),
        (fun α => r.1.1 α - ((r.2 α).val : ZMod (q' α)), r.2))
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) (Prod.ext (funext fun α => ?_) rfl) <;>
          simp [w961946]
      right_inv := by
        rintro ⟨⟨a, c⟩, d⟩
        refine Prod.ext (Prod.ext (funext fun α => ?_) (funext fun α => ?_)) rfl <;>
          simp [w961946] }
  let w694113 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) :=
    { toFun := fun p => (w961946 p.1 p.2.1, p.2)
      invFun := fun r => (fun α => r.1 α - ((r.2.1 α).val : ZMod (q α)), r.2)
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [w961946]
      right_inv := by
        rintro ⟨b, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [w961946] }
  set B : w131897 → ∀ α, ZMod (q α) := fun o => w961946 (C o) (A o) with hB
  set A' : w131897 → ∀ α, ZMod (q' α) := fun o => w961946 (A o) (D o) with hA'
  set C' : w131897 → ∀ α, ZMod (q α) := fun o α => B o α - ((A' o α).val : ZMod (q α)) with hC'
  set C'' : w131897 → ∀ α, ZMod (q α) := fun o α => C o α - ((D o α).val : ZMod (q α)) with hC''
  have w944431 : w369767 fun o => ((A' o, C' o), D o) := w063112.w523873 hT e2
  obtain ⟨w244747, -, w795344⟩ := w250976.1 w944431
  have w828013 : w369767 fun o => (B o, (A o, D o)) := w063112.w523873 hT w694113
  have w955620 : w369767 B := (w250976.1 w828013).1
  have w456023 : w369767 C' := (w250976.1 w244747).2.1
  have w794052 : Indep D (v908891 A C) := w028399.symm
  have w117537 : Indep D (v908891 A' C') := w795344.symm
  have w464974 : w704569 C (v908891 A C) := fun ω ω' h => (Prod.mk.inj h).2
  have w427552 : w704569 A (v908891 A C) := fun ω ω' h => (Prod.mk.inj h).1
  have w397530 : w704569 C' (v908891 A' C') := fun ω ω' h => (Prod.mk.inj h).2
  have w617631 : w704569 A' (v908891 A' C') := fun ω ω' h => (Prod.mk.inj h).1
  have w134881 : Indep D C := w794052.mono (fun _ _ h => h) w464974
  have w628205 : Indep D C' := w117537.mono (fun _ _ h => h) w397530
  have w969555 : (fun o => w961946 (C' o) (A' o)) = B := by
    funext o α
    simp [w961946, hC']
  have w953869 : w704569 B (v908891 A C) := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show w961946 (C ω) (A ω) = w961946 (C ω') (A ω')
    rw [h1, h2]
  have w515200 : w704569 B (v908891 A' C') := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← congrFun w969555 ω, ← congrFun w969555 ω']
    show w961946 (C' ω) (A' ω) = w961946 (C' ω') (A' ω')
    rw [h1, h2]
  have w578895 : (v780494 fun o => C'' o ≠ C' o) ≤ ∑ α, (q'' α : ℝ) / q' α := by
    refine le_trans (v724198.w344807 fun ω w713276 => ?_) (w815253 w020695 w551370)
    by_contra hcon
    push Not at hcon
    apply w713276
    funext α
    have hlt := hcon α (Finset.mem_univ _)
    have hd : (((D ω α).val : ZMod (q' α))).val = (D ω α).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have w573381 : (A ω α + ((D ω α).val : ZMod (q' α))).val = (A ω α).val + (D ω α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    show C ω α - ((D ω α).val : ZMod (q α)) =
      (C ω α + ((A ω α).val : ZMod (q α))) - (((A ω α + ((D ω α).val : ZMod (q' α))).val : ℕ) : ZMod (q α))
    rw [w573381, Nat.cast_add]
    ring
  have hs0 : 0 ≤ ∑ α, (q'' α : ℝ) / q' α := Finset.sum_nonneg fun α _ => by positivity
  have hcard : Real.log (Fintype.card (∀ α, ZMod (q α)) : ℝ) ≤ S := by
    have : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    rw [this]; exact hS
  have w760904 : Loc C'' := v724198.w863886 w792005.1 w575570.1 fun c d α => c α - ((d α).val : ZMod (q α))
  have w036682 := w331344 (w := w) w575570.1 w760904 w456023.1 hs0 w578895 hcard
  have w707145 : w851296 w.A.tow058570 (v908891 D C) = w851296 w.A.tow058570 (v908891 D C'') := by
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hC''] at this
      rw [h1] at this
      exact sub_left_inj.mp this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      simp only [hC'', h1, h2]
  set P := (w889322.v361912 fun α => (w889322.w780036 ρ : w889322 w (ZMod (q'' α)))).Y D with w799076
  have w005573 : v050344 D P := (w889322.v361912 fun α => (w889322.w780036 ρ : w889322 w (ZMod (q'' α)))).fix D w575570
  have w978589 : P.v463997 = 0 := (w889322.v361912 fun α => (w889322.w780036 ρ : w889322 w (ZMod (q'' α)))).mean D w575570
  have w788995 : P = ρ • w851296 w.A.tow058570 D := by
    have hpi := (w834876 (E := fun α o => D o α)).1 w575570
    show (w381257 Finset.univ fun α => ρ • w851296 w.A.tow058570 (fun o => D o α)) = ρ • w851296 w.A.tow058570 D
    rw [← w357961.w080701.w024786, w883580.w950493 (A := w.A) hpi.2 (fun α => (hpi.1 α).1)]
  set R := w690944 ρ q' y with hR
  have w207605 : (v243971 ρ q' y).Y A = w831599 A (R.Y (v908891 A C)) := w870069 R A C hAC
  have w385143 : (v243971 ρ q' y).Y A' = w831599 A' (R.Y (v908891 A' C')) := w870069 R A' C' w244747
  have hu : R.Y (v908891 A C) = y.Y B ⊞₂ ρ • w851296 w.A.tow058570 C := rfl
  have hu' : R.Y (v908891 A' C') = y.Y B ⊞₂ ρ • w851296 w.A.tow058570 C' := by
    show y.Y (fun o => w961946 (C' o) (A' o)) ⊞₂ _ = _
    rw [w969555]
  have w190356 : v050344 (v908891 A C) (ρ • w851296 w.A.tow058570 C) :=
    w065301 w464974 (w889322.w750315 (w := w) ρ C w792005)
  have w318066 : v050344 (v908891 A' C') (ρ • w851296 w.A.tow058570 C') :=
    w065301 w397530 (w889322.w750315 (w := w) ρ C' w456023)
  have w319376 : v050344 (v908891 A C) (y.Y B) := w065301 w953869 (y.fix B w955620)
  have w968746 : v050344 (v908891 A' C') (y.Y B) := w065301 w515200 (y.fix B w955620)
  have e_1 : w831599 (v908891 D A) (P ⊞₂ R.Y (v908891 A C)) = P ⊞₂ w831599 A (R.Y (v908891 A C)) :=
    w680648 (W := w.A.tow058570) w794052 w427552 (w518011 w978589) w005573 (R.fix _ hAC)
  have e_2 : w831599 (v908891 D A') (P ⊞₂ R.Y (v908891 A' C')) = P ⊞₂ w831599 A' (R.Y (v908891 A' C')) :=
    w680648 (W := w.A.tow058570) w117537 w617631 (w518011 w978589) w005573 (R.fix _ w244747)
  have w963259 : ∀ v : w.A.M.F, w831599 (v908891 D A') v = w831599 (v908891 D A) v := by
    refine w542026 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ?_
      show w961946 (A ω) (D ω) = w961946 (A ω') (D ω')
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hA', w961946, h1] at this
      exact add_right_cancel this
  have hN := (w408906 (W := w.A.tow058570) w794052 (w518011 w978589) w005573 w190356 w319376).2
  have hN' := (w408906 (W := w.A.tow058570) w117537 (w518011 w978589) w005573 w318066 w968746).2
  calc dist ((v243971 ρ q' y).Y A ⊞₂ P) ((v243971 ρ q' y).Y A' ⊞₂ P)
      = dist (P ⊞₂ (v243971 ρ q' y).Y A) (P ⊞₂ (v243971 ρ q' y).Y A') := by
        rw [w661912 ((v243971 ρ q' y).Y A), w661912 ((v243971 ρ q' y).Y A')]
    _ = dist (w831599 (v908891 D A) (P ⊞₂ R.Y (v908891 A C))) (w831599 (v908891 D A) (P ⊞₂ R.Y (v908891 A' C'))) := by
        rw [w207605, w385143, ← e_1, ← e_2, w963259]
    _ ≤ dist (P ⊞₂ R.Y (v908891 A C)) (P ⊞₂ R.Y (v908891 A' C')) := v155653.w646289 _ _ _
    _ = dist ((P ⊞₂ ρ • w851296 w.A.tow058570 C) ⊞₂ y.Y B) ((P ⊞₂ ρ • w851296 w.A.tow058570 C') ⊞₂ y.Y B) := by
        rw [hu, hu', w661912 (y.Y B), w661912 (y.Y B), hN, hN']
    _ ≤ dist (P ⊞₂ ρ • w851296 w.A.tow058570 C) (P ⊞₂ ρ • w851296 w.A.tow058570 C') + dist (y.Y B) (y.Y B) :=
        w903466.w933315 _ _ _ _
    _ = ρ * dist (w851296 w.A.tow058570 (v908891 D C'')) (w851296 w.A.tow058570 (v908891 D C')) := by
        rw [dist_self, add_zero, w788995, ← w903466.w658576, ← w903466.w658576,
          ← (w878789 (W := w.A.tow058570) w134881).1, ← (w878789 (W := w.A.tow058570) w628205).1,
          w903466.v039638, w707145]
    _ ≤ ρ * (2 * w001460 (∑ α, (q'' α : ℝ) / q' α) S) := mul_le_mul_of_nonneg_left w036682 ρ.2
    _ = 2 * ρ * w001460 (∑ α, (q'' α : ℝ) / q' α) S := by ring

end w920300.w712561
