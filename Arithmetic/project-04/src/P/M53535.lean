import P.M71590
import P.M83746

noncomputable section

namespace w439130.w705092.Cone
open w351061 MvPolynomial NumberField w439130.V w439130.V.w618655 w374723 w439130.w056610.w637777

variable {n r : ℕ}

abbrev w523590.v399641 (X : w523590 n) (x : Fin (r + 1) → X.K) (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) : Pair where
  K := X.K
  M := r
  x := x
  x_zero := h₀
  x_ne := hx
  w501751 := top
  n := n
  w107538 := X.D
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

section
variable {X : w523590 n} {x : Fin (r + 1) → X.K} (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) {T : Fin n → Fin (r + 1)}

theorem w523590.w593344 (hT : x ∘ T = X.τ) {s : ℕ} (h : X.w889322 s x) :
    w260337 s (X.v399641 x h₀ hx top) T ∧ w798481.w360299 (X.v399641 x h₀ hx top) T := by
  refine ⟨⟨h.1, hT ▸ X.basis.1, fun b => hT ▸ h.2 b, fun _ => ⟨by simp, ?_⟩⟩, fun i j => ?_⟩
  · simpa [MvPolynomial.support_one] using Nat.one_le_two_pow
  · simpa [← hT, @eq_comm _ i j] using X.dual j i

theorem w523590.w281520 (u : Fin n → X.K) : (X.v399641 x h₀ hx top).w965591 u = w927390 X.D u :=
  (Matrix.det_transpose _).symm
end

theorem w693919 {G : ℕ → ℕ} (hG : w767388 G) (s : ℕ) : 2 * s + 2 ≤ G^[2] s := by
  have h₁ : s + 2 ≤ G^[1] s := hG.w188650 s
  have h₂ : s + 2 + (s + 2) ≤ G^[2] s := hG.v707039 h₁ h₁
  omega

theorem w654715.v343273 (present : w654715) (X : w523590 n) {s : ℕ} (hs : w678714 s X.τ) :
    ∃ (r : ℕ) (x : Fin (r + 1) → X.K) (T : Fin n → Fin (r + 1)), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ gen x = ⊤ ∧ x ∘ T = X.τ ∧
      X.w889322 (2 * s + 2) x := by
  obtain ⟨d, y, T, inj, zero, one, top, hT, hy⟩ := (present n X).2 s hs
  have ne : ∀ i, T i ≠ 0 := fun i h => X.basis.1.ne_zero i (by rw [← hT]; simp [h, zero])
  refine ⟨d, y ∘ Fin.succ, fun i => (T i).pred (ne i), one, fun b h => Fin.succ_ne_zero b (inj (h.trans zero.symm)),
    top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)), ?_, (Nat.le_succ _).trans hy.1, fun b => hy.2 _⟩
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [zero]
    exact zero_mem _
  · ext i
    simp [← hT]

section
variable {K E ι : Type} [Field K] [Field E] [NumberField E] (w : w877358 E)

theorem v812545 : v875870.w877358.norm w = w.norm := funext fun _ => by cases w <;> rfl

theorem w262823 : v875870.w877358.w370835 w = w.w370835 := by cases w <;> rfl

theorem w684574 (N : ℕ+) : v875870.w877358.bound w N = w.bound N := by
  rw [v875870.w877358.bound, w877358.bound, v812545]

theorem w279887 (u : ι → E) : v875870.w625083 w u = w.w625083 u := by
  rw [v875870.w625083, w877358.w625083, v812545, w262823]

omit [NumberField E] in
theorem v994837 (z : w267866 K E) : (⟨z.A, z.φ⟩ : v294081 K E).val = z.val := rfl

theorem w822256 : v875870.v038148 = v038148 := rfl
end

theorem w777505 (h : v875870.w110534) : w110534 := fun F _ _ => by
  simpa only [v812545, w262823, w684574] using h F

end w439130.w705092.Cone
