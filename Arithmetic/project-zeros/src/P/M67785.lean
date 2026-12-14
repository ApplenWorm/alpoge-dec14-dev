module

public import P.M08298
public import P.M40380
public import P.M63107
public import P.M29395
public import P.M25946
public import P.M97679

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

section Basic

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem w306761.w812984 {A : w131897 → Γ} {X : w131897 → Δ} (h : w369767 fun o => (A o, X o)) : w369767 A :=
  w369767.comp h (w668252 (Γ := Γ) (Φ := Δ))

theorem w306761.w949131 {A : w131897 → Γ} {X : w131897 → Δ} (h : w369767 fun o => (A o, X o)) : w369767 X :=
  w369767.comp h (w650351 (Φ := Γ) (Γ := Δ))

theorem w306761.w688170 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : w131897 → Γ}
    {X : w131897 → Δ} (h : w369767 fun o => (A o, X o)) : w369767 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact w369767.comp h (w546029 (Equiv.ofBijective _ hg))


theorem w879698 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') :
    Le act ξ y δ' := by
  exact ⟨h.1, fun A X w611673 => (h.2 A X w611673).trans hδ⟩

theorem w257263 {act : Γ → Δ → Γ} {ξ w005195 : w889322 w Γ} {y : w889322 w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : w623087 ξ w005195 e) : Le act w005195 y (δ + 2 * e) := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have hA := w306761.w812984 w611673
  have hA' := w306761.w812984 (w306761.w688170 h.1 w611673)
  have h1 := w933315 (w005195.Y A) (y.Y X) (ξ.Y A) (y.Y X)
  have h2 := w933315 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (w005195.Y fun o => act (A o) (X o)) (y.Y X)
  have e1 := hn A hA
  have e2 := hn _ hA'
  rw [dist_self, add_zero] at h1 h2
  rw [dist_comm] at e1
  have h3 := h.2 A X w611673
  calc _ ≤ dist (w005195.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (w005195.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ dist (w005195.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (w005195.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem w958393 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y y' : w889322 w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : w623087 y y' e) : Le act ξ y' (δ + 2 * e) := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have hX := w306761.w949131 w611673
  have e1 := hn X hX
  have h1 := w933315 (ξ.Y A) (y'.Y X) (ξ.Y A) (y.Y X)
  have h2 := w933315 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act (A o) (X o)) (y'.Y X)
  rw [dist_self, zero_add] at h1 h2
  have h3 := h.2 A X w611673
  rw [dist_comm (y'.Y X)] at h1
  calc _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X) := dist_triangle _ _ _
    _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem w854150 {Δ' : Type} [Fintype Δ'] {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Δ' → Δ} (hf : v527728 f) : Le (fun a d => act a (f d)) ξ (v663963 f hf y) δ := by
  refine ⟨fun d => h.1 (f d), fun A X w611673 => ?_⟩
  obtain ⟨hA, hX, hi⟩ := w250976.1 w611673
  have hX' : w369767 fun o => f (X o) := w369767.comp hX hf
  have hi' : Indep A fun o => f (X o) := hi.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
  have hU : w369767 fun o => (A o, f (X o)) := w250976.2 ⟨hA, hX', hi'⟩
  exact h.2 A (fun o => f (X o)) hU

theorem w522502 {Γ' : Type} [Fintype Γ'] {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) (e : Γ' ≃ Γ) :
    Le (fun a d => e.symm (act (e a) d)) (v663963 e (w546029 e) ξ) y δ := by
  refine ⟨fun d => (e.symm.bijective.comp (h.1 d)).comp e.bijective, fun A X w611673 => ?_⟩
  have hU : w369767 fun o => (e (A o), X o) := by
    have hg : Function.Bijective fun p : Γ' × Δ => (e p.1, p.2) :=
      (Equiv.prodCongr e (Equiv.refl Δ)).bijective
    exact w369767.comp w611673 (w546029 (Equiv.ofBijective _ hg))
  have h3 := h.2 (fun o => e (A o)) X hU
  show dist (ξ.Y (fun o => e (A o)) ⊞₂ y.Y X)
    (ξ.Y (fun o => e (e.symm (act (e (A o)) (X o)))) ⊞₂ y.Y X) ≤ δ
  simp only [Equiv.apply_symm_apply]
  exact h3

theorem v637389 {act : Γ → Δ → Γ} {ξ w005195 : w889322 w Γ} {y y' : w889322 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act w005195 y' δ') : Le act (add ξ w005195) (add y y') (δ + δ') := by
  exact w641980.v637389 h h'

theorem v455543 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : w889322 w Δ) : Le act ξ (add y p) δ := by
  exact w641980.v455543 h p

theorem w196144 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (c : ℝ≥0) :
    Le act (ξ.smul c) (y.smul c) (c * δ) := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  show dist (c • ξ.Y A ⊞₂ c • y.Y X) (c • ξ.Y (fun o => act (A o) (X o)) ⊞₂ c • y.Y X) ≤ c * δ
  rw [← w658576, ← w658576, w903466.v039638]
  exact mul_le_mul_of_nonneg_left (h.2 A X w611673) c.2

theorem w461069 {Θ w223361 : Type} [Fintype Θ] [Fintype w223361] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → w223361)
    (b : w223361 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (w062687 ρ φ (v665726 : w889322 w Γ)) (w062687 ρ ψ (v665726 : w889322 w Δ)) 0 := by
  exact w856758.w461069 hact ρ φ ψ b hb hφ

theorem w172352 {act act' : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act' ξ y δ') : Le (fun a d => act' (act a d) d) ξ y (δ + δ') := by
  refine ⟨fun d => ((h'.1 d).comp (h.1 d)), fun A X w611673 => ?_⟩
  have h1 := h.2 A X w611673
  have h2 := h'.2 (fun o => act (A o) (X o)) X (w306761.w688170 h.1 w611673)
  exact (dist_triangle _ _ _).trans (by linarith)

theorem w842262 {act act' : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (h₁ : ∀ a d, act' (act a d) d = a) (h₂ : ∀ a d, act (act' a d) d = a) : Le act' ξ y δ := by
  have hb' : ∀ d, Function.Bijective fun a => act' a d := fun d =>
    ⟨fun a b hab => by
      have := congrArg (fun x => act x d) hab
      simpa only [h₂] using this,
     fun a => ⟨act a d, h₁ a d⟩⟩
  refine ⟨hb', fun A X w611673 => ?_⟩
  have h3 := h.2 (fun o => act' (A o) (X o)) X (w306761.w688170 hb' w611673)
  have e : (fun o => act (act' (A o) (X o)) (X o)) = A := funext fun o => h₂ (A o) (X o)
  rw [e, dist_comm] at h3
  exact h3

theorem w920738 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (w145985 θ ξ) (w145985 θ y) δ := by
  exact w906757.w920738 h θ

theorem w432844 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {w643525 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => w643525 a d) (hfst : ∀ p d, (act p d).1 = w643525 p.1 d)
    {ξ : w889322 w (Γ × Φ)} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le w643525 (push ξ) y δ := by
  exact w694982.w432844 h₀ hfst h

theorem w892136 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {w643525 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = w643525 a p.1) {ξ : w889322 w Γ} {y : w889322 w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le w643525 ξ (push y) δ := by
  exact w694982.w892136 hsnd h

theorem w452072 {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {w643525 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => w643525 a d)
    (hfst : ∀ p r, (act p r).1 = w643525 p.1 r.1) {ξ : w889322 w (Γ × Φ)} {y : w889322 w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le w643525 (push ξ) (push y) δ := by
  exact w694982.w452072 h₀ hfst h

end Basic

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem w361091 {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, w889322 w (Γ α)} {G : ∀ α, w889322 w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (w889322.v361912 F) (w889322.v361912 G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  exact w465896.w361091 h

end Pi

end v477383

end w920300
