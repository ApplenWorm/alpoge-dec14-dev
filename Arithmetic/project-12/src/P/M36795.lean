module

public import P.M62551

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w080701.w894829
open w903466 v767560
variable {Γ Δ Θ : Type}

theorem w656511 (Z : w131897 → Γ) : w704569 Z Z := fun _ _ e => e
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem w733382 (f : Γ → Δ) (Z : w131897 → Γ) : w704569 (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem w473203 {Z : w131897 → Γ} {Y : w131897 → Δ} {Y' : w131897 → Θ} (h : Indep Z (v908891 Y Y')) : Indep Z Y :=
  h.mono (w656511 Z) (w918754 Y Y')
theorem w067952 {Z : w131897 → Γ} {Y : w131897 → Δ} {Y' : w131897 → Θ} (h : Indep Z (v908891 Y Y')) : Indep Z Y' :=
  h.mono (w656511 Z) (w240671 Y Y')

theorem w731748 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : ∃ (g : w328301) (I I' : Finset v642603),
    Disjoint I I' ∧ DependsOn (w205776 g Z) (I : Set v642603) ∧ DependsOn (w205776 g Z') (I' : Set v642603) := by
  obtain ⟨B, hB, hB'⟩ := h.w503276
  have back : ∀ {Θ : Type} {Y : v973332 v642603} {V : w131897 → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (w205776 B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← v973332.w529775 B.g.1, w651897, ← v973332.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.w205776 B.g⁻¹).w086469
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, w736670.2 (back hB),
    w736670.2 ((w183232 A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem w601567 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I : Set v642603} (h : DependsOn Z I) (h' : w704569 Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem w276712 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z' Z) (g : w328301) : w704569 (w205776 g Z') (w205776 g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem w855205 {E E' : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (w745764 : w369767 E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : w328301, w205776 g E = E' ∧ w205776 g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.v908891 h.2.1) (w745764.1.v908891 h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, w745764.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem w973782 {K : Type} [Field K] {W : w058570 K} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {E E' : w131897 → Γ}
    (hE : w369767 E) (w745764 : w369767 E') : w225675 (x E) = w225675 (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 w745764.1 fun c => by rw [hE.2, w745764.2]
  rw [← hx g E hE, w225675, w225675, ← dist_smul g, w834850]

variable [AddCommGroup Γ]
theorem shift {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (κ : Δ → Γ) :
    w369767 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.w381272 hE fun z => Equiv.addRight (κ z)

structure v810589 (A D : w131897 → Γ) (Z : w131897 → Δ) : Prop where
  w368121 : w369767 A
  w947007 : w369767 D
  indA : Indep A (v908891 D Z)
  w160686 : Indep D Z

theorem w445927 {A : w131897 → Γ} {Z : w131897 → Δ} (hA : w369767 A) (h : Indep A Z) : ∃ D, v810589 A D Z := by
  obtain ⟨D, hD, ind⟩ := w264918 Γ (hA.1.v908891 h.2.1)
  exact ⟨D, hA, hD, (ind.v084743 h).2, w067952 ind⟩

namespace v810589
variable {A D : w131897 → Γ} {Z : w131897 → Δ} (h : v810589 A D Z)
include h
omit [AddCommGroup Γ] in
theorem w638548 : Indep D (v908891 A Z) := (h.indA.v084743 h.w160686).2
omit [AddCommGroup Γ] in
theorem w433327 : Indep A Z := w067952 h.indA
omit [AddCommGroup Γ] in
theorem w405995 : w369767 (v908891 A D) := w250976.2 ⟨h.w368121, h.w947007, w473203 h.indA⟩
theorem left (κ : Γ × Δ → Γ) : v810589 (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.w368121 h.indA κ).1, h.w947007, (shift h.w368121 h.indA κ).2, h.w160686⟩
theorem right (κ : Δ → Γ) : v810589 A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.w368121, (shift h.w947007 h.w160686 κ).1,
    h.indA.mono (w656511 A) (w733382 (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (v908891 D Z)),
    (shift h.w947007 h.w160686 κ).2⟩
end v810589

end w357961.w080701.w894829
