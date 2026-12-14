module

public import P.M62551

@[expose] public section

open scoped NNReal

noncomputable section

namespace w357961.w080701.w894829

open w903466 v767560

variable {Γ Δ Θ : Type}

theorem w656511 (Z : w131897 → Γ) : w704569 Z Z := fun _ _ h => h
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem w733382 (f : Γ → Δ) (Z : w131897 → Γ) : w704569 (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
theorem w473203 {Z : w131897 → Γ} {Y : w131897 → Δ} {Y' : w131897 → Θ} (h : Indep Z (v908891 Y Y')) :
    Indep Z Y := h.mono (w656511 Z) (w918754 Y Y')
theorem w067952 {Z : w131897 → Γ} {Y : w131897 → Δ} {Y' : w131897 → Θ} (h : Indep Z (v908891 Y Y')) :
    Indep Z Y' := h.mono (w656511 Z) (w240671 Y Y')

theorem w731748 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') :
    ∃ (g : w328301) (I I' : Finset v642603),
    Disjoint I I' ∧ DependsOn (w205776 g Z) (I : Set v642603) ∧ DependsOn (w205776 g Z') (I' : Set v642603) :=
  let ⟨g, I, hI, w578199⟩ := w380137.w731748 (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact w063112.w262259 fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), w578199 true, w578199 false⟩
theorem w601567 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I : Set v642603} (h : DependsOn Z I)
    (h' : w704569 Z' Z) : DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem w276712 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z' Z) (g : w328301) :
    w704569 (w205776 g Z') (w205776 g Z) := fun _ _ e => h _ _ e

variable [Fintype Γ]

theorem w855205 {E E' : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (w745764 : w369767 E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : w328301, w205776 g E = E' ∧ w205776 g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.v908891 h.1 h.2.1) (Loc.v908891 h'.1 h'.2.1)
    fun c => by simp only [v908891, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, w745764.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, v908891, w205776] using hg⟩

theorem w973782 {K : Type} [Field K] {W : w058570 K} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x)
    {E E' : w131897 → Γ} (hE : w369767 E) (w745764 : w369767 E') : w225675 (x E) = w225675 (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 w745764.1 fun c => by rw [hE.2, w745764.2]
  have w593422 : g • (0 : W.M.F) = 0 := by
    simpa only [w903466.zero_smul'] using smul_comm g (0 : NNReal) (0 : W.M.F)
  rw [← hg, ← hx g E hE, w225675, w225675, ← dist_smul g (x E) 0, w593422]

variable [AddCommGroup Γ]

theorem shift {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (κ : Δ → Γ) :
    w369767 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.w381272 hE fun z => Equiv.addRight (κ z)

structure v810589 (A D : w131897 → Γ) (Z : w131897 → Δ) : Prop where
  w368121 : w369767 A
  w947007 : w369767 D
  indA : Indep A (v908891 D Z)
  w160686 : Indep D Z

theorem w445927 {A : w131897 → Γ} {Z : w131897 → Δ} (hA : w369767 A) (h : Indep A Z) :
    ∃ D, v810589 A D Z := by
  obtain ⟨D, hD, ind⟩ := w264918 Γ (Loc.v908891 hA.1 h.2.1)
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
  have h' := shift h.w368121 h.indA κ; ⟨h'.1, h.w947007, h'.2, h.w160686⟩

theorem right (κ : Δ → Γ) : v810589 A (fun ω => D ω + κ (Z ω)) Z :=
  have h' := shift h.w947007 h.w160686 κ
  ⟨h.w368121, h'.1, h.indA.mono (w656511 A) fun _ _ e => by simp_all [v908891], h'.2⟩

end v810589

end w357961.w080701.w894829
