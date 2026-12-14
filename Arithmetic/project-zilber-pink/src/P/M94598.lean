module
public import P.M33943
public import P.M50351
public import P.M26134

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (η : w250134 p W.M) (s : OnePoint (w702044 p))

theorem w658784 {g : w328301} (hg : ∀ s', g • η.v892529 s' = η.v892529 s') (z : W.M.F) :
    w628217.v748064 s (g • z) η = w628217.v748064 s z η :=
  w471773 η s hg z

theorem w514653 {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : w131897 → Δ} (hT : Loc T) (hη : ∀ s', v050344 T (η.v892529 s'))
    {R : (w131897 → Γ) → W.M.F} (hR : w762319 R) (w181890 : Le R R) {E : w131897 → Γ} (hE : w369767 E) :
    0 ≤ w530770 (w628217.w220534 _ (R E)) η := by
  haveI : Infinite (OnePoint (w702044 p)) :=
    Infinite.of_injective (fun x : w702044 p => (x : OnePoint (w702044 p))) OnePoint.coe_injective
  refine ge_of_tendsto (w628217.w784594 (w628217.w220534 _ (R E)) η) (Filter.Eventually.of_forall fun s' => ?_)
  rw [w628217.w714518]
  exact w398690 hR w181890 hE ((hη s').w982659 hT)

theorem w198275 {Δ : Type} {T : w131897 → Δ} (hT : Loc T) (hη : ∀ s', v050344 T (η.v892529 s')) {u : W.M.F} (hu : w406324 u) :
    w628217.v748064 s u η ≤ w628217.v748064 s (w831599 T u) η := by
  obtain ⟨I₁, hI₁⟩ := hT
  obtain ⟨I₂, hI₂⟩ := hu
  have w578199 : DependsOn (v908891 T (w886509 I₂)) ((I₁ ∪ I₂ : Finset v642603) : Set v642603) := by
    intro x y hxy
    show (T x, w886509 I₂ x) = (T y, w886509 I₂ y)
    refine Prod.ext (hI₁ fun i hi => hxy i ?_) (funext fun i => hxy i ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ i.2)
  have w372514 : w964890 (I₁ ∪ I₂) u := (hI₂.mono fun ω ω' h => congrArg Prod.snd h).w658189 w578199
  have w462333 : DependsOn T ((I₁ ∪ I₂ : Finset v642603) : Set v642603) :=
    hI₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  exact w370602 η s w462333 w372514 fun g hg => w658784 η s (fun s' => hη s' g hg) u

theorem w882649 {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : w131897 → Δ} (hT : Loc T) (hη : ∀ s', v050344 T (η.v892529 s'))
    {L : w131897 → Γ} {Y : w131897 → Θ} (hL : w369767 L) (w396579 : Indep L Y) (w420806 : w704569 L T) (w492727 : w704569 Y T)
    {x R : (w131897 → Γ) → W.M.F} (hx : w762319 x) (hR : w762319 R) (hxR : w762319 fun E => x E ⊞₂ R E) (hle : Le x R)
    (w181890 : Le R R) {z' : W.M.F} (hz' : w521195 z') (w088945 : v050344 Y z') :
    w628217.v748064 s (x L ⊞₂ z') η ≤ w628217.v748064 s (R L ⊞₂ z') η := by
  have hfix : ∀ {w223361 : Type} {Z : w131897 → w223361} {u v : W.M.F}, v050344 Z u → v050344 Z v → v050344 Z (u ⊞₂ v) :=
    fun hu w573381 => (w140289 _).1.box _ hu _ w573381
  obtain ⟨A, hA, w074880⟩ := w264918 Γ hT
  have w108873 : w704569 (v908891 L Y) T := fun ω ω' h => Prod.ext (w420806 ω ω' h) (w492727 ω ω' h)
  have w748681 : Indep A L := w074880.mono (fun _ _ h => h) w420806
  have w106164 : Indep (v908891 A L) Y := ((w074880.mono (fun _ _ h => h) w108873).v084743 w396579).1
  have w194020 : w369767 (v908891 (fun ω => L ω + -A ω) A) := (w250976.2 ⟨hL, hA, w748681.symm⟩).w153800 fun a => -a
  have w569935 : w369767 (fun ω => L ω + -A ω) := w194020.v206528
  have hV : ∀ {u : W.M.F}, v050344 A u → v050344 (v908891 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have w403742 : ∀ {u : W.M.F}, v050344 L u → v050344 (v908891 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have w783233 : ∀ {u : W.M.F}, v050344 (fun ω => L ω + -A ω) u → v050344 (v908891 A L) u := fun h => h.mono fun ω ω' h => by
    have h1 : A ω = A ω' := congrArg Prod.fst h
    have h2 : L ω = L ω' := congrArg Prod.snd h
    show L ω + -A ω = L ω' + -A ω'
    rw [h1, h2]
  have w414016 : ∀ {w223361 : Type} {Z : w131897 → w223361} {u : W.M.F}, w704569 Z T → v050344 Z u → v050344 T u := fun w512847 h => h.mono w512847
  have w249014 := hR.eqv.v062926 w569935
  have w597550 := hR.w252960 _ w569935
  have w086941 := hR.w252960 _ hL
  have e1 : x L ⊞₂ R (fun ω => L ω + -A ω) = x A ⊞₂ R (fun ω => L ω + -A ω) := by
    have h := hle A (fun ω => L ω + -A ω) w194020.swap
    have hsum : (fun ω => A ω + (L ω + -A ω)) = L := funext fun ω => by abel
    rwa [hsum] at h
  have e2 : R L ⊞₂ R A = R (fun ω => L ω + -A ω) ⊞₂ R A := by
    have h := w181890 (fun ω => L ω + -A ω) A w194020
    have hsum : (fun ω => L ω + -A ω + A ω) = L := funext fun ω => by abel
    rwa [hsum] at h
  have s1 := w628217.w935685 η s (x L ⊞₂ z') (R fun ω => L ω + -A ω)
  have p1 := w514653 η hT hη hR w181890 w569935
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω => L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω) := by
    rw [w661912 (x L) z', ← (w408906 w106164.symm hz' w088945 (w403742 (hx.eqv.v062926 hL)) (w783233 w249014)).2, e1]
  have s2 := w628217.w935685 η s (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) (R A)
  have p2 := w514653 η hT hη hR w181890 hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (w408906 w106164.symm hz' w088945 (hfix (hV (hx.eqv.v062926 hA)) (w783233 w249014)) (hV (hR.eqv.v062926 hA))).2,
      w661912 (x A), ← (w408906 w194020.v255836 w597550 w249014 (hx.eqv.v062926 hA) (hR.eqv.v062926 hA)).2,
      w661912 (x A) (R A), (w408906 w194020.v255836 w597550 w249014 (hR.eqv.v062926 hA) (hx.eqv.v062926 hA)).2, ← e2,
      ← (w408906 w748681.symm w086941 (hR.eqv.v062926 hL) (hR.eqv.v062926 hA) (hx.eqv.v062926 hA)).2,
      (w408906 w106164.symm hz' w088945 (w403742 (hR.eqv.v062926 hL)) (hV (hfix (hR.eqv.v062926 hA) (hx.eqv.v062926 hA)))).2,
      w661912 (z' ⊞₂ R L), w661912 (R A) (x A)]
  have hu : v050344 T (z' ⊞₂ R L) := hfix (w414016 w492727 w088945) (w414016 w420806 (hR.eqv.v062926 hL))
  have w050942 : Loc (v908891 A T) := by
    obtain ⟨I₁, h₁⟩ := hA.1
    obtain ⟨I₂, h₂⟩ := hT
    refine ⟨I₁ ∪ I₂, fun ω ω' h => Prod.ext (h₁ fun i hi => h i ?_) (h₂ fun i hi => h i ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi))
  have hfst : ∀ {u : W.M.F}, v050344 A u → v050344 (v908891 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hsnd : ∀ {u : W.M.F}, v050344 T u → v050344 (v908891 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have w243587 : w406324 ((x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L)) := (hfix (hfst (hxR.eqv.v062926 hA)) (hsnd hu)).w982659 w050942
  have w624511 := w198275 η s hT hη w243587
  rw [w106827 w074880 (fun _ _ h => h) (hxR.w252960 A hA) (hxR.eqv.v062926 hA) hu,
    (show w831599 T (z' ⊞₂ R L) = z' ⊞₂ R L from w999090 ((w140289 T).1.w014900 (w140289 T).2) hu)] at w624511
  rw [r1] at s1
  rw [r2] at s2
  rw [w661912 (R L) z']
  linarith

theorem w704368 {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : w131897 → Γ'} {Y : w131897 → Γ}
    {w847231 : w131897 → Fin N → Γ} (hYW : w369767 (v908891 Y w847231)) (w467514 : Indep L (v908891 Y w847231)) {z : W.M.F} (hz : w521195 z)
    (w811480 : v050344 L z) {e : (w131897 → Γ) → W.M.F} (he : w762319 e) (c : ℝ≥0) (σ : Fin N → w328301)
    (w519287 : ∀ j, w205776 (σ j) L = L) (w943716 : ∀ j, w205776 (σ j) Y = fun ω => Y ω + w847231 ω j)
    (w079547 : ∀ j s', σ j • η.v892529 s' = η.v892529 s') :
    w628217.v748064 s (z ⊞₂ e Y) η - c * w530770 (w851296 W Y) (e Y) - w225675 (e Y) * dist η (w628217.w220534 _ (c • w851296 W w847231)) / √(N : ℝ) ≤
      w628217.v748064 s z η :=
  w866721 η s hN hYW w467514 hz w811480 he c σ w519287 w943716 w079547

end w883580.Cone
