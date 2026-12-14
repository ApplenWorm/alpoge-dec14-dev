module

public import P.M59365
public import P.M75497
public import P.M70989
public import P.M11882

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w121671

open w883580 w357961 w357961.w080701 w903466
open v477383 w063112

variable {w : w883580.w178017}

theorem w249740 {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (w167635 : w318935 ν pt) {A : w131897 → Γ} {X : w131897 → Δ} (w611673 : w369767 (v908891 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, w904492.w327685 (y v) R) (hy' : ∀ v, w904492.w327685 (y' v) R')
    (hs : ∀ v, w904492.w327685 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, v050344 A (y v)) (hX : ∀ v, v050344 X (y' v)) :
    dist ((w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y R hy).v565840.v892529
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y' R' hy').v565840.v892529
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h
    have h3 := w167635.1
    rw [h.1, h.2] at h3
    simp at h3
  obtain ⟨J, w513829⟩ := w611673.1
  have w662867 : DependsOn A (J : Set v642603) := by
    intro ω ω' h
    exact congrArg Prod.fst (w513829 h)
  have w422429 : DependsOn X (J : Set v642603) := by
    intro ω ω' h
    exact congrArg Prod.snd (w513829 h)
  obtain ⟨g₀, I', w752982, hex⟩ := w070184 J J
  have w484783 : DependsOn (w205776 g₀ X) (I' : Set v642603) := by
    have h := hex.v006956 (J := ∅) (by simp) (Z := X) (by simpa using w422429)
    simpa using h
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 w752982).1.symm
  have w767853 : w369767 A := w063112.w812984 w611673
  have hUY : w369767 (w205776 g₀ X) := (w063112.w949131 w611673).w205776 g₀
  have w797287 : w369767 (v908891 A (w205776 g₀ X)) := w250976.2 ⟨w767853, hUY, w188743 w662867 w484783 hdisj⟩
  obtain ⟨g, hgA, w711106⟩ := w058781 w611673.1 w797287.1 (w664926 w611673 w797287)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, v050344 (w205776 g₀ X) (g • y' v) := fun v => by
    rw [← w711106]
    exact (hX v).smul g
  have hint : ∀ v, w904492.w327685 (g • y v) R := fun v => w075803.w352097.w028290 (hy v) g
  have hint' : ∀ v, w904492.w327685 (g • y' v) R' := fun v => w075803.w352097.w028290 (hy' v) g
  have hints : ∀ v, w904492.w327685 (g • (y v ⊞₂ y' v)) (R + R') := fun v => w075803.w352097.w028290 (hs v) g
  have w046396 : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.tow058570.w648701 g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, w904492.w327685 (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← w046396 v]
    exact hints v
  have key := w139509.w690242 hν w167635 w797287 (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix w662867 w484783 hdisj
  have w501155 : ∀ (u₁ w188269 : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, w904492.w327685 (u₁ v) S)
      (h₂ : ∀ v, w904492.w327685 (w188269 v) S), u₁ = w188269 →
      (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) u₁ S h₁).v565840.v892529
          ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) w188269 S h₂).v565840.v892529
          ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ w188269 S h₁ h₂ e
    subst e
    rfl
  have w926895 := w788333.w008348 (fun v => w004295 (ν v)) (fun v => w734484 (ν v))
    (w318072 hν) g (fun v => y v ⊞₂ y' v) (R + R') hs hints hp
  have E2 := w788333.w008348 (fun v => w004295 (ν v)) (fun v => w734484 (ν v))
    (w318072 hν) g y' R' hy' hint' hp
  have w209888 := w788333.w008348 (fun v => w004295 (ν v)) (fun v => w734484 (ν v))
    (w318072 hν) g y R hy hint hp
  have L1 := w501155 (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (w046396 v).symm)
  have w556393 := w501155 (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans w926895, E2, w556393.symm.trans w209888] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.tow058570.w648701 g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end w920300.w121671
