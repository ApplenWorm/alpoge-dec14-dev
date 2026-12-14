module
public import P.M07097
import P.M18764
import P.M53909
import P.M77897
import P.M65838

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}

theorem w308155 {k' : ℕ} (D : v999155 M k) (D' : v999155 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).v933416 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.v565840.step (a + (∑ v, q v : ℤ)) = D.v565840.step a := by
  let R₁ : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R₂ : Fin k' → ℕ := Function.extend e (fun v => ((R₁ v : ℤ) + q v).toNat) 0
  have h₁ : ∀ v, w327685 (D.z v) (R₁ v) := fun v => (D.int v).mono (Nat.le_add_right _ _)
  have hR : ∀ v, (R₂ (e v) : ℤ) = R₁ v + q v := fun v => by
    simp only [R₂, R₁, e.injective.extend_apply]
    omega
  have hoff : ∀ w ∉ Set.range e, R₂ w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ (by simpa using hw)
  have h₂ : ∀ w, w327685 (D'.z w) (R₂ w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      refine hz v ▸ ((D.int v).v933416 (q v)).mono ?_
      have := hR v
      simp only [R₁] at this ⊢
      omega
    · exact h0 w hw ▸ hoff w hw ▸ w327685.v665726
  have w181890 : ((w942256.w669143 D' R₂ h₂).w492462 : ℤ) = (w942256.w669143 D R₁ h₁).w492462 + ∑ v, q v := by
    change ((∑ w, R₂ w : ℕ) : ℤ) = ((∑ v, R₁ v : ℕ) : ℤ) + ∑ v, q v
    push_cast
    rw [← Finset.sum_add_distrib]
    exact (Fintype.sum_of_injective e e.injective _ _ (by simpa using hoff) fun v => (hR v).symm).symm
  rw [← w942256.w786522 D' R₂ h₂, ← w942256.w786522 D R₁ h₁]
  exact w942256.w370180 (w942256.w550002 (D := w942256.w669143 D R₁ h₁)
    (D' := w942256.w669143 D' R₂ h₂) hg hz h0 hR hoff) w181890 a

theorem w519466 {k' : ℕ} (D : v999155 M k) (D' : v999155 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).v933416 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.v565840.v892529 (c • p) = (D.v565840.v892529 p).v933416 (∑ v, q v : ℤ) := by
  refine w560912.ext (funext fun b => ?_)
  change (D'.v565840.step b).v892529 (c • p) = (D.v565840.step (b - (∑ v, q v : ℤ))).v892529 p
  rw [w657597.w407761 _ _ hc, ← w308155 D D' e q hg hz h0, sub_add_cancel]

theorem w471612 (D D' : v999155 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.v565840.step a ≤ D'.v565840.step a :=
  w657597.v186788.2 fun e => by
    simpa only [v747052.Sub.w830938] using w942256.w564458 (f := 1) hg.symm
      (fun v b => by simpa only [v747052.Sub.w830938] using hz v b) a e

theorem w872631 (D D' : v999155 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.v565840.step a = (D.v565840.step a).w091073 γ := by
  have h : ∀ v, w327685 (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← w942256.w786522 D' D.R h a]
  exact w942256.w387875 (D := D) (D' := w942256.w669143 D' D.R h) γ hg hz rfl (D.v498322 a)

theorem w385312 (D D' : v999155 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.v565840.v892529 p = D.v565840.v892529 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) := by
  refine w560912.ext (funext fun a => ?_)
  change (D'.v565840.step a).v892529 p = (D.v565840.step a).v892529 _
  rw [w872631 D D' (Matrix.nonsingInvUnit γ (isUnit_iff_ne_zero.2 hγ)) hg hz a, w657597.w154097]
  rfl

theorem w465458 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (D : v999155 M k) (D' : v999155 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = w322504.w842033 φ hφ (D.z v)) (a : ℝ) :
    D'.v565840.step a = (D.v565840.step a).hom φ := by
  obtain ⟨R, hR, hR'⟩ := w942256.w532006 D D'
  rw [← w942256.w786522 D' R hR' a, ← w942256.w786522 D R hR a]
  exact w657597.ext (funext fun e => w942256.w877383 (D := w942256.w669143 D R hR)
    (D' := w942256.w669143 D' R hR') (w524309 φ hφ) hg (fun v b => hz v ▸ rfl) rfl
    ((w942256.w669143 D R hR).v498322 a) e)

theorem w052004 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (D : v999155 M k) (D' : v999155 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = w322504.w842033 φ hφ (D.z v)) (p : K × K) :
    D'.v565840.v892529 p = w322504.w842033 φ hφ (D.v565840.v892529 p) := by
  refine w560912.ext (funext fun a => ?_)
  change (D'.v565840.step a).v892529 p = φ.app Unit ((D.v565840.step a).v892529 p)
  rw [w465458 φ hφ D D' hg hz a, w657597.w884748 _ φ hφ]

theorem w761647 {N : w322504.{0} K} (d : w322504.w976979 M N) (D : v999155 M k) (D' : v999155 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.w392085 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    w225675 (D.v565840.v892529 p) ≤ w225675 (D'.v565840.v892529 p') := by
  obtain ⟨R, hR, hR'⟩ := w942256.w532006 D D'
  set E := w942256.w669143 D R hR
  set E' := w942256.w669143 D' R hR'
  have hE := E.w584842 hp
  have w745764 := E'.w584842 hp'
  rw [w942256.w618172] at hE w745764
  have hm : ∑ v, (E'.z v).v463997 = ∑ v, (E.z v).v463997 :=
    Finset.sum_congr rfl fun v _ => (congrArg w560912.v463997 (hz v)).trans (d.w011751 _)
  rw [show E'.w492462 = E.w492462 from rfl, hm, d.v296260] at w745764
  have hs := Finset.sum_le_sum (s := Finset.range (2 * E.w492462)) fun e _ =>
    (d.w554937 _ _).symm.trans_le (w322504.w168669 (w979658 d E E' hg rfl hz (e + 1)))
  nlinarith [w603083 (D.v565840.v892529 p), w603083 (D'.v565840.v892529 p')]

theorem w467005 (D : v999155 M k) (f : M.tov747052.w775052) (hf : ∀ v a, ((D.z v).step a).v945542 f ≤ (D.z v).step a) :
    (∀ e, (D.w915440 e).v945542 f ≤ D.w915440 e) ∧ (∀ e e', (D.w977455 e e').v945542 f ≤ D.w977455 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.v565840.v892529 p).step a).v945542 f ≤ (D.v565840.v892529 p).step a := by
  have h₂ : ∀ e e', (D.w977455 e e').v945542 f ≤ D.w977455 e e' := fun e e' => w942256.w852769 rfl rfl hf e e'
  refine ⟨fun e => w942256.w582610 rfl rfl hf e, h₂, fun p _ a => ?_⟩
  rw [v999155.w567093]
  exact w942256.w909469 (𝔟 := D.w629235 (D.v498322 a)) (w359321 := D.w629235 (D.v498322 a)) (h₂ _) p

theorem w107194 (n n' : M.F) (hn : w560912.w880964 n n') (D : v999155 M k) (hk : ∀ v, w560912.w746031 n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : w560912.w746031 n n' (D.v565840.v892529 p) := fun a => by
  have hw := (D.w686196 (𝒰 := {S | w560912.w911999 n n' S}) (fun v b => .gen (hk v b)) (D.v498322 a) (D.v498322 a)).1
  have h := w322504.w029264 hn (fun U hU => hU) (hw.map (w781849 p _))
  rwa [w322504.w530824, w322504.w530824, ← D.w515711 _ hp, ← v999155.w567093] at h

theorem w095113 (c : v174840 M) (D D' : v999155 M k) (hg : D'.g = D.g)
    (hk : ∀ v, w560912.w746031 c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.v565840.v892529 p = D.v565840.v892529 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, w775305, total, w373349, steps, -, w990904⟩ := c.v420153
  refine (w560912.w044329 (fun α β => w942256.w524022 (n := ∑ v, a v) w775305 total steps
    (fun m α => ?_) α β) ?_).symm
  ·
    let w806956 : v999155 M k := ⟨D.g, D.det, D.w560302, fun v => (D.z v).v933416 (a v * m : ℤ),
      fun v => D.R v + (a v * m : ℤ).natAbs, fun v => (D.int v).v933416 _⟩
    have hs := w308155 D w806956 (Function.Embedding.refl _) (fun v => (a v * m : ℤ))
      (fun v => ⟨1, (one_smul K _).symm⟩) (fun v => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) α
    have hb : α + ((∑ v, a v : ℕ) : ℝ) * m = α + ((∑ v, (a v * m : ℤ) : ℤ) : ℝ) := by
      push_cast [Finset.sum_mul]
      rfl
    change ((D.v565840.step α).v892529 p).v945542 (π m) ≤ (D'.v565840.step (α + ((∑ v, a v : ℕ) : ℝ) * m)).v892529 p
    rw [hb, ← hs]
    exact w942256.w909469 (fun e => w942256.w564458 (D := w806956) hg (fun v b => by
      rw [hz v]; exact w942256.w840072 w373349 (fun b m => (w990904 _).1 (hk v b) m) (a v) m b) _ e) p
  · rw [v999155.w818702 _ hp, v999155.w818702 _ hp]
    simp only [hz, w560912.w115079, w560912.w064075, Finset.sum_add_distrib]
    push_cast [Finset.sum_mul]
    rfl

end w904492
end w357961
