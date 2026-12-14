module

public import P.M96634
public import P.M86931

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R}
open w903466

private theorem w088478 {L : Type*} [w694147 L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [Or.inr le_top, Or.inl bot_le, h]

namespace w392143
variable (C : M.w392143) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem w794721 (x : M.F) : w530770 (C.w267956 x) (C.w267956 V) = w530770 x V := by
  refine C.w513112 x fun j a => ?_
  rcases hC j with h | h | ⟨b, h⟩ <;> rw [h]
  exacts [Or.inr le_top, Or.inl bot_le, (le_total a b).imp (V.anti ·) (V.anti ·)]

private theorem w138804 {x : M.F} {A : ℝ≥0} (hx : w560912.v804745 x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.w267956 x) (C.w267956 y) := by
  have hg : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a := fun j => by
    rcases hC j with h | h | ⟨a, h⟩
    exacts [⟨0, .inl h⟩, ⟨0, .inr (.inl h)⟩, ⟨a, .inr (.inr h)⟩]
  choose g hg using hg
  set s := Finset.univ.image g
  set W := w560912.comp _ (w560912.w307387 s (2 * A)) V
  have hxW : ∀ j a, C.c j ≤ (x ⊞₂ W).step a ∨ (x ⊞₂ W).step a ≤ C.c j := fun j a =>
    w088478 (hg j) (w560912.w784991 s hx V (by simp [s]) a)
  have hW : ∀ j a, C.c j ≤ W.step a ∨ W.step a ≤ C.c j := fun j a =>
    w088478 (hg j) (w560912.w996848 _ V (g j) a)
  have w046396 (z : M.F) : C.w267956 (z ⊞₂ W) = C.w267956 z ⊞₂ C.w267956 W := by
    simpa [w768032] using
      C.w954380.w939713 (x := z) (y := W) (by simpa [w768032] using C.w513112 z hW)
  have hn (z : M.F) : w225675 (C.w267956 z) = w225675 z := by simpa [w768032] using C.w954380.w785356 z
  have hdist : dist (x ⊞₂ W) (y ⊞₂ W) = dist (C.w267956 (x ⊞₂ W)) (C.w267956 (y ⊞₂ W)) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, v758105, v758105, hn, hn, w044525 (C.w267956 _),
      C.w513112 _ hxW, w044525]
  refine (w560912.w837806 s (2 * A) V x y).trans ?_
  rw [hdist, w046396, w046396]
  simpa using w933315 (C.w267956 x) (C.w267956 W) (C.w267956 y) (C.w267956 W)

theorem w176407 (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.w267956 x) (C.w267956 y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, A, -, hz, hxz⟩ := w560912.w020530 x (half_pos hε)
  have hshift : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x z ≤
      ⨅ t : ℝ≥0, dist (z ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have h := w933315 x (t • V) z (t • V)
    rw [dist_self, add_zero] at h
    refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ t).trans ?_)
    linarith [dist_triangle (x ⊞₂ t • V) (z ⊞₂ t • V) (y ⊞₂ t • V)]
  linarith [C.w138804 hC hz y, dist_triangle (C.w267956 z) (C.w267956 x) (C.w267956 y),
    dist_comm x z, (by simpa [w768032] using C.w954380.w178083.dist_le_mul z x :
      dist (C.w267956 z) (C.w267956 x) ≤ dist z x)]
end w392143

theorem w475742 {W : M.F} (hW : (Set.range W.step).Finite) :
    ∃ (C : M.w392143) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.w267956 W = C.w216017 v := by
  obtain ⟨n, β, hβ, htop, hrep⟩ := w560912.w761673 hW
  let c : Fin (n + 2) → M.Sub Unit := fun k => ⨆ i : Fin (n + 1), ⨆ _ : (k : ℕ) ≤ i, W.step (β i)
  have w133489 : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (k : ℕ) ≤ i → W.step (β i) ≤ c k :=
    fun k i h => le_iSup₂ (f := fun (i : Fin (n + 1)) (_ : (k : ℕ) ≤ i) => W.step (β i)) i h
  have w501957 : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (i : ℕ) ≤ k → c k ≤ W.step (β i) :=
    fun k i h => iSup₂_le fun i' h' => W.anti (hβ.monotone (Fin.le_def.2 (h.trans h')))
  let C : M.w392143 :=
    { n := n + 1, c := c
      anti := fun k k' h =>
        iSup₂_mono' fun i hi => ⟨i, (Fin.le_def.1 h).trans hi, le_rfl⟩
      first := top_unique (htop ▸ w133489 0 0 (by simp))
      last := bot_unique (iSup₂_le fun i hi => by simp at hi; omega) }
  refine ⟨C, β, fun k => ?_, C.w939571 (fun j => w501957 _ j (by simp)) fun j a h => ?_⟩
  · by_cases hk : (k : ℕ) ≤ n
    · refine Or.inr ⟨β ⟨k, by omega⟩, le_antisymm (w501957 _ _ le_rfl) ?_⟩
      rw [hrep]
      exact iSup₂_le fun i hi => w133489 k i (hβ.le_iff_le.1 hi)
    · exact Or.inl (bot_unique (iSup₂_le fun i hi => by omega))
  · rw [hrep a]
    exact iSup₂_le fun i hi => w133489 _ i (by simpa using hβ.lt_iff_lt.1 (h.trans_le hi))

theorem w408919 (V : M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : M.w392143) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.w267956 V) (C.w216017 v) < ε := by
  obtain ⟨W, hfin, hW, hVW⟩ := w560912.w095859 V hε
  obtain ⟨C, v, hC, hgr⟩ := w475742 hfin
  refine ⟨C, v, fun j => (hC j).elim (.inr ∘ .inl) fun ⟨a, h⟩ => h ▸ hW a, ?_⟩
  rw [← hgr]
  simpa [w392143.w768032] using (C.w954380.w178083.dist_le_mul V W).trans_lt (by simpa using hVW)
end w322504

end w357961
