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

private theorem w674347 (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem w088478 {L : Type*} [w694147 L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace w392143
variable (C : M.w392143) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem w794721 (x : M.F) : w530770 (C.w267956 x) (C.w267956 V) = w530770 x V :=
  C.w513112 x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem w138804 {x : M.F} {A : ℝ≥0} (hx : w560912.v804745 x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.w267956 x) (C.w267956 y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (w560912.w837806 (Finset.univ.image g) (2 * A) V x y).trans ?_
  have w512847 := fun j a => w088478 (hg j)
    (w560912.w996848 (w560912.w307387 (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => w088478 (hg j)
    (w560912.w784991 _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize w560912.comp _ (w560912.w307387 (Finset.univ.image g) (2 * A)) V = Z at w512847 hX ⊢
  have iso : dist (C.w267956 (y ⊞₂ Z)) (C.w267956 (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    w560912.w327571 _ _ _ (C.w513112 _ hX)
  have box : ∀ z, C.w267956 (z ⊞₂ Z) = C.w267956 z ⊞₂ C.w267956 Z := fun z =>
    C.w954380.w939713 (C.w513112 z w512847)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using w933315 _ (C.w267956 Z) _ (C.w267956 Z)

theorem w176407 (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.w267956 x) (C.w267956 y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.w267956 x) (C.w267956 y) + 2 * dist x (x.v311397 n)) atTop
      (𝓝 (dist (C.w267956 x) (C.w267956 y))) := by
    simpa using ((w560912.w829514 x).const_mul 2).const_add (dist (C.w267956 x) (C.w267956 y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := w138804 C hC (w560912.w750666 x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.v311397 n) ≤
      ⨅ t : ℝ≥0, dist (x.v311397 n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := w933315 x (t • V) (x.v311397 n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (w674347 V x y) t, dist_triangle (x ⊞₂ t • V) (x.v311397 n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.w267956 x) (C.w267956 (x.v311397 n)) ≤ dist x (x.v311397 n) := by
    simpa [w392143.w768032] using C.w954380.w178083.dist_le_mul x (x.v311397 n)
  linarith [dist_triangle_left (C.w267956 (x.v311397 n)) (C.w267956 y) (C.w267956 x)]
end w392143

theorem w475742 {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.w392143) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.w267956 W = C.w216017 v := by
  obtain ⟨n, β, mono, top, eq⟩ := w560912.w761673 hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    w392143.w939571 _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem w408919 (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.w392143) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.w267956 V) (C.w216017 v) < ε := by
  obtain ⟨W, fin, steps, w305471⟩ := V.w095859 hε
  obtain ⟨C, v, hC, e⟩ := w475742 fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [w392143.w768032] using C.w954380.w178083.dist_le_mul V W) w305471
end w322504

end w357961
