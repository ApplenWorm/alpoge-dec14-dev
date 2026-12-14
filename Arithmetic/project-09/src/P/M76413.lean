module

public import P.M38815

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K}

abbrev w271977 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (w007973 q) :=
  w582376 q (v522024.v347674 g fun j => z.step (R - j))

theorem w624561 {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : w553964 A = ∑ j ∈ Finset.range e, a j) :
    w224881 A = ∑ j ∈ Finset.range e, (M.v296260 - a j) := by
  simp [w224881, h, w038050]

theorem w443410 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : w327685 z R) {q : ℕ}
    (hq : 2 * R ≤ q) : w224881 (w271977 g z R q) = q * w418327 z R - w287016 z R := by
  rw [w667788, ← w683273 hz hq]
  refine Finset.sum_congr rfl fun d _ => w624561 ?_
  rw [v522024.v347674, w042289.w669972 (w042289.w489767 (w879700 hg _)), w918782,
    Finset.sum_range fun j => w553964 (z.step (R - j))]

variable [Infinite K]

theorem w000704 {k : ℕ} (D : v999155 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.w492462 ≤ q) :
    ∑ v, w224881 (w271977 (D.g v) (D.z v) (D.R v) q) - w224881 (⨅ v, w271977 (D.g v) (D.z v) (D.R v) q) =
      w287016 (D.v565840.v892529 s) D.w492462 - ∑ v, w287016 (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : w224881 (⨅ v, w271977 (D.g v) (D.z v) (D.R v) q) =
      q * w418327 (D.v565840.v892529 s) D.w492462 - w287016 (D.v565840.v892529 s) D.w492462 := by
    rw [w239054, w667788, ← w683273 (D.w093978 hs) hq]
    exact Finset.sum_congr rfl fun d _ => w624561 (D.w933723 hs (d + 1))
  have h₂ : w418327 (D.v565840.v892529 s) D.w492462 = ∑ v, w418327 (D.z v) (D.R v) := by
    simp only [w418327, D.w818702 hs, v999155.w492462, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => w443410 (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem w596179 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)

theorem w032496 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, w327685 (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, w224881 (w271977 (w004295 (v343061 p t)) (y t) R q) - w224881 (⨅ t, w271977 (w004295 (v343061 p t)) (y t) R q) =
      w287016 (w674138 (w977391 p K) (w252820 p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, w287016 (y t) R := by
  let e : OnePoint (ZMod p) ≃ Fin (w977391 p K).card :=
    (Equiv.ofBijective (fun t => (⟨v343061 p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩ : w977391 p K))
      ⟨fun _ _ h => (v343061 p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (w977391 p K).equivFin
  let D := w272594 (w977391 p K) (w252820 p y) R
  have he : ∀ t, ((w977391 p K).equivFin.symm (e t)).1 = v343061 p t := fun t =>
    congrArg Subtype.val ((w977391 p K).equivFin.symm_apply_apply _)
  have hg : ∀ t, D.g (e t) = w004295 (v343061 p t) := fun t => congrArg w004295 (he t)
  have hz : ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, w272594, w252820, he, Function.leftInverse_invFun (v343061 p).injective t, (hy t).w381057]
  have hR : D.w492462 = (p + 1) * R := by
    rw [v999155.w492462, ← e.sum_comp, ← w596179]
    simp [D, w272594]
  have h := w000704 D (w420380 OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

end w097391
end w357961.w080701
