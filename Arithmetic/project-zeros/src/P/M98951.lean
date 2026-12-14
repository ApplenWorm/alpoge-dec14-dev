module

public import P.M99512
import P.M43184
import P.M56694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w856741
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X P L : v287062 a}
private abbrev v259673 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Finset (OnePoint K) :=
  Finset.univ.map (v343061 p)
private abbrev w501155 (X : v287062 a) (v : OnePoint K) : M.F := X.w803705 (Function.invFun (v343061 p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem w589352 (s : OnePoint (ZMod p)) : v343061 p s ∈ v259673 K p :=
  Finset.mem_map_of_mem _ (Finset.mem_univ s)
private theorem v769162 : ((v259673 K p).card : ℝ) = p + 1 := by
  simp only [v259673, w845756, Nat.cast_add, Nat.cast_one]
private theorem w644605 (X : v287062 a) :
    ∀ v ∈ v259673 K p, w225675 (w501155 X v) = w225675 (X.w803705 OnePoint.infty) :=
  Finset.forall_mem_map.2 fun s _ => by simp only [w501155, w737623]; exact v287062.w272639 X s _
private theorem w815386 (h : v874542 L X) :
    ∀ v ∈ v259673 K p, w530770 (w501155 L v) (w501155 X v) = w087324 L X / 2 :=
  Finset.forall_mem_map.2 fun s _ => by simp only [w501155, w737623]; exact h.w236224 s
end
private theorem w548208 (X : v287062 a) : X.S = w225675 (v090231 p (v259673 K p) (w501155 X)) := by
  rw [v287062.w650580, w943002]
private theorem w686374 (h : L.w775541) :
    ∃ w : w250134 p M, w470615 (v259673 K p) (w501155 L) (w225675 (L.w803705 OnePoint.infty)) w := by
  refine w435863.w686374 ⟨Finset.forall_mem_map.2 fun s _ =>
    Finset.forall_mem_map.2 fun t _ hst => ?_, w644605 L⟩
    (by simp only [v259673, w845756]; exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp only [w501155, w737623]
    exact L.w447189 (ne_of_apply_ne _ hst)
  · rw [v769162, ← w548208, (w641189 L).1 h]
    linarith

variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM
private theorem w562260 (h : w970258 X P) : ∃ (d : ℝ) (φ : w250134 p M),
    v157942 (v259673 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • w501155 P v) (w501155 X) d φ := by
  have e : ((p : ℝ≥0) + 1) • (2 / ((p : ℝ≥0) + 1)) • P.w803705 OnePoint.infty =
      (2 : ℝ≥0) • P.w803705 OnePoint.infty := by
    rw [← mul_smul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨_, w016300 (Finset.card_pos.2 ⟨_, w589352 OnePoint.infty⟩) ?_
    (Finset.forall_mem_map.2 fun s _ => ?_)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.w803705 OnePoint.infty) (X.w803705 OnePoint.infty)) ?_⟩
  · simp only [w501155, ← w789660]
    exact (w548208 _).symm.trans (h.w368210.w455422 hM)
  · simp only [w501155, w737623, ← w789660]
    exact v287062.w523684 _ _ _ _
  · rw [← w548208, h.eq, w938749, ← e, w903466.v039638, v769162, dist_comm]
    push_cast
    ring
theorem w524341 (h : w970258 X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -w530770 (X.w803705 u) (P.w803705 s ⊞₂ X.w803705 t) ≤ (w087324 P X - w087324 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := w562260 hM h
  obtain ⟨w, hw⟩ := w686374 h.w368210
  have key := hφ.v645221 hw (w644605 P)
    (fun v w573381 => by rw [w644605 X v w573381]) (w815386 h.compat.symm)
    (by rw [v769162]; push_cast; field_simp)
    (by rw [div_lt_one (by positivity)]
        exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    (w589352 s) (w589352 t) (w589352 u) ((v343061 p).injective.ne hst)
  simp only [w501155, w737623] at key
  linarith [v287062.w220196 X OnePoint.infty, w206583 (X.f 0)]
theorem w926048 (h : w970258 X ((p : ℝ≥0) • L)) (hc : v874542 L X) {s t : OnePoint (ZMod p)}
    (hst : s ≠ t) (u) : -w530770 (L.w803705 u) (X.w803705 s ⊞₂ L.w803705 t) ≤ (w087324 X L - w087324 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := w562260 hM h
  obtain ⟨w, hw⟩ := w686374 ((w736591 hM).1 h.w368210)
  simp only [w501155, w789660, ← mul_smul] at hφ
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have key := hφ.v388482 hw (w644605 L) (fun v w573381 => by rw [w644605 X v w573381]) (w815386 hc)
    (by rw [v769162]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith)
    (w589352 s) (w589352 t) (w589352 u) ((v343061 p).injective.ne hst)
  simp only [w501155, w737623] at key
  linarith [v287062.w220196 L OnePoint.infty, w206583 (L.f 0), w044525 (X.f 0) (L.f 0)]

end w357961.w080701.w856741
