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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X P L : v287062 a}

private abbrev v259673 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (v343061 p)
private abbrev w501155 (X : v287062 a) (v : OnePoint K) : M.F := X.w803705 (Function.invFun (v343061 p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem w589352 (s : OnePoint (ZMod p)) : v343061 p s ∈ v259673 K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem v769162 : ((v259673 K p).card : ℝ) = p + 1 := by rw [w845756, Nat.cast_succ]
private theorem w548208 (X : v287062 a) : X.S = w225675 (v090231 p (v259673 K p) (w501155 X)) := by rw [w650580, w943002]

private theorem w686374 (h : L.w775541) :
    ∃ w : w250134 p M, w470615 (v259673 K p) (w501155 L) (w225675 (L.w803705 OnePoint.infty)) w := by
  have star : w435863 (v259673 K p) (w501155 L) (w225675 (L.w803705 OnePoint.infty)) := by
    refine ⟨fun u hu v w573381 ne => L.w447189 ?_, fun _ _ => L.w272639 _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 w573381
    rw [w737623, w737623]
    exact fun e => ne (congrArg _ e)
  refine star.w686374 ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [w845756]
    omega
  · rw [← w548208, (w641189 L).1 h, v769162]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM
private theorem w562260 (h : w970258 X P) : ∃ (d : ℝ) (φ : w250134 p M),
    v157942 (v259673 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • w501155 P v) (w501155 X) d φ := by
  have w144029 := h.w368210.w455422 hM
  rw [w548208] at w144029
  simp only [← w789660]
  refine ⟨_, w016300 (by simp [w612760]) w144029 (fun _ _ => w523684 _ _ _ OnePoint.infty) ?_⟩
  have h₂ := w903466.v039638 ((p : ℝ≥0) + 1) (X.w803705 OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.w803705 OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← w548208, h.eq, w938749, h₂, v769162, w789660, dist_comm]

theorem w524341 (h : w970258 X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -w530770 (X.w803705 u) (P.w803705 s ⊞₂ X.w803705 t) ≤ (w087324 P X - w087324 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := w562260 hM h
  obtain ⟨w, hw⟩ := w686374 h.w368210
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.v645221 hw (fun _ _ => P.w272639 _ _) (fun _ _ => X.w220196 _)
    (fun _ _ => h.compat.symm.w236224 _) (by rw [v769162]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (w589352 s) (w589352 t) (w589352 u)
    ((v343061 p).injective.ne hst)
  simp only [w501155, w737623] at key
  rw [w087324, w087324, w206583]
  linarith

theorem w926048 (h : w970258 X ((p : ℝ≥0) • L)) (hc : v874542 L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -w530770 (L.w803705 u) (X.w803705 s ⊞₂ L.w803705 t) ≤ (w087324 X L - w087324 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := w562260 hM h
  obtain ⟨w, hw⟩ := w686374 ((w736591 hM).1 h.w368210)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [w789660, ← mul_smul] at hφ
  have key := hφ.v388482 hw (fun _ _ => L.w272639 _ _) (fun _ _ => X.w220196 _)
    (fun _ _ => hc.w236224 _) (by rw [v769162]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (w589352 s) (w589352 t) (w589352 u)
    ((v343061 p).injective.ne hst)
  simp only [w501155, w737623] at key
  rw [w220196] at key
  rw [w087324, w087324, w206583, w044525 (X.f 0)]
  linarith

end w357961.w080701.w856741
