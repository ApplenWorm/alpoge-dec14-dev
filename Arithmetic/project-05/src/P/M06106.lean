module

public import P.M36819

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {G B L Z : v287062 a} {w η : w250134 p M}

structure w635889 (L G : v287062 a) (η : w250134 p M) : Prop where
  fin : η.w106031
  w803044 : w225675 η ^ 2 = w087324 G G / 2
  full : ∀ s, w628217.v748064 (v343061 p s) (G.w803705 s) η = w087324 G G / 2
  con : ∀ s, w628217.v748064 (v343061 p s) (L.w803705 s) η = w087324 L G / 2
  dg : η.v201174 = w087324 L G

namespace w635889

theorem v761929 (h : w635889 L G η) {s t u} (hst : s ≠ t) (w905690 : s ≠ u) (htu : t ≠ u) :
    Frame η (v343061 p s) (v343061 p t) (v343061 p u) (L.w803705 s) (L.w803705 t) (G.w803705 u) where
  w085426 := (v343061 p).injective.ne hst
  ac := (v343061 p).injective.ne w905690
  w910061 := (v343061 p).injective.ne htu
  w224517 := L.w447189 hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [w220196, h.w803044, h.full, two_mul]

theorem v892529 (h : w635889 L G η) (s) : η.v892529 (v343061 p s) = G.w803705 s :=
  w070706 (by rw [w220196, h.w803044, h.full, two_mul])

theorem w821795 (h : w635889 L G η) (w512847 : v874542 Z L) (s) :
    w628217.v748064 (v343061 p s) (Z.w803705 s) η = w087324 L G / 2 - w219913 Z L G := by
  obtain ⟨t, u, hst, w905690, htu⟩ := w367020 s
  rw [(h.v761929 hst w905690 htu).w821795 (w623530 w512847 hst), h.con, w829998 Z L G hst w905690 htu]
  ring

theorem w445574 (h : w635889 L G η) (w512847 : v874542 Z L) :
    v957260 Z η = (p - 1) * w087324 L G / 2 - (p + 1) * w219913 Z L G := by
  simp only [w564828.w445574, h.w821795 w512847, w572821, h.dg]
  ring
end w635889

theorem w585734 {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, w905690, htu⟩ := w367020 s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, w905690]), Finset.sum_pair htu, Finset.sum_sub_distrib, w572821] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := w367020 (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, w572821] at h h₃
  exact ⟨h₁, by linarith⟩

theorem w610274 (hL : L.w775541) : ∃ w : w250134 p M, w635889 L L w ∧ ((p : ℝ≥0) - 1) • w = w482450 L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : w250134 p M := ((p : ℝ≥0) - 1)⁻¹ • w482450 L with hw
  have hS : L.S = (p - 1) * w225675 (L.w803705 OnePoint.infty) := hL
  have hfin : w.w106031 := (w580493 L).fin.smul _
  have w254702 : w225675 w ^ 2 = w087324 L L / 2 := by
    rw [hw, w889675, w496714, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', w220196]
  have w795580 : v957260 L w = (p - 1) * (w087324 L L / 2) := by
    have h₁ : v957260 L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * v957260 L (w482450 L) := w628217.w443476 _ _ _ _
    rw [h₁, w367379, hS, mul_pow, w220196, NNReal.coe_inv, hm']
    field_simp
  rw [w445574] at w795580
  obtain ⟨h₁, h₂⟩ := w585734 (x := fun s => w628217.v748064 (v343061 p s) (L.w803705 s) w) (n := w087324 L L / 2) (D := w.v201174)
    (fun s => by
      have := w020236 (v343061 p s) (L.w803705 s) w
      rw [w220196, w254702] at this
      linarith)
    (fun s t hst => w960243 ((v343061 p).injective.ne hst) (L.w447189 hst) hfin) w795580.ge
  exact ⟨w, ⟨hfin, w254702, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : w635889 L L w) (h : w499469 G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w067208 : w087324 L G = w087324 G G + w087324 B G ∧ w087324 L B = w087324 B G + w087324 B B ∧ w087324 L L = w087324 L G + w087324 L B := by
  have hG := h.w087324 G.w863753 h.1.symm
  have hB := h.w087324 h.1 B.w863753
  have hL := h.w087324 (h.v670676 G.w863753 h.1.symm).symm (h.v670676 h.1 B.w863753).symm
  exact ⟨hG, by rw [hB, w902473 G], by rw [hL, w902473 G, w902473 B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w336436 {c e} (hce : c ≠ e) : G.w803705 c = L.w803705 c ⊞₂ B.w803705 e := by
  rw [h.w803705, w478944.v193183 (B.w447189 hce) (w623530 h.1 hce)]

include hw

theorem w082882 (e) : w530770 w (w628217.w220534 _ (B.w803705 e)) = -w087324 L B / 2 := by
  have hB : v874542 L B := h.v670676 h.1 B.w863753
  obtain ⟨t, u, het, w152904, htu⟩ := w367020 e
  rw [(hw.v761929 het w152904 htu).w528445 (w623530 hB.symm het), w973705 hB w152904.symm]

theorem w778136 (e) : w225675 (w ⊞₂ w628217.w220534 _ (B.w803705 e)) ^ 2 = w087324 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := w067208 h
  rw [w909958, hw.w803044, ← w206583, w628217.w528445, w277874 B.w863753, w082882 hw h]
  linarith

theorem w517205 {s e c} (w671154 : s ≠ e) (w890153 : s ≠ c) (w682459 : e ≠ c) :
    Frame (w ⊞₂ w628217.w220534 _ (B.w803705 e)) (v343061 p s) (v343061 p e) (v343061 p c) (L.w803705 s) (L.w803705 e) (G.w803705 c) := by
  obtain ⟨h₁, h₂, h₃⟩ := w067208 h
  have hB : v874542 L B := h.v670676 h.1 B.w863753
  have hfin : w628217.w106031 (w ⊞₂ w628217.w220534 _ (B.w803705 e)) := hw.fin.box (w748948 _)
  have w795580 := w703068 ((v343061 p).injective.ne w671154) ((v343061 p).injective.ne w890153) ((v343061 p).injective.ne w682459)
    (L.w803705 s) (L.w803705 e) (G.w803705 c) (B.w803705 e) hw.fin
  rw [hw.con, hw.con, hw.dg, w973705 hB w671154, w277874 hB, w973705 h.1 w682459.symm, w902473 G B] at w795580
  have hcon := w628217.w935685 w (v343061 p c) (L.w803705 c) (B.w803705 e)
  rw [← w336436 h w682459.symm, hw.con, w044525, w082882 hw h] at hcon
  have htwo := w960243 ((v343061 p).injective.ne w671154) (L.w447189 w671154) hfin
  have hle := w020236 (v343061 p c) (G.w803705 c) (w ⊞₂ w628217.w220534 _ (B.w803705 e))
  rw [w220196, w778136 hw h] at hle
  refine ⟨(v343061 p).injective.ne w671154, (v343061 p).injective.ne w890153, (v343061 p).injective.ne w682459, L.w447189 w671154, hfin, ?_, ?_⟩
  · linarith
  · rw [w220196, w778136 hw h]
    linarith

theorem w890882 (e) : w087324 L G / 2 ≤ w530770 w (w ⊞₂ w628217.w220534 _ (B.w803705 e)) := by
  obtain ⟨-, -, h₃⟩ := w067208 h
  have h₄ := w828581 w w (w628217.w220534 _ (B.w803705 e))
  rw [w206583, hw.w803044, w082882 hw h] at h₄
  linarith

theorem w151995 (s e) : w ⊞₂ w628217.w220534 _ (B.w803705 s) = w ⊞₂ w628217.w220534 _ (B.w803705 e) := by
  by_cases w671154 : s = e
  · rw [w671154]
  obtain ⟨h₁, h₂, h₃⟩ := w067208 h
  have hB : v874542 L B := h.v670676 h.1 B.w863753
  obtain ⟨c, w890153, w682459⟩ := w112494 s e
  have h₄ := (w517205 hw h w671154 w890153 w682459).w528445 (w623530 hB.symm w671154)
  rw [w973705 h.1 w890153.symm, w902473 G B] at h₄
  have h₅ := w828581 (w ⊞₂ w628217.w220534 _ (B.w803705 e)) w (w628217.w220534 _ (B.w803705 s))
  have h₆ := w890882 hw h e
  rw [w044525] at h₆
  refine (w620398 ?_).symm
  rw [w778136 hw h, w778136 hw h]
  linarith

theorem w360774 (e) : w635889 L G (w ⊞₂ w628217.w220534 _ (B.w803705 e)) := by
  have hG : v874542 L G := h.v670676 G.w863753 h.1.symm
  have hfin : w628217.w106031 (w ⊞₂ w628217.w220534 _ (B.w803705 e)) := hw.fin.box (w748948 _)
  have w491845 : ∀ s, w628217.v748064 (v343061 p s) (G.w803705 s) (w ⊞₂ w628217.w220534 _ (B.w803705 e)) = w087324 G G / 2 := fun s => by
    obtain ⟨t, u, hst, w905690, htu⟩ := w367020 s
    have h₁ := (w517205 hw h htu hst.symm w905690.symm).full
    have h₂ := w020236 (v343061 p s) (G.w803705 s) (w ⊞₂ w628217.w220534 _ (B.w803705 u))
    rw [w220196, w778136 hw h, w151995 hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, w628217.v748064 (v343061 p s) (L.w803705 s) (w ⊞₂ w628217.w220534 _ (B.w803705 e)) = w087324 L G / 2 := fun s => by
    have h₁ := w628217.w863831 (w ⊞₂ w628217.w220534 _ (B.w803705 e)) (v343061 p s) (L.w803705 s)
    rw [w070706 (z := G.w803705 s) (by rw [w220196, w778136 hw h, w491845, two_mul]), w277874 hG] at h₁
    have h₂ := w628217.w457008 w (w ⊞₂ w628217.w220534 _ (B.w803705 e)) (v343061 p s) 0 (L.w803705 s)
    have h₃ : dist (0 : M.F) (L.w803705 s) ^ 2 = w087324 L L / 2 := by rw [dist_comm]; exact w220196 L s
    rw [h₃, hw.w803044, hw.con, w628217.w831344, w628217.w831344] at h₂
    rw [show w087324 L L / 2 + w087324 L L / 2 - 2 * (w087324 L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [w890882 hw h e]
  refine ⟨hfin, w778136 hw h e, w491845, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, w152904, htu⟩ := w367020 e
    have h₁ := (w517205 hw h het.symm htu w152904).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := w112494 e e
    have h₁ := w960243 ((v343061 p).injective.ne het) (L.w447189 het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end w357961.w080701.w564828
