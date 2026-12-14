module

public import P.M36819

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {G B L Z : v287062 a} {w η : w250134 p M}
structure w635889 (L G : v287062 a) (η : w250134 p M) : Prop where
  fin : η.w106031
  w803044 : w225675 η ^ 2 = w087324 G G / 2
  full : ∀ s, w628217.v748064 (v343061 p s) (G.w803705 s) η = w087324 G G / 2
  con : ∀ s, w628217.v748064 (v343061 p s) (L.w803705 s) η = w087324 L G / 2
  dg : η.v201174 = w087324 L G
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem w919501 {s t : OnePoint (ZMod p)} (h : s ≠ t) : v343061 (K := K) p s ≠ v343061 p t :=
  (v343061 p).injective.ne h
namespace w635889
theorem v761929 (h : w635889 L G η) {s t u} (hst : s ≠ t) (w905690 : s ≠ u) (htu : t ≠ u) :
    Frame η (v343061 p s) (v343061 p t) (v343061 p u) (L.w803705 s) (L.w803705 t) (G.w803705 u) :=
  ⟨w919501 hst, w919501 w905690, w919501 htu, L.w447189 hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [w220196 G u, h.w803044, h.full u]⟩
theorem v892529 (h : w635889 L G η) (s) : η.v892529 (v343061 p s) = G.w803705 s :=
  w070706 (by linarith [w220196 G s, h.w803044, h.full s])
theorem w821795 (h : w635889 L G η) (w512847 : v874542 Z L) (s) :
    w628217.v748064 (v343061 p s) (Z.w803705 s) η = w087324 L G / 2 - w219913 Z L G := by
  obtain ⟨t, u, hst, w905690, htu⟩ := w367020 s
  rw [(h.v761929 hst w905690 htu).w821795 (w623530 w512847 hst), h.con, w829998 Z L G hst w905690 htu]
  ring
theorem w445574 (h : w635889 L G η) (w512847 : v874542 Z L) :
    v957260 Z η = (p - 1) * w087324 L G / 2 - (p + 1) * w219913 Z L G := by
  rw [w564828.w445574, Finset.sum_congr rfl fun s _ => h.w821795 w512847 s, w572821, h.dg]
  ring
end w635889
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w585734 {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n)
    (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have w264725 : ∀ r, x r = n := fun r => by
    obtain ⟨s, t, hrs, w098450, hst⟩ := w367020 r
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s, t})
      fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hrs, w098450]), Finset.sum_pair hst, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, w612760, nsmul_eq_mul] at this
    push_cast at this
    linarith [hD s t hst, hx r]
  obtain ⟨s, t, -, -, hst⟩ := w367020 (OnePoint.infty : OnePoint (ZMod p))
  rw [Finset.sum_congr rfl fun s _ => w264725 s, w572821] at h
  exact ⟨w264725, by linarith [hD s t hst, w264725 s, w264725 t]⟩
theorem w610274 (hL : L.w775541) :
    ∃ w : w250134 p M, w635889 L L w ∧ ((p : ℝ≥0) - 1) • w = w482450 L := by
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le), NNReal.coe_natCast,
      NNReal.coe_one]
  have hc0 : (p : ℝ≥0) - 1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hc]
    exact ne_of_gt (by linarith [w513454 (p := p)])
  set w := ((p : ℝ≥0) - 1)⁻¹ • w482450 L
  have hU := (w641189 L).1 hL
  have hfin : w.w106031 := (w580493 L).fin.smul _
  have w653346 : w225675 w ^ 2 = w087324 L L / 2 := by
    rw [w889675, w496714, hU, ← mul_assoc, NNReal.coe_inv, hc,
      inv_mul_cancel₀ (by linarith [w513454 (p := p)]), one_mul, w220196]
  have hd : w.v201174 = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * (w482450 L).v201174 := by
    simp only [w, w628217.v201174, w628217.w366098, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have w795580 := w367379 L
  rw [w445574, hU, mul_pow, w220196] at w795580
  have hx : ∀ s, w628217.v748064 (v343061 p s) (L.w803705 s) w ≤ w087324 L L / 2 := fun s => by
    linarith [w020236 (v343061 p s) (L.w803705 s) w, w220196 L s]
  obtain ⟨w264725, hD⟩ := w585734 hx
    (fun s t hst => w960243 (w919501 hst) (L.w447189 hst) hfin) (by
    simp only [w, w628217.w148742, ← Finset.mul_sum, hd, ← mul_sub, w795580, NNReal.coe_inv, hc]
    field_simp
    rfl)
  refine ⟨w, ⟨hfin, w653346, w264725, w264725, by rw [hD]; ring⟩, ?_⟩
  rw [_root_.smul_smul, mul_inv_cancel₀ hc0, _root_.one_smul]
section
variable (hw : w635889 L L w) (h : w499469 G B L)
include h
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w067208 :
    w087324 L G = w087324 G G + w087324 B G ∧ w087324 L B = w087324 B G + w087324 B B ∧ w087324 L L = w087324 L G + w087324 L B := by
  have w932139 : v874542 G L := Le.v670676 ⟨B, h⟩
  have w482950 : v874542 B L := Le.v670676 ⟨G, h.symm⟩
  refine ⟨h.w087324 G.w863753 h.1.symm, ?_, ?_⟩
  · rw [h.w087324 h.1 B.w863753, w902473 G B]
  · rw [h.w087324 w932139 w482950, w902473 G L, w902473 B L]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w336436 {c e} (hce : c ≠ e) : G.w803705 c = L.w803705 c ⊞₂ B.w803705 e := by
  obtain ⟨h₁, h₂, h₃⟩ := w067208 h
  have hsq : w225675 (L.w803705 c ⊞₂ B.w803705 e) ^ 2 = w087324 G G / 2 := by
    rw [w909958, w220196, w220196, w973705 (Le.v670676 ⟨G, h.symm⟩).symm hce]
    linarith
  refine w966426 (le_of_eq ((sq_eq_sq₀ (w603083 _) (w603083 _)).1
    (by rw [hsq, w220196]))) ?_
  rw [hsq, w277874 (Le.v670676 ⟨B, h⟩), w973705 h.1 hce, w902473 G L, w902473 G B]
  linarith
include hw
theorem w082882 (e) : w530770 w (w628217.w220534 _ (B.w803705 e)) = -w087324 L B / 2 := by
  obtain ⟨t, u, het, w152904, htu⟩ := w367020 e
  rw [(hw.v761929 het w152904 htu).w528445 (w623530 (Le.v670676 ⟨G, h.symm⟩) het),
    w973705 (Le.v670676 ⟨G, h.symm⟩).symm w152904.symm]
theorem w778136 (e) : w225675 (w ⊞₂ w628217.w220534 _ (B.w803705 e)) ^ 2 = w087324 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := w067208 h
  rw [w909958, ← w206583 (w628217.w220534 _ _), w628217.w528445, w206583, w082882 hw h, hw.w803044,
    w220196]
  linarith
theorem w517205 {s e c} (w671154 : s ≠ e) (w890153 : s ≠ c) (w682459 : e ≠ c) :
    Frame (w ⊞₂ w628217.w220534 _ (B.w803705 e)) (v343061 p s) (v343061 p e) (v343061 p c) (L.w803705 s) (L.w803705 e)
      (G.w803705 c) := by
  obtain ⟨h₁, h₂, h₃⟩ := w067208 h
  have w493937 := (Le.v670676 ⟨G, h.symm⟩).symm
  have w297803 := w902473 G B
  have hfin := hw.fin.box (w748948 (B.w803705 e))
  have key := w703068 (w919501 w671154) (w919501 w890153) (w919501 w682459) (L.w803705 s) (L.w803705 e) (G.w803705 c)
    (B.w803705 e) hw.fin
  have hc := w628217.w935685 w (v343061 p c) (L.w803705 c) (B.w803705 e)
  rw [← w336436 h w682459.symm, hw.con, w044525, w082882 hw h] at hc
  rw [hw.con, hw.con, hw.dg, w973705 w493937 w671154, w277874 w493937, w973705 h.1 w682459.symm] at key
  have two := w960243 (w919501 w671154) (L.w447189 w671154) hfin
  have up := w020236 (v343061 p c) (G.w803705 c) (w ⊞₂ w628217.w220534 _ (B.w803705 e))
  rw [w220196, w778136 hw h] at up
  refine ⟨w919501 w671154, w919501 w890153, w919501 w682459, L.w447189 w671154, hfin, by linarith, ?_⟩
  rw [w220196, w778136 hw h]
  linarith
theorem w890882 (e) : w087324 L G / 2 ≤ w530770 w (w ⊞₂ w628217.w220534 _ (B.w803705 e)) := by
  obtain ⟨h₁, h₂, h₃⟩ := w067208 h
  linarith [w828581 w w (w628217.w220534 _ (B.w803705 e)), w206583 w, hw.w803044, w082882 hw h e]
theorem w151995 (s e) : w ⊞₂ w628217.w220534 _ (B.w803705 s) = w ⊞₂ w628217.w220534 _ (B.w803705 e) := by
  rcases eq_or_ne s e with rfl | w671154
  · rfl
  obtain ⟨c, w890153, w682459⟩ := w112494 s e
  have hcst := (w517205 hw h w671154 w890153 w682459).w528445 (w623530 (Le.v670676 ⟨G, h.symm⟩) w671154)
  rw [w973705 h.1 w890153.symm] at hcst
  have := w828581 (w ⊞₂ w628217.w220534 _ (B.w803705 e)) w (w628217.w220534 _ (B.w803705 s))
  refine w620398 ?_
  rw [w778136 hw h, w778136 hw h, w044525]
  linarith [w890882 hw h e, w044525 w (w ⊞₂ w628217.w220534 _ (B.w803705 e)), (w067208 h).1,
    w902473 G B]
theorem w360774 (e) : w635889 L G (w ⊞₂ w628217.w220534 _ (B.w803705 e)) := by
  set ξ := w ⊞₂ w628217.w220534 _ (B.w803705 e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (v343061 p s) (v343061 p t) (v343061 p u) (L.w803705 s) (L.w803705 t) (G.w803705 u) :=
    fun hst w905690 htu => by have := w517205 hw h hst w905690 htu; rwa [w151995 hw h _ e] at this
  have full : ∀ s, w628217.v748064 (v343061 p s) (G.w803705 s) ξ = w087324 G G / 2 := fun s => by
    obtain ⟨t, u, hst, w905690, htu⟩ := w367020 s
    have := (fr htu hst.symm w905690.symm).full
    have up := w020236 (v343061 p s) (G.w803705 s) ξ
    rw [w220196, w778136 hw h] at this up
    linarith
  have con : ∀ s, w628217.v748064 (v343061 p s) (L.w803705 s) ξ = w087324 L G / 2 := fun s => by
    obtain ⟨t, u, hst, w905690, htu⟩ := w367020 s
    have := (fr hst w905690 htu).w821795 (w623530 (Le.v670676 ⟨B, h⟩) hst)
    rw [full, ← neg_neg (w530770 _ _), ← w829998 G L G hst w905690 htu, w340639, w818368 h h.1.symm] at this
    linarith [(w067208 h).1]
  obtain ⟨t, u, hst, w905690, htu⟩ := w367020 (OnePoint.infty : OnePoint (ZMod p))
  have := (fr hst w905690 htu).dg
  have two := w960243 (w919501 hst) (L.w447189 hst) (fr hst w905690 htu).fin
  exact ⟨(fr hst w905690 htu).fin, w778136 hw h e, full, con, by linarith [con OnePoint.infty, con t]⟩
end
end w357961.w080701.w564828
