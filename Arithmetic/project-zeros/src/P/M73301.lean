module

public import P.M80458
public import P.M02951

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w023890
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

theorem w932048 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (a b : X) :
    w530770 a (a ⊞₂ b) + w530770 b (a ⊞₂ b) = w225675 (a ⊞₂ b) ^ 2 := by
  have h1 : dist a (a ⊞₂ b) = w225675 b := w903466.w809199 a b
  have h2 : dist b (a ⊞₂ b) = w225675 a := by
    rw [w903466.w661912 a b]
    exact w903466.w809199 b a
  unfold w903466.w530770
  rw [h1, h2]
  ring

theorem w510813 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (a b c : X) (K ε : ℝ)
    (ha : w225675 a ≤ K) (hb : w225675 b ≤ K) (hc : w225675 c ≤ K) (hd : dist (a ⊞₂ b) c ≤ ε) :
    w530770 a a + w530770 b b + 2 * w530770 a b + w530770 c c - 2 * w530770 c a - 2 * w530770 c b ≤ 8 * K * ε := by
  have w759487 := w932048 a b
  have hsq := w903466.w909958 a b
  have e1 := abs_le.mp (w903466.w366186 a (a ⊞₂ b) c)
  have e2 := abs_le.mp (w903466.w366186 b (a ⊞₂ b) c)
  have hca := w903466.w044525 c a
  have hcb := w903466.w044525 c b
  have hsa := w903466.w206583 a
  have w718680 := w903466.w206583 b
  have w890153 := w903466.w206583 c
  have w173738 := w903466.w603083 a
  have nb := w903466.w603083 b
  have w597550 := w903466.w603083 c
  have w131407 := w903466.w603083 (a ⊞₂ b)
  have hε : 0 ≤ ε := le_trans dist_nonneg hd
  have hK : 0 ≤ K := le_trans w173738 ha
  have hs : w225675 (a ⊞₂ b) ≤ w225675 a + w225675 b := by
    show dist (a ⊞₂ b) 0 ≤ dist a 0 + dist b 0
    have h := w903466.w933315 a b 0 0
    rw [w903466.w360789] at h
    exact h
  have hcs : w225675 c ≤ w225675 (a ⊞₂ b) + ε := by
    show dist c 0 ≤ dist (a ⊞₂ b) 0 + ε
    have h := dist_triangle c (a ⊞₂ b) 0
    rw [dist_comm c (a ⊞₂ b)] at h
    linarith
  have m1 : w225675 a * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul ha hd dist_nonneg hK
  have w066881 : w225675 b * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul hb hd dist_nonneg hK
  have p1 : 0 ≤ (ε - (w225675 c - w225675 (a ⊞₂ b))) * (w225675 c + w225675 (a ⊞₂ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ ε * (3 * K - (w225675 c + w225675 (a ⊞₂ b))) := mul_nonneg hε (by linarith)
  have w042049 : 0 ≤ K * ε := mul_nonneg hK hε
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w554884 (w : v690086.w178017 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type}
    [∀ i, Fintype (Γ i)] [∀ i, DecidableEq (Γ i)] (X : ∀ i, w131897 → Γ i) (hX : w369767 (fun o i => X i o))
    (a b c : ν → w.W.M.F) (K ε : ℝ) (ha : ∀ i, w521195 (a i)) (hb : ∀ i, w521195 (b i)) (hc : ∀ i, w521195 (c i))
    (w741467 : ∀ i, v050344 (X i) (a i)) (hfb : ∀ i, v050344 (X i) (b i)) (hfc : ∀ i, v050344 (X i) (c i))
    (hna : ∀ i, w225675 (a i) ≤ K) (hnb : ∀ i, w225675 (b i) ≤ K) (hnc : ∀ i, w225675 (c i) ≤ K)
    (hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ ε) :
    dist (w381257 Finset.univ a ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ c) ^ 2 ≤
      8 * Fintype.card ν * K * ε := by
  have w732227 := w920300.v476373.w862793 hX a a ha ha w741467 w741467
  have w808111 := w920300.v476373.w862793 hX b b hb hb hfb hfb
  have w491196 := w920300.v476373.w862793 hX c c hc hc hfc hfc
  have hAB := w920300.v476373.w862793 hX a b ha hb w741467 hfb
  have hCA := w920300.v476373.w862793 hX c a hc ha hfc w741467
  have hCB := w920300.v476373.w862793 hX c b hc hb hfc hfb
  have w046396 := w903466.w828581 (w381257 Finset.univ c) (w381257 Finset.univ a) (w381257 Finset.univ b)
  have hsplit := w903466.v758105 (w381257 Finset.univ a ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ c)
  have hn := w903466.w909958 (w381257 Finset.univ a) (w381257 Finset.univ b)
  have hsA := w903466.w206583 (w381257 Finset.univ a)
  have hsB := w903466.w206583 (w381257 Finset.univ b)
  have hsC := w903466.w206583 (w381257 Finset.univ c)
  have w672386 := w903466.w044525 (w381257 Finset.univ a ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ c)
  have w220495 : ∑ i, (w530770 (a i) (a i) + w530770 (b i) (b i) + 2 * w530770 (a i) (b i) + w530770 (c i) (c i) -
      2 * w530770 (c i) (a i) - 2 * w530770 (c i) (b i)) ≤ ∑ _i : ν, 8 * K * ε :=
    Finset.sum_le_sum fun i _ => w510813 (a i) (b i) (c i) K ε (hna i) (hnb i) (hnc i) (hd i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at w220495
  rw [← w732227, ← w808111, ← w491196, ← hAB, ← hCA, ← hCB] at w220495
  nlinarith

end w920300.w541013.w023890

end
