import P.M36406

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem w945295 : w447408 := by
  intro k l hF hG hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 b
  have hC := k.w482450
  obtain ⟨X⟩ := k.w911203 (Ω := Ω) (F := F)
  obtain ⟨Φ, hs⟩ := w549987 hs0
  obtain ⟨S, M, hM', hΦ, -⟩ := l.w242880 L Ω F t ht X b Φ
  have hM := hM'.pre
  obtain ⟨f1, -, w207706, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨g1, -, -, w969539, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
  refine ⟨fun c => ?_, fun n => ⟨?_, fun φ hφ => ⟨(n1 n φ hφ).2, fun x => ?_, fun Φ σ hs hσ => ?_⟩⟩⟩
  · rw [(n1 1 _ (by simpa using w207706 c)).1]
    refine Finset.sup_le fun i _ => div_le_one_of_le₀ ?_ zero_le'
    simp only [Nat.cast_one, zpow_one, (w969539 i).2]
    refine (M.v i).map_sum_le fun e _ => ?_
    rw [map_mul, hM.ext]
    exact (mul_le_of_le_one_left' (b.v179990 _)).trans
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e))
  · exact ((l.one L Ω F t ht X b S M hM _ (((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).1).2.2.2.2.2 _
      (hC.w581873 Ω F _)).congr fun φ hφ => (n1 n φ hφ).1.symm
  · rcases eq_or_ne φ 0 with rfl | h0
    · have := x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0
      rw [map_zero] at this
      simp [this]
    obtain ⟨c, -, c2, w915672⟩ := (n1 n φ hφ).2 h0
    obtain ⟨r1, r2, -⟩ := (l.rings L Ω F t ht X b S M hM).1 x
    obtain ⟨i, a, ha, e⟩ := w915672 _ r2
    obtain ⟨a1, a2⟩ := (r1 a).1 ha
    have hp := x.w211839 hC.w477299
    have a3 : x.v494659 0 (s i / x.v901826 ^ low s x) := by
      have := x.w058150 hC.w633397 ((f1 x).2.1 i) (b := x.v901826 ^ (-low s x)) (m := -low s x) (Or.inr (by
        rw [x.w674486 hC.w633397 hp, x.w768506 hC.w477299, mul_one]))
      rwa [add_neg_cancel, zpow_neg, ← div_eq_mul_inv] at this
    have w560602 := x.w433400 hC a3 n
    rw [← c2, show φ / x.v901826 ^ (n * low s x) = c • (a * (s i / x.v901826 ^ low s x) ^ n) by
      rw [e, mul_comm (n : ℤ), zpow_mul, zpow_natCast, div_pow, smul_div_assoc, mul_div_assoc],
      x.v210575 hC c (by simpa using x.w058150 hC.w633397 a1 w560602),
      x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 a1 w560602, x.v855644 hC a3, map_mul, map_mul, map_pow]
    exact mul_le_mul_right ((mul_le_of_le_one_left' a2).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => b.1 (x.val (s e / x.v901826 ^ low s x))) (Finset.mem_univ i)) n)) _
  · obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
    obtain ⟨g1, -, -, w969539, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
    have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
    have p := fun n i => ((((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).2.2 i).2.2
    have w179563 := (l.one L Ω F t ht X b S M hM _ g1).2.2.1
    have hr' : ∀ i, M.v i σ / w422934 M (w096292 M s) i = r := fun i => by
      rw [hr i, ← (w969539 i).2, mul_div_cancel_right₀ _ (w179563 i)]
    have := S.pos
    have hm : σ * φ ∈ w169090 Ω ((n + 1) • w574403 Ω s) := (hC.w335429 Ω F _ _).2 fun x => by
      have := x.w058150 hC.w633397 ((hC.w335429 Ω F _ _).1 hσ.2.1 x) ((hC.w335429 Ω F _ _).1 hφ x)
      rwa [succ_nsmul', Finsupp.add_apply, neg_add]
    rw [(n1 _ _ hm).1, (n1 1 σ (by simpa using hσ.2.1)).1, (n1 n φ hφ).1]
    simp only [w901410, p]
    simp only [zpow_natCast, pow_one, hr', Finset.sup_const Finset.univ_nonempty, NNReal.mul_finset_sup,
      map_mul, pow_succ' _ n, mul_div_mul_comm]

end w439130.w893729.Inter
