import P.M41728
import P.M60708
import P.M44363

namespace w439130.E.v798222
open w439130.v896959

theorem w670002 (hP : w704038) (hC : w605462) (hK : w982539) (hA : w145509) : w439130.E.w262611 := by
  intro w949398 cF w722472 hcF hO hF w138681 hG w336452 w170365
  obtain ⟨s, w187845, kf, hmf, hkf, hc⟩ := w336452
  obtain ⟨F, hFc, hF'⟩ := w170365
  have hk : Computable₂ fun d t => w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t)) :=
    hK hP hC s w187845 kf hmf hkf
  have hS : Computable₂ fun d t => w949398 (w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t))) :=
    w722472.comp₂ hk
  have w513829 : Computable₂ fun d t => F (w949398 (w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ w513829 (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (w949398 (w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t)))) + 1) *
      w949398 (w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF w513829 hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact w622566 _ _
  obtain ⟨h1, h2, h3, h4⟩ := w875755 s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t)) hd (w619629 d t)
  obtain ⟨k, hk⟩ : ∃ k, k = w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have w058584 : k ≤ w949398 k := le_trans (by nlinarith) hs
  have w560534 := hF' (v574918 (w807948 d t) × Fin d) (Fin 7 × Fin d) Unit (w187845 (w900349 s d t) + 1) (d + 1) (w949398 k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans w058584) (h3.trans w058584)
  have w515693 := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 w560534
  rw [hk] at w515693
  exact hG cF hF w138681 s (w187845 (w900349 s d t)) (kf (w900349 s d t)) d t _ _ hd (hc _) w515693

theorem w554186 (hP : w704038) (hH : w249131) (hV : w364037) (hI : w433673) (hN : w763579) (hQ : w520432) :
    w439130.E.w383895 := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)

end w439130.E.v798222
