import P.M02618
import P.M35785
import P.M54061

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)
open v896959

private theorem w735406 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w370835 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem w955726 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem w619951 (hT : w249830) (h1 : w852828) (w310858 : w777653) (h1f : w609834) (h2 : w600693)
    (w228912 : w787071) (w560619 : w928867) (w004267 : w292731) (w754179 : w205401) (w145372 : w747823) (w206190 : w832637)
    (hτ1 : E.w735106.w101724) (w825371 : w274995) (w721173 : w631810) (hV : w253373) (hR : w473054) :
    w580150 := by
  intro B hM F _ _ ι κ _ _ n s k J hι hκ hn hnk hs w513829 pl w g τ γ M hτ w618899 w646646 w354958
  have w578897 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using w578897
  obtain ⟨hk, hwf⟩ := w228912 ι κ Unit n s k hι hκ hU hn hnk hs
  have w786317 : 1 ≤ w468242 k := le_trans w578897 hk.le
  have w173639 : ((E.w305122 B k : ℕ) : ℝ) ≤ J := le_trans ((hT F).2.2.1 _) w513829
  have w281186 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < E.w305122 B k from Nat.mul_pos (Nat.succ_pos _) w786317)) w173639
  obtain ⟨x, hA, hG, -⟩ := w560619 ι Unit s k hι hU w578897 hs (fun j _ => g j) τ γ (fun j _ => w370835 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(w618899 j hj).1, div_nonneg (w735406 _) w281186.le, by rw [div_le_iff₀ w281186]; linarith [(w618899 j hj).2.2.1]⟩,
      (w618899 j hj).2.2.2.1, by simpa using (w618899 j hj).2.2.2.2⟩)
  have w896707 : B (w468242 k) ≤ E.w305122 B k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ w786317)
  have w632629 : v088870 (B (w834666 ι κ Unit n s k x).k) F ≤ J := le_trans ((hT F).2.1 _ _ w896707) w513829
  have hM' : w370835 M ≤ ((w834666 ι κ Unit n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  obtain ⟨q, hq, w768266, w264725⟩ := hM F _ J (hwf x) (w825371 ι κ n s k x) (hτ1 ι κ Unit n s k x w578897) w632629 M w646646 hM'
  refine ⟨q, hq, w768266, ?_⟩
  intro y e ρ w446436 hρ w294486
  obtain ⟨p, hp, σ, N, hpq, w573236, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (hV w721173 w206190 F ι κ n s k hι hκ hn hnk hs (B (w468242 k)) J pl w g τ γ M q y e ρ x w173639 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1, (w618899 j hj).2.2.1⟩) w446436 (fun i => (hρ i).1) w294486 hA)
  refine ⟨p, hp, σ, hpq, w573236, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, w432456⟩ := hR F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact w145372 h1 w310858 h1f h2 w004267 w754179 w206190 ι κ n s k hι hκ hn hnk hs p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => w370835 (w825281 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => w370835 (w i) / J)
    (fun c => ⟨(w955726 σ (ρ c)).trans (hρ c).1.1, w432456 c⟩) hkp w844260 w360284
    (fun i => by show w370835 (y (pl i)) / J = w370835 (w i) / J; rw [w294486 i i.2]) hG (w927163 _ hrep) hA

end w439130.w906888.v285448
