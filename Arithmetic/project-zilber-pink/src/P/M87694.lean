import P.M86876
import P.M88626
import P.M55066
import P.M60106
import P.M25515

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448 w439130.w906888.v033979 v896959

private theorem w735406 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w370835 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem w955726 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem w505443 {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a) (hM : w731778 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    w213642 (fun F _ _ ι κ _ _ => w072665 F ι κ) e₀ n a (w009727 n B a) := by
  intro F _ _ ι κ _ _ s k J w419773 w372949 hsa hak w513829 pl w g τ γ M hτ w618899 w646646 w354958
  letI := w564828.w427031 a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : w885911 ι κ Unit n s k := w564828.w398101 w419773 w372949 (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (w846084.w892680 (Fintype.card ι) n (w285131 k s)) (w424983 (Fintype.card ι) n (w285131 k s)))
  have card : Fintype.card (w534253 ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa w419773]
  have hι := w419773.trans hak
  have hκ := w372949.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have w578897 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using w578897
  obtain ⟨hk, hwf⟩ := w923383 ι κ Unit n s k hι hκ hU hn hnk hL
  have w786317 : 1 ≤ v074912.sz k := le_trans w578897 hk.le
  have w173639 : ((w009727 n B a k : ℕ) : ℝ) ≤ J := le_trans ((w539082 e₀ F).2.2.1 _) w513829
  have w281186 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < w009727 n B a k from Nat.mul_pos (Nat.succ_pos _) w786317)) w173639
  obtain ⟨x, hA, hG, -⟩ := w301847 ι Unit s k hι hU w578897 hs (fun j _ => g j) τ γ (fun j _ => w370835 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(w618899 j hj).1, div_nonneg (w735406 _) w281186.le, by rw [div_le_iff₀ w281186]; linarith [(w618899 j hj).2.2.1]⟩,
      (w618899 j hj).2.2.2.1, by simpa using (w618899 j hj).2.2.2.2⟩)
  have w896707 : B (5 * a ^ 2) (v074912.sz k) ≤ w009727 n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ w786317)
  have w632629 : v538031 e₀ (B (5 * a ^ 2) (w834666 ι κ Unit n s k x).k) F ≤ J := le_trans ((w539082 e₀ F).2.1 _ _ w896707) w513829
  have hM' : w370835 M ≤ ((w834666 ι κ Unit n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  obtain ⟨q, hq, w768266, w264725⟩ := hM F _ J (hwf x) (w298289 ι κ n s k x) (w053833 ι κ Unit n s k x w578897) rfl card w632629 M w646646 hM'
  refine ⟨q, hq, w768266, ?_⟩
  intro y e ρ w446436 hρ w294486
  obtain ⟨p, hp, σ, N, hpq, w573236, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (w028066 w373196 F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (v074912.sz k)) J pl w g τ γ M q y e ρ x w173639 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1, (w618899 j hj).2.2.1⟩) w446436 (fun i => (hρ i).1) w294486 hA)
  refine ⟨p, hp, σ, hpq, w573236, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, w432456⟩ := w828961 F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact w812492 w390481 w265611 w738276 w967168
    (w625677 w738276 w972435 w188994 w725736 w418795 w255623) w556044 ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => w370835 (w825281 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => w370835 (w i) / J)
    (fun c => ⟨(w955726 σ (ρ c)).trans (hρ c).1.1, w432456 c⟩) hkp w844260 w360284
    (fun i => by show w370835 (y (pl i)) / J = w370835 (w i) / J; rw [w294486 i i.2]) hG (w927163 _ hrep) hA

end w439130.w949381.w391179.Over
