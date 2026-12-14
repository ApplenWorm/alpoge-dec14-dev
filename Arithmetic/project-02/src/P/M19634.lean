import P.M45695
import P.M40846
import P.M32224
import P.M25967
import P.M88330
import P.M21579
import P.M57320
import P.M55066
import P.M39032
import P.M47799
import P.M31159
import P.M37763
import P.M63200
import P.M28650
import P.M53985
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

theorem w706725 (flat : w343613) {n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : w731778 (w397788 n) n (5 * a ^ 2) (B (5 * a ^ 2))) :
    Flat.w806389 (w397788 n) n a (w009727 n B a) := by
  intro F _ _ ι κ _ _ s k J w419773 w372949 hsa hak w513829 pl w g τ γ M hF hτ' w618899 w646646 w354958
  have w831488 : 1 ≤ (1 + Real.log (Module.finrank ℚ F)) ^ w397788 n :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hF0 : 0 ≤ w399445 n F := mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)))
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
  have w173639 : ((w009727 n B a k : ℕ) : ℝ) ≤ J := (le_mul_of_one_le_right (Nat.cast_nonneg _) w831488).trans w513829
  have w281186 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < w009727 n B a k from Nat.mul_pos (Nat.succ_pos _) w786317)) w173639
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨nonneg_of_mul_nonneg_left (hF0.trans (hτ' l).1) w281186, (hτ' l).2⟩
  obtain ⟨x, hA, hG, -⟩ := w301847 ι Unit s k hι hU w578897 hs (fun j _ => g j) τ γ (fun j _ => w370835 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(w618899 j hj).1, div_nonneg (w735406 _) w281186.le, by rw [div_le_iff₀ w281186]; linarith [(w618899 j hj).2.2.1]⟩,
      (w618899 j hj).2.2.2.1, by simpa using (w618899 j hj).2.2.2.2⟩)
  have w896707 : B (5 * a ^ 2) (v074912.sz k) ≤ w009727 n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ w786317)
  have w632629 : v538031 (w397788 n) (B (5 * a ^ 2) (w834666 ι κ Unit n s k x).k) F ≤ J := w332781.2
    ⟨(mul_le_mul_of_nonneg_right (Nat.cast_le.2 w896707) (zero_le_one.trans w831488)).trans w513829, by linarith⟩
  have hM' : w370835 M ≤ ((w834666 ι κ Unit n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  obtain ⟨q, hq, w768266, w264725⟩ := hM F _ J (hwf x) (w298289 ι κ n s k x) (w053833 ι κ Unit n s k x w578897) rfl card w632629 M w646646 hM'
  refine ⟨q, hq, w768266, ?_⟩
  intro y e ρ₀ w446436 w150613 w294486
  obtain ⟨ρ, w973590⟩ : ∃ ρ : κ → MvPolynomial ι (𝓞 F), ∀ i, ρ i = MvPolynomial.map (Int.castRingHom _) (ρ₀ i) := ⟨_, fun _ => rfl⟩
  have hρ : ∀ i, w837088 k (w009727 n B a k) J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0 := fun i => by
    rw [w973590]
    refine ⟨⟨(w955726 _ _).trans (w150613 i).1.1, fun c => ?_⟩, (aeval_map_algebraMap (𝓞 F) _ _).trans (w150613 i).2⟩
    rw [coeff_map, eq_intCast, w253373.w337652]
    exact (w150613 i).1.2 c
  obtain ⟨p, hp, σ, N, hpq, w573236, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (w565001 flat w373196 F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (v074912.sz k)) J pl w g τ γ M q y e ρ x w173639 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1, (w618899 j hj).2.2.1⟩) (fun l => (w446436 l).2) (fun i => (hρ i).1) w294486 hA
      (by linarith) (fun l => ⟨(hτ' l).1, (w446436 l).1⟩) fun i => ⟨_, w973590 i⟩)
  refine ⟨p, hp, σ, hpq, w573236, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, w432456⟩ := w828961 F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  have w461332 : (fun i => MvPolynomial.map (Int.castRingHom (v608917 p)) (ρ₀ i)) = fun c => MvPolynomial.map σ (ρ c) :=
    funext fun c => by rw [w973590, map_map, RingHom.ext_int (σ.comp _) (Int.castRingHom _)]
  rw [w461332]
  exact w812492 w390481 w265611 w738276 w967168
    (w625677 w738276 w972435 w188994 w725736 w418795 w255623) w556044 ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => w370835 (w825281 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => w370835 (w i) / J)
    (fun c => ⟨(w955726 σ (ρ c)).trans (hρ c).1.1, w432456 c⟩) hkp w844260 w360284
    (fun i => by show w370835 (y (pl i)) / J = w370835 (w i) / J; rw [w294486 i i.2]) hG (w927163 _ hrep) hA

end w439130.w949381.w391179.Over
