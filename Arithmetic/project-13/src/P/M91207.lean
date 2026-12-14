import P.M06141
import P.M44363
import P.M89925
import P.M08232
import P.M37811
import P.M79082
import P.M37100
import P.M31250
import P.M44421
import P.M35199
import P.M34170
import P.M72764
import P.M28137
import P.M67784
import P.M17534
import P.M55066
import P.M61888
import P.M04901
import P.M11191
import P.M19009
import P.M44118
import P.M19582
import P.M14500
import P.M04787
import P.M34217
import P.M60053
import P.M31552
import P.M25515
import P.M33055
import P.M58054
import P.M09190
import P.M33370
import P.M13015
import P.M83699

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
  w439130.w906888.v033979 v896959

private theorem w735406 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w370835 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem w955726 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem w505443 {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : w731778 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    w213642 (fun F _ _ ι κ _ _ => w072665 F ι κ) e₀ n a (w009727 n B a) := by
  intro F _ _ ι κ _ _ s k J w419773 w372949 hsa hak w513829 pl w g τ γ M hτ w618899 w646646 w354958
  letI := w564828.w427031 a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : w885911 ι κ Unit n s k := w564828.w398101 w419773 w372949 (by simpa using a1) a1 hak hn
      (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (w846084.w892680 (Fintype.card ι) n (w285131 k s))
        (w424983 (Fintype.card ι) n (w285131 k s)))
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
  obtain ⟨x, hA, hG, -⟩ := w301847 ι Unit s k hι hU w578897 hs (fun j _ => g j) τ γ
      (fun j _ => w370835 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(w618899 j hj).1, div_nonneg
        (w735406 _) w281186.le, by rw [div_le_iff₀ w281186]; linarith [(w618899 j hj).2.2.1]⟩,
      (w618899 j hj).2.2.2.1, by simpa using (w618899 j hj).2.2.2.2⟩)
  have w896707 : B (5 * a ^ 2) (v074912.sz k) ≤ w009727 n B a k :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ w786317)
  have w632629 : v538031 e₀ (B (5 * a ^ 2) (w834666 ι κ Unit n s k x).k) F ≤ J :=
      le_trans ((w539082 e₀ F).2.1 _ _ w896707) w513829
  have hM' : w370835 M ≤ ((w834666 ι κ Unit n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  obtain ⟨q, hq, w768266, w264725⟩ := hM F _ J (hwf x) (w298289 ι κ n s k x)
      (w053833 ι κ Unit n s k x w578897) rfl card w632629 M w646646 hM'
  refine ⟨q, hq, w768266, ?_⟩
  intro y e ρ w446436 hρ w294486
  obtain ⟨p, hp, σ, N, hpq, w573236, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (w028066 w373196 F ι κ n s k hι hκ hn hnk hL
        (B (5 * a ^ 2) (v074912.sz k)) J pl w g τ γ M q y e ρ x w173639 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1, (w618899 j hj).2.2.1⟩) w446436
          (fun i => (hρ i).1) w294486 hA)
  refine ⟨p, hp, σ, hpq, w573236, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, w432456⟩ := w828961 F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact w812492 w390481 w265611 w738276 w967168
    (w625677 w738276 w972435 w188994 w725736 w418795 w255623) w556044 ι κ n s k hι hκ hn
        hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => w370835 (w825281 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => w370835 (w i) / J)
    (fun c => ⟨(w955726 σ (ρ c)).trans (hρ c).1.1, w432456 c⟩) hkp w844260 w360284
    (fun i => by show w370835 (y (pl i)) / J = w370835 (w i) / J; rw [w294486 i i.2]) hG
        (w927163 _ hrep) hA

end w439130.w949381.w391179.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v033979
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)
open w439130.E.w735106 (w455204)
open Module w735106
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open w821328 in
theorem w825268 : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  v538031 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (w885182 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (w093005 k : ℝ) * (Q' + 1) * Real.log q ≤ w885182 k * J ∧ Real.log q ≤
      w455204 k * J ∧
    Q' * Real.log q ≤ w885182 k * J ∧ Q' * Real.log (3 + v200100 F) ≤ w885182 k * J := by
  intro F _ _ k Q' q J hk w513829 hq w768266
  obtain ⟨w262360, -, hB, hBc, -⟩ := w539082 e₀ F
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w181692 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ w578897
  have w307765 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have w674354 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have w350689 : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have w112085 : a ^ 2 ≤ J := w674354 ▸ (hB _).trans w513829
  have w632629 : 0 < J := by nlinarith
  have w890153 : ((w885182 k : ℕ) : ℝ) = 4 * k := by simp [w885182]
  have w121855 : ((w093005 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [w093005]
  have w123109 : (w885182 k : ℝ) * J = 4 * k * J := by rw [w890153]
  have w422429 : J ≤ (w885182 k : ℝ) * J := by rw [w123109]; nlinarith
  have w284504 : 4 * a ^ 2 ≤ (w885182 k : ℝ) * J := by rw [w123109]; nlinarith
  have w094685 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have w137697 := w103960 a ((w885182 k : ℝ) * J) q (by nlinarith) w284504 hq w768266
  have w452990 : (w093005 k : ℝ) * (Q' + 1) = a / 10 := by rw [w121855, ha]; ring
  refine ⟨w632629, w094685, by rw [w452990]; exact w137697, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle w094685.le
        _ ≤ (w885182 k : ℝ) * J := w137697
        _ = 4 * k * J := w123109
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [w455204, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle w094685.le
      _ ≤ (w885182 k : ℝ) * J := w137697
  · have hr := w154297 F w262360
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [w674354, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have w463900 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have w728137 : 1 + Real.log (finrank ℚ F) + w836812 F ≤
        (1 + Real.log (finrank ℚ F) + w836812 F) := by nlinarith
    have w802026 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + w836812 F := by linarith
    calc (Q' : ℝ) * Real.log (3 + v200100 F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + w836812 F)) :=
          mul_le_mul_of_nonneg_left hr w307765
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + w836812 F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + w836812 F) :=
          mul_le_mul w802026 w728137 hS (by positivity)
      _ ≤ v538031 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := w513829
      _ ≤ (w885182 k : ℝ) * J := w422429

omit he in
private theorem v508280 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (w513829 : 0 < J)
    (h : w168457 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ w168457 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 w513829
  linarith

theorem w497603 : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    v538031 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (w885182 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          v200100 F * w (z (u j) : F)) →
  (∀ l : w056039 ι Unit s, w859413 n k q J τ z u l * Real.log q ≤ w716883 n k τ u l * (w885182 k * J) ∧
    Q' * (w168457 (w696057 n k q J z u c l) - w859413 n k q J τ z u l * Real.log q) ≤ w885182 k * J) ∧
  (w093005 k : ℝ) * (Q' + 1) * Real.log q ≤ w885182 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c w513829 hz w766263 hq w423175 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨w632629, -, w036682, w985724, hQq, w669174⟩ := w825268 he F k Q' q J hk w513829 hq w423175
  have hz' : ∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, v508280 w632629 (hz l).1, (hz l).2⟩
  have w494166 := w709340 F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hz'
  have w200317 := w709842 w692435 F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hQq hz'
      (fun j => (w766263 j j.2).1)
  have w539375 := w115441 w692435 F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hQq w669174 hz'
      (fun j => w766263 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, w036682⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact w494166.1 l
  · exact w494166.2
  · fin_cases a
    · exact w200317 j 0 (Or.inl rfl)
    · exact w200317 j 1 (Or.inr rfl)
    · exact w539375 j 2 (Or.inl rfl)
    · exact w539375 j 3 (Or.inr rfl)

theorem w401520 (hR : w407550) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : w213642 (fun F _ _ ι κ _ _ => w072665 F ι κ) e₀ n (6 * a ^ 2) B) :
    w213642 (fun F _ _ ι κ _ _ => w265919 F ι κ) e₀ n a (E.w295084 B) := by
  intro F _ _ ι κ _ _ s k J w419773 w372949 hsa hak w513829 z ρ u g τ γ M hz hρ hu w646646 w354958
  have hι := w419773.trans hak
  have hκ := w372949.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', w633556⟩ := v298554.w615242 (φ := Unit) w419773 w372949
      (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, w112245, -, -⟩ := w539082 e₀ F
  obtain ⟨-, -, -, -, -, w058584, w578897⟩ :=
    w439130.E.w735106.w686411 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have w896707 : B (w093005 k) + 1 ≤ E.w295084 B k := by
    unfold E.w295084 w093005
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) :=
          Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have w281186 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le w896707) ((w112245 _).trans w513829)
  have w890153 : (1 : ℝ) ≤ w885182 k := by exact_mod_cast (show 1 ≤ w885182 k by unfold w885182; omega)
  have hJ' : v538031 e₀ (B (w093005 k)) F ≤ w885182 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le w896707)).trans w513829).trans (le_mul_of_one_le_left w281186.le w890153)
  obtain ⟨w551961, hτ', w618899, w759163, w643666⟩ := w664007 F ι n s k hι hn hnk hs J z u g τ γ M w281186 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) w646646 w354958
  obtain ⟨q, hq, w423175, w264725⟩ := hA F (w056039 ι Unit s) (w844196 κ Unit s) s (w093005 k)
      (w885182 k * J) hι' hκ' hs' w633556 hJ'
    (w829441 s) (fun j => z (u j)) g (w716883 n k τ u) (w451514 k γ) (w744622 s z u M) hτ'
    (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.2.1, (w618899 j hj).2.2.2.1, (w618899 j hj).2.2.2.2.1,
        (w618899 j hj).2.2.2.2.2.1⟩)
    w759163 w643666
  have hDiv := w150241 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          v200100 F * w (z (u j) : F) := by
    intro j hj w
    have h := (w618899 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have w285666 : v538031 e₀ ((10 ^ 4 * k ^ 8 * (B (w093005 k) + 1)) ^ 2) F ≤ J := w513829
  obtain ⟨hadm, -⟩ := w497603 he F ι n s k hι hn hnk hs (B (w093005 k)) J z u τ q c w285666 hz
    (fun j hj => ⟨(w618899 j hj).2.1, (hu j hj).2.1⟩) hq w423175 hc
  have w843468 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨w551961 l, (hz l).2⟩
  obtain ⟨hrel, w188509⟩ := w831082 F ι κ n s k hι hκ hn hnk hs (E.w295084 B k)
      (B (w093005 k)) J z ρ u τ q c w281186 w896707 w843468 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, w225853⟩ := w264725 (w696057 n k q J z u c) (w859413 n k q J τ z u)
    (w126728 n k τ (w479713 n k τ ρ) ρ u) hadm hrel w188509
  obtain ⟨w705934, w396826⟩ := w678458 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : w056039 ι Unit s → v608917 p := fun l =>
      (↑w705934⁻¹ : v608917 p) ^ w859413 n k q J τ z u l * σ (w696057 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : v608917 p) ^ w859413 n k q J τ z u l * z' l = σ (w696057 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← w396826, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have w428092 := w101172 F ι κ n s k τ ρ u (v608917 p) σ w843468 (fun i => (hρ i).1.1)
  have hK2 : w546075 p n s (w093005 k) z' (w126728 n k τ (w479713 n k τ ρ)
      (fun i => MvPolynomial.map σ (ρ i)) u)
      (w829441 s) g (w716883 n k τ u) (w451514 k γ) := by
    have e : (fun i => MvPolynomial.map σ (w126728 (s := s) n k τ (w479713 n k τ ρ) ρ u i)) =
        w126728 n k τ (w479713 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext w428092.1
    rw [← e]
    exact w225853 z' hz'
  have hmt : ((q : ℕ) : v608917 p) ^ w529005 n k q J * z' w568198 = 1 := (hz' w568198).trans (map_one σ)
  have w053404 := w837817 ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i))
      (w479713 n k τ ρ) w843468
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (w618899 j hj).2.2.2.2.2.2⟩) w428092.2 _ z' hmt hK2
  have w167635 : (fun l => (((q : ℕ) : v608917 p) ^ w529005 n k q J) ^ w927159 n k τ l * z' (Sum.inl l)) = fun l =>
      σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [w167635] at w053404
  refine ⟨p, hp, σ, ?_, w058584.trans hkp, w053404⟩
  have e : σ (w744622 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [w744622, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end w439130.w906888.v033979

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v033979
open w357961 MvPolynomial NumberField v896959 Module w735106.v105787

private theorem w331559 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ}
    (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (w751433 z U V l)) =
        w751433 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem w968631 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (w170455 ρ u m i)) =
        w170455 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [w170455, map_rename]
  · simp [w170455]

private theorem w217616 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S)
    (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open w735106.v105787.w604267 in
theorem w952149 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    v538031 e₀ (w096240 B k) F ≤ J →
    2 ≤ w281795 F ∧ 0 < J ∧ v538031 e₀ (B (w368313 k)) F ≤ 2 * J ∧
    (B (w368313 k) : ℝ) * Real.log (9 * w281795 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * w281795 F ^ 2) ≤ J ∧ Real.log (9 * w281795 F) ≤ J / 4 := by
  intro F _ _ B k J hk w513829
  obtain ⟨hb, hmono, -, w800715, -⟩ := w539082 e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (w368313 k) := Nat.cast_nonneg _
  have hq : (w096240 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (w368313 k) + 1) := by
    simp only [w096240, w368313]
    push_cast
    ring
  have w094685 : 100 * ((B (w368313 k) : ℝ) + 1) ≤ w096240 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (w368313 k) : ℝ) + 1)
        (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have w423175 : 100 * (k : ℝ) ≤ w096240 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have w393422 := w800715 (w096240 B k) 1 he
  rw [pow_one] at w393422
  have hab : 0 ≤ Real.log (finrank ℚ F) * w836812 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + w836812 F ≤
      (1 + Real.log (finrank ℚ F) + w836812 F) := by
    nlinarith
  have w681560 : (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤ J := by
    linarith
  have w158248 : 100 * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
      (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w632629 : 0 < J := by linarith
  have hμ := w001438 F
  have w196687 := w322940 F
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have w320922 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * w281795 F ^ 2) ≤
      10 * (1 + Real.log (finrank ℚ F) + w836812 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have w831488 : Real.log (9 * w281795 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + w836812 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, w632629, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (w836812 F) := Real.one_le_exp hb
    unfold w281795
    nlinarith
  · have hle : B (w368313 k) ≤ w096240 B k := by
      have : (B (w368313 k) : ℝ) ≤ w096240 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (w368313 k) : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
        (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
        (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem w486392 (hE : w890842) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : w213642 (fun F _ _ ι κ _ _ => w265919 F ι κ) e₀ n (3 * a) B) :
    w213642 (fun F _ _ ι κ _ _ => w509073 F ι κ) e₀ n a (w096240 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak w513829
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM w354958
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, w632629, w285666, hB', w394241, w847376⟩ := w952149 he F B k J hk w513829
  have w816570 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ w370835 (z (u j)) ≤ w370835 U ∧
      w168457 U ≤ w168457 (z (u j)) + Real.log (9 * w281795 F) ∧ w168457 V ≤
          w168457 (z (u j)) + Real.log (9 * w281795 F) ∧
      w168457 m ≤ Real.log (9 * w281795 F ^ 2) ∧ w370835 m ≤ Real.log (9 * w281795 F ^ 2) :=
    fun j => w715643 (w277623 hE) w157788 F (z (u j)) (hu j j.2).2.1
  choose U V m w375108 using w816570
  have w966832 : k ≤ w368313 k := by unfold w368313; nlinarith
  have w055344 : 3 * k ≤ w368313 k := by unfold w368313; nlinarith
  have w179842 : Fintype.card (w203952 ι s) ≤ 3 * a := by
    simp only [w203952, Fintype.card_sum, Fintype.card_fin]
    omega
  have w826264 : Fintype.card (w464163 κ s) ≤ 3 * a := by
    simp only [w464163, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (w368313 k) ≤ w096240 B k := by
    unfold w096240 w368313
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have w240261 := w008678 F ι s J z u τ U V w632629 w847376 hz fun j =>
      ⟨(w375108 j).2.2.2.2.1, (w375108 j).2.2.2.2.2.1⟩
  have w721173 := w150684 F ι κ s k (w096240 B k)
      (B (w368313 k)) J z ρ u U V m hk hQ w632629 hρ fun j =>
    ⟨(w375108 j).1, (mul_le_mul_of_nonneg_left (w375108 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', w643666⟩ := w942500 F ι s k J z u g γ M U V m hk hs w632629 w394241
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM w354958
    fun j => ⟨(w375108 j).2.1, (w375108 j).2.2.1, (w375108 j).2.2.2.1, (w375108 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, w225853⟩ :=
      hB F (w203952 ι s) (w464163 κ s) s (w368313 k) (2 * J) w179842 w826264
    (by omega) (by omega) w285666 (w751433 z U V) (w170455 ρ u m) (w903972 u s) g (w418742 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) w240261 w721173 hst hM' w643666
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt w966832 hkp, ?_⟩
  rw [w331559, w968631] at w225853
  refine w496967 w756679 w257237
      (w738128 w257237 w842953) w547455 w842953 w130396
    w297168 p ι κ n s k (w368313 k) (fun l => σ (z l))
        (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn w055344 ?_ (fun j hj => (hu j hj).1) w225853
  have w728137 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact w217616 _ w728137

end w439130.w906888.v033979

end

end
