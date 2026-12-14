import P.M87593
import P.M55066
import P.M58054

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
  0 < J ∧ 0 < Real.log q ∧ (w093005 k : ℝ) * (Q' + 1) * Real.log q ≤ w885182 k * J ∧ Real.log q ≤ w455204 k * J ∧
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
      w (((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ v200100 F * w (z (u j) : F)) →
  (∀ l : w056039 ι Unit s, w859413 n k q J τ z u l * Real.log q ≤ w716883 n k τ u l * (w885182 k * J) ∧
    Q' * (w168457 (w696057 n k q J z u c l) - w859413 n k q J τ z u l * Real.log q) ≤ w885182 k * J) ∧
  (w093005 k : ℝ) * (Q' + 1) * Real.log q ≤ w885182 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c w513829 hz w766263 hq w423175 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨w632629, -, w036682, w985724, hQq, w669174⟩ := w825268 he F k Q' q J hk w513829 hq w423175
  have hz' : ∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, v508280 w632629 (hz l).1, (hz l).2⟩
  have w494166 := w709340 F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hz'
  have w200317 := w709842 w692435 F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hQq hz' (fun j => (w766263 j j.2).1)
  have w539375 := w115441 w692435 F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hQq w669174 hz' (fun j => w766263 j j.2)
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
  obtain ⟨hι', hκ', -, -, hs', w633556⟩ := v298554.w615242 (φ := Unit) w419773 w372949 (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, w112245, -, -⟩ := w539082 e₀ F
  obtain ⟨-, -, -, -, -, w058584, w578897⟩ :=
    w439130.E.w735106.w686411 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have w896707 : B (w093005 k) + 1 ≤ E.w295084 B k := by
    unfold E.w295084 w093005
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have w281186 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le w896707) ((w112245 _).trans w513829)
  have w890153 : (1 : ℝ) ≤ w885182 k := by exact_mod_cast (show 1 ≤ w885182 k by unfold w885182; omega)
  have hJ' : v538031 e₀ (B (w093005 k)) F ≤ w885182 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le w896707)).trans w513829).trans (le_mul_of_one_le_left w281186.le w890153)
  obtain ⟨w551961, hτ', w618899, w759163, w643666⟩ := w664007 F ι n s k hι hn hnk hs J z u g τ γ M w281186 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) w646646 w354958
  obtain ⟨q, hq, w423175, w264725⟩ := hA F (w056039 ι Unit s) (w844196 κ Unit s) s (w093005 k) (w885182 k * J) hι' hκ' hs' w633556 hJ'
    (w829441 s) (fun j => z (u j)) g (w716883 n k τ u) (w451514 k γ) (w744622 s z u M) hτ'
    (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.2.1, (w618899 j hj).2.2.2.1, (w618899 j hj).2.2.2.2.1, (w618899 j hj).2.2.2.2.2.1⟩)
    w759163 w643666
  have hDiv := w150241 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ v200100 F * w (z (u j) : F) := by
    intro j hj w
    have h := (w618899 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have w285666 : v538031 e₀ ((10 ^ 4 * k ^ 8 * (B (w093005 k) + 1)) ^ 2) F ≤ J := w513829
  obtain ⟨hadm, -⟩ := w497603 he F ι n s k hι hn hnk hs (B (w093005 k)) J z u τ q c w285666 hz
    (fun j hj => ⟨(w618899 j hj).2.1, (hu j hj).2.1⟩) hq w423175 hc
  have w843468 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨w551961 l, (hz l).2⟩
  obtain ⟨hrel, w188509⟩ := w831082 F ι κ n s k hι hκ hn hnk hs (E.w295084 B k) (B (w093005 k)) J z ρ u τ q c w281186 w896707 w843468 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, w225853⟩ := w264725 (w696057 n k q J z u c) (w859413 n k q J τ z u)
    (w126728 n k τ (w479713 n k τ ρ) ρ u) hadm hrel w188509
  obtain ⟨w705934, w396826⟩ := w678458 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : w056039 ι Unit s → v608917 p := fun l => (↑w705934⁻¹ : v608917 p) ^ w859413 n k q J τ z u l * σ (w696057 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : v608917 p) ^ w859413 n k q J τ z u l * z' l = σ (w696057 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← w396826, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have w428092 := w101172 F ι κ n s k τ ρ u (v608917 p) σ w843468 (fun i => (hρ i).1.1)
  have hK2 : w546075 p n s (w093005 k) z' (w126728 n k τ (w479713 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (w829441 s) g (w716883 n k τ u) (w451514 k γ) := by
    have e : (fun i => MvPolynomial.map σ (w126728 (s := s) n k τ (w479713 n k τ ρ) ρ u i)) =
        w126728 n k τ (w479713 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext w428092.1
    rw [← e]
    exact w225853 z' hz'
  have hmt : ((q : ℕ) : v608917 p) ^ w529005 n k q J * z' w568198 = 1 := (hz' w568198).trans (map_one σ)
  have w053404 := w837817 ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (w479713 n k τ ρ) w843468
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (w618899 j hj).2.2.2.2.2.2⟩) w428092.2 _ z' hmt hK2
  have w167635 : (fun l => (((q : ℕ) : v608917 p) ^ w529005 n k q J) ^ w927159 n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [w167635] at w053404
  refine ⟨p, hp, σ, ?_, w058584.trans hkp, w053404⟩
  have e : σ (w744622 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [w744622, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end w439130.w906888.v033979
