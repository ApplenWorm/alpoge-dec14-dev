import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

section
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w687707 {K : v479324 d n} (hK : K.w306008) : K.w922789 + K.S.w794754 ≤ K.L := by
  have h1 := hK.w846178.2.2.1
  have h2 := hK.v170258 hK.w705503.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.w705503.le (hK.w654653 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem w582976 {K : v479324 d n} (hK : K.w306008) : K.L ≤ K.J :=
  div_le_self hK.w705503.le (hK.v523752 13)

theorem w485005 {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.w306008) (w072722 : w240415 K dep τ)
    (R : v162585 K dep τ) (β : w036615 dep) (i : ℕ) (hi : i + 1 ≤ v153280 K τ (G.w036615.v153197 β)) :
    K.w895110 R.Z (v115716 K dep) (w473205 K dep β (i + 1)) (w473205 K dep β i) (w656684 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (w072722.w825512 (G.w036615.v153197 β)).2.1
  have w802658 : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.w024166, fun δ => (w072722.size δ).2, w072722.card.1, ?_, ?_, R.w377796.1, R.w377796.2, ?_, w072722.sum.2.1⟩
  · intro h
    have := (w072722.w917227 β β (i + 1) i hi1 w802658 h).2
    omega
  · rw [w072722.w839370 β i w802658, w072722.w839370 β (i + 1) hi1]
    have h1 := w687707 hK
    have h2 := hK.w846178.2.1
    push_cast
    linarith
  · have e1 : (fun j => w656684 K dep τ (w473205 K dep β (i + 1), j)) = w544844 (G.w036615.v879376 β) (i + 1) :=
      funext fun j => w072722.w711915 β (i + 1) j hi
    have e0 : (fun j => w656684 K dep τ (w473205 K dep β i, j)) = w544844 (G.w036615.v879376 β) i :=
      funext fun j => w072722.w711915 β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact w072722.w903596 β i
end

theorem w293919 : w246637 := by
  intro w763812 w850199 w223887 w868444 A d n ι _ _ K dep τ hK hS R w867326 M w965095 hM hMb
  obtain ⟨-, -, -, -, -, -, -, w435810, w664206, w499702, w284430, w855287, -, w245847, -⟩ := w763812.w454235
  obtain ⟨-, -, -, transfer, -⟩ := w763812.rep
  have hN := hK.num
  have w072722 := w850199 K dep τ hN hS
  have w222759 := w223887 K hN
  have hμ := hN.w837146
  have w878374 := w499702 K.S (Finset.univ : Finset (w001217 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ v153280 K τ (G.w036615.v153197 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + v115716 K dep (w473205 K dep x.1 x.2) + K.w922789 ≤ v115716 K dep (w473205 K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → w737117 (A := A) (q := P) R.Z ((A.pl P).v885041 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (w473205 K dep x.1 ((x.2 : ℕ) + 1))
          (v (w473205 K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (w473205 K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.w485201 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ v153280 K τ (G.w036615.v153197 x.1)
      · exact w435810 K.S _ _ _ _ (w868444 K hK R.Z (v115716 K dep) _ _ (w656684 K dep τ) R.yp
          (w485005 hN w072722 R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact w435810 K.S 0 _ _ _ (w855287 K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.w135607 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine w222759.low _ _ (w222759.smul (K.Q ^ 24) 1 R.y₀ R.w595336.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.w118401; omega) (by norm_num)
  have w094007 := w499702 K.S w867326.toFinset K.S.w456622
    (fun ω P => A.v345744 P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => w435810 K.S _ _ _ _
      (transfer K.S _ _ hy₀ (w222759.low 1 _ (R.w000284 ω).1 (hN.w078410 60))) le_rfl fun P _ h => h.1
  have w837422 := w245847 K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have w590955 := w664206 K.S _ _ _ _ (w664206 K.S _ _ _ _ w878374 w094007) w837422
  have hU : ((Finset.univ : Finset (w001217 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast w072722.card.2.1
  have w075174 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.v321964 (show 1 ≤ 15 by norm_num)
  have hC : (w867326.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le w867326).trans w965095) w075174
  have w815241 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.v321964 (show 1 ≤ 20 by norm_num)
  have w686241 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right w815241 hN.w705503.le).trans hN.w547924
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.w311877]) hμ
  have w568057 := mul_le_mul_of_nonneg_right hU hμ
  have w144644 := mul_le_mul hC hN.w456622.2.1 hN.w456622.1 (hN.w654653 15).le
  have w715732 := mul_le_mul_of_nonneg_right (hN.w189020 (show 15 < 60 by norm_num)) hμ
  have w214103 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.w654653 15).le hμ
  obtain ⟨q, hq, ⟨w569101, w075690⟩, w780477, -⟩ := w284430 K.S _ _ w590955 (hN.w259079 (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.w794754 := (K.S.hP q hq).2
  have w881253 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have w811480 := w687707 hN
  have w372620 := hN.w846178.2.1
  have hzJ := hN.w846178.2.2.1
  have w065034 := w582976 hN
  have hpos : 0 ≤ (K.L - K.w922789) / Real.log (q : ℕ) := div_nonneg (by linarith) w881253.le
  have hhi : (⌊(K.L - K.w922789) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.w922789 :=
    (le_div_iff₀ w881253).1 (Nat.floor_le hpos)
  have hlo : K.L - K.w922789 < ((⌊(K.L - K.w922789) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ w881253).1 (Nat.lt_floor_add_one _)
  have w155656 : 0 < ⌊(K.L - K.w922789) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div w881253).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.w922789) / Real.log (q : ℕ)⌋₊, ⟨hq, w155656, by linarith, hhi, fun β i hi => ?_⟩, w780477,
    fun ω hω => w075690 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (w072722.w825512 (G.w036615.v153197 β)).2.1)
  have w328243 : (⌊(K.L - K.w922789) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + v115716 K dep (w473205 K dep β i) + K.w922789 ≤
      v115716 K dep (w473205 K dep β (i + 1)) := by
    rw [w072722.w839370 β i hi1.le, w072722.w839370 β (i + 1) hi1]
    push_cast
    linarith
  exact w569101 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ w328243 (by linarith [hN.w846178.1])

end w439130.E.w816080
