import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (w544844)
open w439130.G (w036615 w536022)

namespace w097616

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w687707 {K : v479324 A n} (hK : K.w306008) : K.w922789 + K.S.w794754 ≤ K.L := by
  have h1 := hK.w846178.2.2.1
  have h2 := hK.v170258 hK.w705503.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.w705503.le (hK.w654653 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem w641882 {K : v479324 A n} (hK : K.w306008) : 2 * K.w922789 ≤ K.L := by
  have h1 := hK.w846178.2.2.1
  have h2 := hK.v170258 hK.w705503.le (show 13 < 60 by norm_num)
  have h3 := hK.w846178.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.w705503.le (hK.w654653 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem w582976 {K : v479324 A n} (hK : K.w306008) : K.L ≤ K.J :=
  div_le_self hK.w705503.le (hK.v523752 13)

theorem w592035 {K : v479324 A n} (hK : K.w306008) (w222759 : w328699 K) {c : ℕ} (y : A.M.F)
    (hy : K.w143539 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.w135607 (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine w222759.low _ _ (w222759.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.w118401; omega) (by omega)

theorem w814350 (w868444 : w473098) {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.w306008) (w222759 : w160427 K.S) (w072722 : w240415 K dep τ) (R : v162585 K dep τ) (x : w001217 K dep) :
    K.S.w953472 K.μ fun P => (x.2 : ℕ) + 1 ≤ v153280 K τ (G.w036615.v153197 x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + v115716 K dep (w473205 K dep x.1 x.2) + K.w922789 ≤
        v115716 K dep (w473205 K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      w737117 (X := A.X P.1) R.Z ((A.v132842 P.1).v885041 ((m : ℝ≥0) • R.yp))
        (w038678 (w137006 (w473205 K dep x.1 ((x.2 : ℕ) + 1)) (w473205 K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.w485201 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ v153280 K τ (G.w036615.v153197 x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (w072722.w825512 (G.w036615.v153197 x.1)).2.1
    have w802658 : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have w713276 : w473205 K dep x.1 ((x.2 : ℕ) + 1) ≠ w473205 K dep x.1 x.2 := by
      intro h
      have := (w072722.w917227 _ _ _ _ hi1 w802658 h).2
      omega
    have w799798 : v190655.int (w473205 K dep x.1 ((x.2 : ℕ) + 1)) = v190655.int (w473205 K dep x.1 x.2) :=
      (w072722.kind.1 _ _).trans (w072722.kind.1 _ _).symm
    have w328243 : v115716 K dep (w473205 K dep x.1 x.2) + 2 * K.w922789 ≤
        v115716 K dep (w473205 K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [w072722.w839370 _ _ w802658, w072722.w839370 _ _ hi1]
      have := w641882 hK
      push_cast
      linarith
    have e1 : (fun j => w656684 K dep τ (w473205 K dep x.1 ((x.2 : ℕ) + 1), j)) =
        w544844 (G.w036615.v879376 x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => w072722.w711915 _ _ j hx
    have e0 : (fun j => w656684 K dep τ (w473205 K dep x.1 x.2, j)) = w544844 (G.w036615.v879376 x.1) x.2 :=
      funext fun j => w072722.w711915 _ _ j (Nat.le_of_succ_le hx)
    have hint : w004246 (fun j => w656684 K dep τ (w473205 K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => w656684 K dep τ (w473205 K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact w072722.w903596 x.1 x.2
    exact w222759.mono (w868444 K hK R.Z (v115716 K dep) _ _ (w656684 K dep τ) R.yp R.w024166
      (fun δ => (w072722.size δ).2) w072722.card.1 w713276 w799798 w328243 R.w377796.1 R.w377796.2 hint) le_rfl
      fun P _ h _ => h
  · exact w222759.mono (w222759.of_forall (q := fun _ => True) fun _ _ => trivial) hK.w837146
      fun _ _ _ h => absurd h hx

end w097616

open w097616 in
theorem w293919 : w246637 := by
  intro w411657 transfer w850199 w223887 w868444 A n ι _ _ K dep τ hN hS R w867326 M w965095 hM hMb
  have w222759 := w411657 K.S
  have w072722 := w850199 K dep τ hN hS
  have mk := w223887 K hN
  have hμ := hN.w837146
  have w308160 := hN.w456622.1
  have w573652 := hN.w209095
  have w878374 := w222759.all (Finset.univ : Finset (w001217 K dep)) K.μ _
    fun x _ => w814350 w868444 hN w222759 w072722 R x
  have w736185 := w222759.all (Finset.range K.j₀) (K.S.w456622 + K.S.w456622)
    (fun l P => A.B.v345744 P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.v345744 P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.w427422.2.2 l (Finset.mem_range.1 hl).le).1
      have w656160 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.w118401; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have w339318 := mk.low _ _ w656160 (Nat.pow_le_pow_right hQ (by norm_num))
      exact w222759.and
        (w222759.mono (transfer K.S _ _ (w592035 hN mk _ hU le_rfl) w339318).2.2 le_rfl
          fun _ _ h => h.1)
        (w222759.mono (transfer K.S _ _ (w592035 hN mk _ w656160 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.w135607 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.w427422.2.2 0 (Nat.zero_le _)).1
    rw [R.w427422.1] at h0
    exact w592035 hN mk _ h0 (by norm_num)
  have w094007 := w222759.all w867326.toFinset K.S.w456622
    (fun ω P => A.B.v345744 P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => w222759.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.w801304 ω).1 (hN.w078410 200))).2.2 le_rfl fun _ _ h => h.1
  have w837422 := w222759.depth M (K.Q * K.J) hM hMb
  have w590955 := w222759.and (w222759.and (w222759.and w878374 w736185) w094007) w837422
  have w075174 := hN.w654653 15
  have hU : ((Finset.univ : Finset (w001217 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast w072722.card.2.1
  have w146387 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.v321964 (show 1 ≤ 15 by norm_num)
  have w376242 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.w654653 2]) (hN.w189020 (show 2 < 15 by norm_num))
  have hC : (w867326.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le w867326).trans w965095) w146387
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have w686241 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.v321964 (show 1 ≤ 20 by norm_num))
      hN.w705503.le).trans hN.w547924
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC w573652 w308160 w075174.le
  have w823203 : ((Finset.range K.j₀).card : ℝ) * (K.S.w456622 + K.S.w456622) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.w456622 + K.S.w456622)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.w654653 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right w376242 hμ
  have w748634 : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.w311877]) w146387) hμ
  have w715732 := mul_le_mul_of_nonneg_right (hN.w189020 (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, w022361⟩, hPc⟩, w513159⟩ := w222759.w701285 w590955 (hN.w259079 (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.w794754 := (K.S.hP P hP).2
  have w881253 : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have w811480 := w687707 hN
  have w065034 := w582976 hN
  have hzJ := hN.w846178.2.2.1
  have hzs := hN.w846178.1
  have hpos : 0 ≤ (K.L - K.w922789) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) w881253.le
  have hhi : (⌊(K.L - K.w922789) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.w922789 :=
    (le_div_iff₀ w881253).1 (Nat.floor_le hpos)
  have hlo : K.L - K.w922789 <
      ((⌊(K.L - K.w922789) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ w881253).1 (Nat.lt_floor_add_one _)
  have w155656 : 0 < ⌊(K.L - K.w922789) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div w881253).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.w922789) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.w247121 P hP).2, w155656, by linarith, hhi, fun β i hi => ?_,
      fun l hl => w022361 l (Finset.mem_range.2 hl)⟩, w513159,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (w072722.w825512 (G.w036615.v153197 β)).2.1)
  have w328243 : (⌊(K.L - K.w922789) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      v115716 K dep (w473205 K dep β i) + K.w922789 ≤ v115716 K dep (w473205 K dep β (i + 1)) := by
    rw [w072722.w839370 β i hi1.le, w072722.w839370 β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ w328243 (by linarith)

end w439130.w906888.w682013.v992012
