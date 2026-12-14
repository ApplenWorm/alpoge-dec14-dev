import P.M89658
import P.M40766
import P.M77512

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (v936915)
open w439130.G (w036615 w536022)

namespace w033646

variable {A : v166225} {n : ℕ} {ι : Type}

theorem w890824 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    w038678 (C := C) (ψ ∘ φ) = w038678 ψ ∘ w038678 φ := rfl

theorem w853442 {σ C : Type} : w038678 (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : v479324 A n) (dep : ι → ℕ)

def w914027 (u : ℤ) (c : w036615 dep → ℕ) (v : w529675 K dep → ℤ) : w529675 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (w473205 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem w119026 (u : ℤ) : w914027 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [w914027]
  | inr x => rfl

theorem w982917 (τ : ι → ℝ≥0) (u : ℤ) :
    w914027 K dep u (fun β => v153280 K τ (G.w036615.v153197 β)) = w318681 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem w945210 (β : w036615 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    w473205 K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem w443880 (u : ℤ) (c : w036615 dep → ℕ) (v : w529675 K dep → ℤ)
    (β : w036615 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    w914027 K dep u c v (w473205 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (w473205 K dep β k) := by
  cases i with
  | zero => simp [w914027, w473205]
  | succ j =>
    rw [w945210 β (by omega)]
    simp only [w914027]
    simp only [hi, ↓reduceIte]

theorem w964251 [DecidableEq ι] (u : ℤ) (c : w036615 dep → ℕ) (β : w036615 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    w914027 K dep u (c + Pi.single β 1) =
      w137006 (w473205 K dep β (c β + 1)) (w473205 K dep β (c β)) u ∘ w914027 K dep u c := by
  funext v x
  have hr := w945210 (K := K) β hc
  simp only [Function.comp_apply, w137006]
  by_cases hx : x = w473205 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, w443880 u c v β le_rfl hc.le, hr]
    simp only [w914027, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have w500537 : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : w036615 dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have w713276 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [w914027]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, w500537.mpr h1, ↓reduceIte]
      · have h2 := mt w500537.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem w269637 [Fintype ι] [DecidableEq ι] (w689962 : w056097) {K : v479324 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (w727006 : w240415 K dep τ) {q : Nat.Primes}
    (Z : w529675 K dep × K.C → v936915) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (w512847 : ∀ α, Loc (Z α))
    (w424931 : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ v153280 K τ (G.w036615.v153197 β) →
      w737117 Z pt (w038678 (w137006 (w473205 K dep β (i + 1)) (w473205 K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : w036615 dep → ℕ), (∀ β, c β ≤ v153280 K τ (G.w036615.v153197 β)) → ∑ β, c β = N →
      w737117 Z pt (w038678 (w914027 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨w759487, -, hcomp, -⟩ := w689962 Z pt w512847
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [w119026, w853442] using w759487
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra w264725
      push Not at w264725
      simp [w264725] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have w435530 : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have w007298 : ∀ β', c₀ β' ≤ v153280 K τ (G.w036615.v153197 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have w736880 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ v153280 K τ (G.w036615.v153197 β) := w736880 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (w727006.w825512 (G.w036615.v153197 β)).2.1
      omega
    have w495259 := hcomp _ _ _ _ _ _ (ih c₀ w007298 w435530) (w424931 β (c₀ β) htop)
    rw [← w890824, ← w964251 u c₀ β hQ, ← hsplit] at w495259
    convert w495259 using 1 <;> push_cast <;> ring

end w033646

open w033646 in
theorem w341749 : w966727 := by
  intro w267844 w689962 A n ι _ _ K dep τ w700263 w353262 q Z pt u p δ w512847 hp hδ w424931
  have w727006 := w267844 K dep τ w700263 w353262
  obtain ⟨-, hmono, -, -⟩ := w689962 Z pt w512847
  have hN : ∑ β : w036615 dep, v153280 K τ (G.w036615.v153197 β) ≤ K.Q ^ 15 :=
    calc ∑ β : w036615 dep, v153280 K τ (G.w036615.v153197 β) ≤ ∑ _β : w036615 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (w727006.w825512 _).2.1
      _ = Fintype.card (w001217 K dep) := by simp [w001217, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := w727006.card.2.1
  have hN' : ((∑ β : w036615 dep, v153280 K τ (G.w036615.v153197 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have w495259 := w269637 w689962 w727006 Z pt u w512847 (fun β i hi => w424931 β i hi) _
    (fun β => v153280 K τ (G.w036615.v153197 β)) (fun _ => le_rfl) rfl
  rw [w982917] at w495259
  exact hmono _ _ _ _ _ w495259 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712)
open w439130.G (w036615 w536022)

namespace w969002

variable {A : v166225} {q : Nat.Primes}

theorem w536976 (m : ℕ) (y y' : A.M.F) :
    dist ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ((A.v132842 q).v885041 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.v132842 q).w453492 _ _).1.trans ?_
  rw [w560912.w500733, w560912.w500733, w903466.v039638, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (w560912.w473092 (A.v132842 q).w136977 y y') (Nat.cast_nonneg m)

theorem w713155 (g : w354531) (m : ℕ) (y : A.M.F) :
    dist (g • (A.v132842 q).v885041 ((m : ℝ≥0) • y)) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.v132842 q).v885041 ((m : ℝ≥0) • y) = (A.v132842 q).v885041 ((m : ℝ≥0) • (g • y)) :=
    (A.w504797 q g ((m : ℝ≥0) • y) y ((A.v132842 q).v885041 y)).1.symm.trans
      (congrArg (A.v132842 q).v885041 (A.tow058570.w527087 g (m : ℝ≥0) y))
  rw [h]
  exact w536976 m (g • y) y

end w969002

open w969002 in
theorem w907385 : w728719 := by
  intro w850199 w514295 w806775 w676694 w400779 w345452 w572488 A n ι _ _ K dep τ hK hS R q m hG
  have w803123 := w850199 K dep τ hK hS
  have w501723 := w514295 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.w024166.1
  have w619423 : ∀ α, K.w922789 ≤ v115716 K dep α := fun α => (w803123.size α).2
  have w887369 : K.S.w889322 R.Z ((10 : ℕ) * K.π) :=
    ((w676694 K hK).2 R.Z (v115716 K dep) R.w024166 w803123.card.1).1 w619423 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.w695891 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have w219450 : 1 ≤ K.w485201 60 := hK.w829988 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := w572488 K dep τ hK hS q R.Z ((A.v132842 q).v885041 ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.w485201 59) hloc (div_nonneg hK.w987722.1.le (hK.w654653 20).le)
      (mul_nonneg hm (hK.w317451 59).le) hG.step
    have hB := (w345452 R.Z ((A.v132842 q).v885041 ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.v749107 q m) hL
    have h5 := w400779 K hK R.Z (K.w581994 _) (v604374 K dep τ) (w656684 K dep τ) R.y₀ R.yp (K.w485201 60) (K.w485201 60)
      100 100 1 1 w887369 R.w595336 R.w377796.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.w485201 60 + K.w485201 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, w501723.w076362]
    have hd : dist ((A.v132842 q).v885041 ((m : ℝ≥0) • R.yp)) (R.v749107 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.w485201 60 + K.w485201 60 + 1)) :=
      (w536976 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.w485201 59) = m * K.w485201 44 := by
      rw [mul_left_comm, hK.w576254 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have w376242 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.w189020 (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.w485201 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.w485201 60 + K.w485201 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have w360717 : K.w485201 44 ≤ K.lam :=
        (hK.w841343 (i := 0) (j := 44) (by norm_num)).trans_eq v479324.w306008.w962076
      have w264636 : K.w485201 60 ≤ K.lam :=
        (hK.w841343 (i := 0) (j := 60) (by norm_num)).trans_eq v479324.w306008.w962076
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right w376242 hK.w885716.le
      linarith [hK.w582702]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.w628091 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.w189020 (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.w987722.1.le (by norm_num) (by linarith)
    refine (w345452 R.Z (R.v749107 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have w952903 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, w952903]
  ·
    intro g hoff
    have w923137 : w931289 (R.Z ∘ Prod.map Sum.inl id) (K.v687841 (v115716 K dep ∘ Sum.inl)) 0 :=
      w439130.E.w730737.1 R.Z _ 0 R.w024166
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have w343753 : K.S.w889322 (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((w676694 K hK).2 _ (v115716 K dep ∘ Sum.inl) w923137 w803123.card.2.1).1 (fun α => w619423 _) 10
        (by norm_num)
    have w275348 : w673423 id (K.w581994 (w001217 K dep)) (K.w581994 (w001217 K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have w325487 : w932892 (w060389 g (R.Z ∘ Prod.map Sum.inl id)) (v987712 id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (w806775 K hK (R.Z ∘ Prod.map Sum.inl id) (K.w581994 (w001217 K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.w581994 (w001217 K dep)) g (w959806 K dep τ) R.y₀ (K.w485201 60) 99 1 1
      (fun α => hloc _) w325487 w275348 R.w370594
    have h3 := w400779 K hK (R.Z ∘ Prod.map Sum.inl id) (K.w581994 (w001217 K dep)) (w959806 K dep τ) (w959806 K dep τ)
      (g • R.y₀) R.y₀ (K.w485201 60) (K.w485201 60) 99 100 1 1 w343753 h2 R.w370594 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.w485201 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (w713155 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := w400779 K hK R.Z (K.w581994 _) (v604374 K dep τ) (v604374 K dep τ) R.y₀ R.y₀ (K.w485201 60) (K.w485201 60)
      100 100 1 1 w887369 R.w595336 R.w595336 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ w225675 R.y₀.w219048 := by
      have h := dist_nonneg (x := (A.v132842 q).v885041 R.y₀) (y := v887503.o)
      rwa [w877358.w128974] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.w846178.1]
    unfold w108645 v162585.v749107
    rw [w877358.w128974, w560912.w500733, w889675, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * w225675 R.y₀.w219048) = (m * Real.log (q : ℕ)) * w225675 R.y₀.w219048 := by ring
      _ ≤ K.L * w225675 R.y₀.w219048 := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (w113447 K.S (v604374 K dep τ) 0 + K.w485201 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.w848826.le
      _ = K.L * w113447 K.S (v604374 K dep τ) 0 + K.w485201 73 * K.J := by rw [mul_add, v479324.w306008.w905924]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have w153027 : K.w485201 73 ≤ K.lam :=
            (hK.w841343 (i := 0) (j := 73) (by norm_num)).trans_eq v479324.w306008.w962076
          have w376869 := hK.w189020 (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at w376869
          have w308795 : K.w485201 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.w885716]) hK.w705503.le
          linarith [w501723.all]

end w439130.w906888.w682013.v992012

end

end
