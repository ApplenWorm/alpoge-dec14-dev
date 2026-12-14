module

public import P.M24752
public import P.M52190
public import P.M74540
public import P.M38826
public import P.M63565
public import P.M12812
public import P.M18435
public import P.M12141
public import P.M20510
public import P.M92975
public import P.M90389
public import P.M41127
public import P.M67664
public import P.M89781
public import P.M94378

public import P.M30107

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w725046

open w883580 w357961 w357961.w080701 w903466 w920300.v476208.w771270

set_option maxHeartbeats 800000 in
theorem w842692 (hS : w416668) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → w849085 m a → (∀ j μ, a j μ ≤ 1) → g.w616240 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) →
    ∀ (s Q : ℕ) [NeZero s] [NeZero Q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ Q → q₀ ^ m * s ≤ Q →
      Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.w514595 sc Q a) (B : w131897 → ZMod Q) (X : w131897 → ZMod (q₀ ^ m * s)), w369767 (v908891 B X) →
      w530770 (J.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨w178640, w325102⟩ := w991225.w581113 hS
  obtain ⟨w151872, hI⟩ := w855291.w635191 hS (w178640 + 3) (2 * c₁ + 10) (by omega) (by omega)
  refine ⟨w151872 + 4 * (4 * c₁ + 16) + 4, ?_⟩
  intro w sc g hR hG q₀ _ hq₀ w474728 l L w717807 w054873 a m hm hst w399561 hon hsupp s Q _ _ w894379 w034466 w119461 J B X hBX
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, w665466⟩, hK, w491383, w874779, w691213, w613119, w895748, w223238, w594193⟩ := hR
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hRI : w111917 w151872 sc g := w111917.mono (by omega) ⟨⟨he, w665466⟩, hK, w491383, w874779, w691213, w613119, w895748, w223238, w594193⟩
  have w669937 : (g.β * sc.T) ^ w151872 ≤ sc.G := le_trans (pow_le_pow_right₀ w320978 (by omega)) hG
  obtain ⟨sc', hω, hn, hlo, hY, hT', w681963, hee, hG', hτ', hR', w171581, w564350, w365556⟩ := hI w sc g hRI w669937
  have w591385 : 2 ≤ q₀ := hq₀.two_le
  have w533376 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  obtain ⟨k, w578897, w053627⟩ := w027893 w591385 (A := Real.exp (3 * sc.T / 2))
    (Real.one_le_exp (by linarith))
  have w621942 : sc.T ≤ Real.exp (sc.T / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := sc.T / 2) (by linarith)
    nlinarith
  have w562657 : ((q₀ ^ k : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Nat.cast_pow]
    calc (q₀ : ℝ) ^ k ≤ q₀ * Real.exp (3 * sc.T / 2) := w053627
      _ ≤ Real.exp (sc.T / 2) * Real.exp (3 * sc.T / 2) :=
          mul_le_mul_of_nonneg_right (w474728.trans w621942) (Real.exp_pos _).le
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; ring_nf
  have w900818 : Real.exp (3 * sc.T / 2) ≤ ((q₀ ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact w578897
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w884515 : (Q : ℝ) ≤ Real.exp (sc.T / 2) := by
    rw [← Real.log_le_iff_le_exp w332728]; exact w119461
  have w706041 : (1 : ℝ) ≤ sc.T ^ (w151872 + 4 * (4 * c₁ + 16) + 4) := one_le_pow₀ w857782
  have w244770 : (q₀ : ℝ) ^ m ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) w706041) w894379
  have w062960 : m ≤ k := by
    by_contra hcon
    have h1 : (q₀ : ℝ) ^ k ≤ (q₀ : ℝ) ^ m := pow_le_pow_right₀ w533376 (by omega)
    have h2 : Real.exp (sc.T / 2) < Real.exp (3 * sc.T / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ w857782 (by omega)
  have w791868 : 2 * sc.T ≤ sc'.T := by
    rw [hT']
    have h1 : sc.T ^ 2 ≤ sc.T ^ (2 * c₁ + 10) := pow_le_pow_right₀ w857782 (by omega)
    nlinarith
  obtain ⟨J', hJ'⟩ := w178017.w514595.v746314 w J hω hn hlo hY hTT' hee hG'.ge hτ'.le
    (by rw [hY, hn, hτ']; exact J.hat)
  obtain ⟨w955620, w815779, hBX⟩ := w250976.1 hBX
  haveI : NeZero (q₀ ^ k) := inferInstance
  obtain ⟨B₂, hB₂, w709652⟩ := w264918 (ZMod (q₀ ^ k)) (Z := v908891 B X) (Loc.v908891 w955620.1 w815779.1)
  have w019538 : w369767 (v156606 B (w136914 X)) ∧ Indep (v156606 B (w136914 X)) X := by
    have h := Indep.w381272 w955620 hBX fun x : ZMod (q₀ ^ m * s) => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h
  have hL : w369767 (fun o => B₂ o + (((v156606 B (w136914 X) o).val : ℕ) : ZMod (q₀ ^ k))) ∧
      Indep (fun o => B₂ o + (((v156606 B (w136914 X) o).val : ℕ) : ZMod (q₀ ^ k))) (v908891 B X) := by
    have h := Indep.w381272 hB₂ w709652 fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight ((((z.1 + ((z.2.val : ℤ) : ZMod Q)).val : ℕ) : ZMod (q₀ ^ k)))
    exact h
  have w969545 : 0 < q₀ ^ m := pow_pos hq₀.pos m
  have hU : ∀ o, ((((X o).val / q₀ ^ m : ℕ) : ZMod s)).val = (X o).val / q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (X o)))
  have w640087 : ∀ o, ((((X o).val % q₀ ^ m : ℕ) : ZMod (q₀ ^ m))).val = (X o).val % q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.mod_lt _ w969545)
  have hUX : w704569 (fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) X := fun ω ω' h => by simp only [h]
  have w698812 : w369767 (v908891 B X) := w250976.2 ⟨w955620, w815779, hBX⟩
  have hu : w369767 (v908891 (v908891 B X) B₂) := w250976.2 ⟨w698812, hB₂, w709652.symm⟩
  have w268380 : 2 * q₀ ^ m ≤ Q := by
    have h1 : (2 : ℝ) ≤ sc.T ^ (w151872 + 4 * (4 * c₁ + 16) + 4) :=
      le_trans (by linarith) (le_self_pow₀ w857782 (by omega))
    have h3 : (2 : ℝ) * q₀ ^ m ≤ Q :=
      calc (2 : ℝ) * q₀ ^ m ≤ sc.T ^ (w151872 + 4 * (4 * c₁ + 16) + 4) * q₀ ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (q₀ : ℝ) ^ m * sc.T ^ (w151872 + 4 * (4 * c₁ + 16) + 4) := mul_comm _ _
        _ ≤ Q := w894379
    exact_mod_cast h3
  obtain ⟨M, w754126, w944725, hW⟩ := w753308.w331717 w w034466 w268380 hu _ hU _ w640087
  obtain ⟨J₂⟩ := w365556 a (q₀ ^ k) J.w321324 hon w399561 w900818 w562657
  have w412398 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc'.T) := by
    refine w054873.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hTT'
    linarith
  have w793476 : (1 : ℝ) ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le w195375 (by linarith)
  have w091915 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ (w178640 * (sc'.n + 1)) ≤ (q₀ : ℝ) ^ k := by
    rw [hY, hn]
    have h1 : (g.β * sc'.T) ^ (w178640 * (sc.n + 1)) ≤ (g.β * sc'.T) ^ ((w178640 + 3) * (sc.n + 1)) :=
      pow_le_pow_right₀ w793476 (Nat.mul_le_mul_right _ (by omega))
    rcases lt_or_ge (sc.Y ^ sc.n) 0 with w597482 | w597482
    · have : sc.Y ^ sc.n * (g.β * sc'.T) ^ (w178640 * (sc.n + 1)) < 0 :=
        mul_neg_of_neg_of_pos w597482 (by positivity)
      linarith [pow_pos (show (0 : ℝ) < q₀ by positivity) k]
    calc sc.Y ^ sc.n * (g.β * sc'.T) ^ (w178640 * (sc.n + 1))
        ≤ sc.Y ^ sc.n * (g.β * sc'.T) ^ ((w178640 + 3) * (sc.n + 1)) := mul_le_mul_of_nonneg_left h1 w597482
      _ ≤ Real.exp (3 * sc.T / 2) := w171581
      _ ≤ (q₀ : ℝ) ^ k := w578897
  have w752295 : (q₀ : ℝ) ^ k ≤ Real.exp sc'.T := by
    have := w562657; rw [Nat.cast_pow] at this
    exact this.trans (Real.exp_le_exp.2 w791868)
  obtain ⟨η, w206978, w799847, w134774⟩ := w325102 w sc' g (w111917.mono (by omega) hR') q₀ hq₀ (w474728.trans hTT') l L w717807 w412398
    a m (by rw [hn]; exact hm) hst w399561 hon hsupp k w062960 w091915 w752295
    (fun η h1 h2 h3 => w365556 η (q₀ ^ k) (hn ▸ h1) h2 h3 w900818 w562657)
  have w639283 : (0 : ℝ) < q₀ := by positivity
  have w985945 : 4 * g.β * (Q : ℝ) ≤ (q₀ : ℝ) ^ k :=
    calc 4 * g.β * (Q : ℝ) ≤ 4 * g.β * Real.exp (sc.T / 2) :=
          mul_le_mul_of_nonneg_left w884515 (by linarith)
      _ ≤ Real.exp (3 * sc.T / 2) := w564350
      _ ≤ (q₀ : ℝ) ^ k := w578897
  have w814361 : 0 < g.β := by linarith
  have w473606 : 4 * (Q : ℝ) ≤ sc.τ * (q₀ : ℝ) ^ k := by
    calc 4 * (Q : ℝ) = g.β⁻¹ * (4 * g.β * Q) := by field_simp
      _ ≤ g.β⁻¹ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_left w985945 (inv_nonneg.2 w814361.le)
      _ ≤ sc.τ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_right w665466 (by positivity)
  have w337139 : 4 * (q₀ : ℝ) ^ m ≤ sc'.τ * (q₀ : ℝ) ^ k := by
    rw [hτ']; linarith [mul_le_mul_of_nonneg_left w244770 (show (0 : ℝ) ≤ 4 by norm_num)]
  have hN := w576755.w450801 w w062960 J₂ w206978 w799847 w337139 w134774 w754126
  have w102878 := funext w944725
  rw [← w102878] at hN
  have w395006 := hW (J₂.Y _) (J₂.fix _ hL.1)
  have w254702 := w178017.w514595.w847700 w J₂ hL.1
  set p : ℝ := ((q₀ ^ m : ℕ) : ℝ) / (Q : ℝ) with hp
  have w767044 : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have he'0 : 0 ≤ sc'.e := sc'.w126749.le
  have w388132 : 0 ≤ sc'.T := by linarith
  have w014627 : 0 ≤ 1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
      2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by positivity
  have w286148 : w530770 (J₂.Y fun o => B₂ o + (((v156606 B (w136914 X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (w851296 w.A.tow058570 (v908891 (v908891 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂)) ≤
      1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
        2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by
    have h1 : 2 * w225675 (J₂.Y fun o => B₂ o + (((v156606 B (w136914 X) o).val : ℕ) : ZMod (q₀ ^ k))) *
        Real.sqrt (Real.binEntropy p) ≤ 2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) :=
      mul_le_mul_of_nonneg_right (by linarith) w767044
    linarith only [w395006, hN, h1]
  have w199054 : w704569 (v156606 B (w136914 X)) (v908891 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [v156606, w136914, h1, h2]
  have w311942 : w704569 (v908891 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) (v908891 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [v908891, h1, h2]
  have w667282 : w704569 (v908891 (v156606 B (w136914 X)) (v908891 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) (v908891 B X) :=
    fun ω ω' h => by
      have h1 := w199054 ω ω' h
      have h2 := w311942 ω ω' h
      simp only [v908891] at h1 h2 ⊢
      rw [h1, h2]
  have w610723 : Indep (v156606 B (w136914 X)) B₂ := Indep.mono w709652.symm w199054 (w063112.w656511 _)
  have hcard : (Fintype.card (ZMod (q₀ ^ k)) : ℝ) ≤ Real.exp sc'.T := by
    rw [ZMod.card]; exact w562657.trans (Real.exp_le_exp.2 w791868)
  have w165650 : (Q : ℝ) / ((q₀ ^ k : ℕ) : ℝ) ≤ sc'.τ / 4 := by
    rw [hτ', div_le_div_iff₀ (by rw [Nat.cast_pow]; positivity) (by norm_num), Nat.cast_pow]
    linarith only [w473606]
  have hO := w281391.w845277 hB₂ (V := fun o => (v156606 B (w136914 X) o).val) (Q := Q) (fun o => ZMod.val_lt _)
  have hpr : v780494 (fun o => w136914 (fun o => B₂ o + (((v156606 B (w136914 X) o).val : ℕ) : ZMod (q₀ ^ k))) o ≠
      (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) (B₂ o) + ((1 : ℕ) : ℤ) * w136914 (v156606 B (w136914 X)) o) ≤ sc'.τ / 4 := by
    refine le_trans (le_of_eq ?_) (hO.trans w165650)
    congr 1
    funext o
    simp only [w136914, Nat.cast_one, one_mul]
  have hd := v476208.w991921 w J₂ J' le_rfl (fun P _ => Nat.coprime_one_left P) hB₂.1 hcard w019538.1 w610723
    (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) hL.1 hpr
  have hUV : Indep (v908891 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂ :=
    Indep.mono w709652.symm w311942 (w063112.w656511 _)
  have w809685 := Indep.mono w709652.symm w667282 (w063112.w656511 B₂)
  have w990764 : Indep (fun o => B₂ o + (((v156606 B (w136914 X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (v908891 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Indep.mono hL.2 (w063112.w656511 _) w311942
  have w970169 := (w075432 (W := w.A.tow058570) w990764 (J₂.fix _ hL.1)).2
  have w484035 : Loc (v908891 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Loc.v908891 w955620.1 (w815779.1.w966344 hUX)
  have w107961 : H (v908891 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) ≤ 2 * sc.T := by
    have h1 := w011795 w955620.1 (w815779.1.w966344 hUX)
    have h2 := w899499 w815779.1 hUX
    have h3 : H B = Real.log Q := by rw [w955620.H, ZMod.card]
    have h4 : H X ≤ Real.log Q := by
      rw [w815779.H, ZMod.card]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) (by exact_mod_cast w034466)
    linarith only [h1, h2, h3, h4, w119461, w857782]
  have w760078 : H B₂ ≤ 2 * sc.T := by
    rw [hB₂.H, ZMod.card, Real.log_le_iff_le_exp (by rw [Nat.cast_pow]; positivity)]
    exact w562657
  have hΛ : (1 : ℝ) ≤ sc.T ^ (c₁ + 2) := one_le_pow₀ w857782
  have w751357 := v476208.v542217.w775251 w.A w484035 hB₂.1 w019538.1.1 hUV w809685 (J₂.mean _ hL.1) (J'.mean _ w019538.1)
    (J'.fix _ w019538.1) hΛ w014627 w107961 w760078 hd w286148 (by rw [w970169]; linarith only [w014627])
  have hfin : w530770 (J.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 B) ≤
      w530770 (J'.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 (v908891 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) := by
    rw [hJ']
    have w873894 : Indep B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s) := Indep.mono hBX (w063112.w656511 _) hUX
    rw [(w878789 (W := w.A.tow058570) w873894).1]
    have h1 := w828581 (J.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 B)
      (w851296 w.A.tow058570 fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))
    have h2 := (w075432 (W := w.A.tow058570) (Indep.mono w019538.2 (w063112.w656511 _) hUX) (J.fix _ w019538.1)).2
    linarith only [h1, h2]
  have hp0 : 0 ≤ p := by positivity
  have w876976 : p ≤ (sc.T ^ (4 * (4 * c₁ + 16)))⁻¹ := by
    have w236722 : sc.T ^ (4 * (4 * c₁ + 16)) ≤ sc.T ^ (w151872 + 4 * (4 * c₁ + 16) + 4) :=
      pow_le_pow_right₀ w857782 (by omega)
    have hm : (q₀ : ℝ) ^ m * sc.T ^ (4 * (4 * c₁ + 16)) ≤ Q :=
      le_trans (mul_le_mul_of_nonneg_left w236722 (by positivity)) w894379
    rw [hp, Nat.cast_pow, div_le_iff₀ w332728, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hm
  have hnum := w831941 (cF := w178640) w879478 hT' w681963 hp0 w876976
  linarith only [hfin, w751357, hnum]

end w920300.v476208.w725046
