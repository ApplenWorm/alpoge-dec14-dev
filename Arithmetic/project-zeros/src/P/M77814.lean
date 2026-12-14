module

public import P.M51188
public import P.M26220
public import P.M35879
import P.M80903
import P.M20194
import P.M12300
import P.M64423
import P.M49581
import P.M07097
import P.M07785
import P.M69642
import P.M98400
import P.M94734
import P.M52114
import P.M89781
import P.M88122
import P.M00188
import P.M99878

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w707085

variable {w : w883580.w178017}

open Classical in
theorem w244561 {sc : w816080} {Γ : Type} [Fintype Γ] {k : ℕ} (hk : 0 < k) (w602379 : (k : ℝ) ≤ sc.T)
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (w691000 : 1 ≤ Hn) (w198784 : ∀ v, |(ν v : ℝ)| ≤ Hn)
    (w700731 : Real.log Hn ≤ sc.T) {pt : ℤ × ℤ} (w167635 : w318935 ν pt) (w989458 : |(pt.1 : ℝ)| ≤ Hn ∧ |(pt.2 : ℝ)| ≤ Hn)
    {t : ℝ≥0} (ht : 1 ≤ t) {R₁ D₁ o : ℝ} (hR₁ : 1 ≤ R₁) (w731726 : 0 ≤ D₁) (ho : 0 ≤ o) (w122121 : o ≤ 1) {R : ℕ}
    (hR : (t : ℝ) * (R₁ + o) + 4 ≤ R) (hR' : (R : ℝ) ≤ t * (R₁ + o) + 5)
    (hΛ : ((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 100 ≤ sc.ω.Λ) (z : Fin k → w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X)
    (hz : ∀ v, w.v090508 ((z v).Y X) R₁ D₁ o) :
    ∃ r : w.A.M.F, IsRat w.d r (R₁ + o + 10) (((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 10) ∧
      dist r ((w482450 hν pt t R z).Y X) ≤ o + 10 / t ∧
      sc.ω.w953472 (1 / sc.T) fun P =>
        (Function.Injective fun v => ((ν v : ℤ) : w637941 P)) →
        ∀ s : w637941 P, (∀ v, s ≠ ((ν v : ℤ) : w637941 P)) → s * (pt.2 : w637941 P) = (pt.1 : w637941 P) →
        ∀ (y : Fin k → (w.A.res P).M.F) (z' : OnePoint (w637941 P) → (w.A.res P).M.F),
          (∀ v, z' (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) = t • y v) →
          dist (w.A.w420401 P r) (((k : ℝ≥0) * t)⁻¹ • w926984 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) z' (s : OnePoint (w637941 P))) ≤
            (∑ v, (dist (w.A.w420401 P ((z v).Y X)) (y v) + |(y v).v463997|)) / k + o + 10 / t := by
  classical
  generalize w357003 : (t : ℝ) * (R₁ + D₁ + 1) * sc.T = M at hΛ ⊢
  have hT := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < k := by linarith
  have w038255 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have w846707 : (0 : ℝ) < (t : ℝ) := by linarith
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w775088 : ∀ v, w920300.v477383.v542217 (z v) R₁ D₁ o := fun v => w228739 (z v) X hX (hz v)
  obtain ⟨w882505, hzI, hfin, w378312, hdist, -⟩ := w083436 hk hν ht (R₀ := R) w775088 hR X hX
  set w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => w004295 (ν v) with w101753
  have w557112 : ∀ v, (w858857 v).det = 1 := fun v => w734484 (ν v)
  have hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0 := w318072 hν
  set w508028 : ℕ := ⌈Hn⌉₊ with w124809
  have w220145 : Hn ≤ (w508028 : ℝ) := Nat.le_ceil Hn
  have w772771 : (w508028 : ℝ) ≤ Hn + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have w950792 : 1 ≤ w508028 := by exact_mod_cast (show (1 : ℝ) ≤ w508028 by linarith)
  have hH : ∀ v, v232916 (w858857 v) ≤ w508028 := by
    intro v
    have h1 : (ν v).natAbs ≤ w508028 := by
      have h2 : ((ν v).natAbs : ℝ) ≤ w508028 := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact (w198784 v).trans w220145
      exact_mod_cast h2
    unfold v232916
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> simp [w101753, w004295] <;> omega
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr w167635.1
  have hoff : ∀ v, w858857 v 0 0 * pt.1 + w858857 v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply w167635.2 v
    simp [w101753, w004295] at h
    linarith
  have w774704 : w357961.ht pt ≤ Real.log w508028 := by
    unfold w357961.ht
    have a1 : (pt.1.natAbs : ℝ) ≤ w508028 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact w989458.1.trans w220145
    have a2 : (pt.2.natAbs : ℝ) ≤ w508028 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact w989458.2.trans w220145
    have hmax : ((max pt.1.natAbs pt.2.natAbs : ℕ) : ℝ) ≤ w508028 := by
      push_cast; exact max_le a1 a2
    rcases Nat.eq_zero_or_pos (max pt.1.natAbs pt.2.natAbs) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast w950792)
    · exact Real.log_le_log (by exact_mod_cast h0) hmax
  have w733085 : (1 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := one_le_mul_of_one_le_of_one_le w038255 (by linarith)
  have w171548 : sc.T ≤ M := w357003 ▸ le_mul_of_one_le_left w404670.le w733085
  have hM1 : 100 ≤ M := hT.trans w171548
  have w603828 : (2 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 w038255) (show (0 : ℝ) ≤ R₁ + D₁ + 1 - 2 by linarith)]
  have w791868 : 2 * sc.T ≤ M := w357003 ▸ mul_le_mul_of_nonneg_right w603828 w404670.le
  have w247499 : M ≤ M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have w088852 : 100 ≤ M ^ 3 := hM1.trans w247499
  have hδ : 1 / M ^ 3 ≤ 1 / sc.T := one_div_le_one_div_of_le w404670 (w171548.trans w247499)
  have hδ₁ : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
  have w675788 : Real.log w508028 ≤ 1 + sc.T := by
    have h1 : Real.log w508028 ≤ Real.log (2 * Hn) :=
      Real.log_le_log (by exact_mod_cast w950792) (by linarith)
    have h2 : Real.log (2 * Hn) = Real.log 2 + Real.log Hn :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have w406896 : Real.log w508028 ≤ M ^ 3 := by linarith
  have w221876 : (0 : ℝ) ≤ R₁ + o := by linarith
  have w551013 : (R : ℝ) ≤ 6 * ((t : ℝ) * (R₁ + D₁ + 1)) := by
    have h1 : (t : ℝ) * (R₁ + o) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
      apply mul_le_mul_of_nonneg_left _ w846707.le; linarith
    linarith
  have w942730 : (k : ℝ) * R ≤ 6 * M := by
    calc (k : ℝ) * R ≤ sc.T * (6 * ((t : ℝ) * (R₁ + D₁ + 1))) :=
          mul_le_mul w602379 w551013 (Nat.cast_nonneg _) w404670.le
      _ = 6 * M := by rw [← w357003]; ring
  have hM2 : (6 : ℝ) ≤ M ^ 2 := by nlinarith [hM1]
  have hρ : (k : ℝ) * R ≤ M ^ 3 :=
    w942730.trans (by calc 6 * M ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right hM2 (by linarith)
      _ = M ^ 3 :=     by ring)
  have w881833 : ∑ v, w.d.D (w882505 v) ≤ M := by
    calc ∑ v, w.d.D (w882505 v) ≤ ∑ _v : Fin k, (t : ℝ) * D₁ := Finset.sum_le_sum fun v _ => w378312 v
      _ = k * ((t : ℝ) * D₁) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ sc.T * ((t : ℝ) * (R₁ + D₁ + 1)) := by
          apply mul_le_mul w602379 _ (by positivity) w404670.le
          apply mul_le_mul_of_nonneg_left _ w846707.le; linarith
      _ = M := by rw [← w357003]; ring
  have hB : ∑ v, w.d.D (w882505 v) ≤ M ^ 3 := w881833.trans w247499
  have w827815 : (M ^ 3) ^ 20 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hΛ
  obtain ⟨w549770, w736285, w192890, w184031, w892596⟩ :=
    w484110 w.w727006 sc.ω w088852 hδ hδ₁ w858857 w557112 hap hH hp hoff w950792 w406896 hzI hfin hρ hB w827815
  set w042989 := (w348812 w858857 w557112 hap w882505 R hzI).v892529 (v385319 pt) with hF0
  set c : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hc
  have w652731 : (c : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hc]; push_cast; ring
  have w666504 : (0 : ℝ) < (k : ℝ) * t := by positivity
  have hc1 : ((k : ℝ) * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le w578897 w038255)
  have w850081 : ∀ v, |(w882505 v).v463997| ≤ (t : ℝ) * o + 4 := by
    intro v
    have h1 := w560912.w869930 hm (w882505 v) (t • (z v).Y X)
    rw [w560912.w064075, (z v).mean X hX, mul_zero, sub_zero] at h1
    exact h1.trans (hdist v)
  have w575374 := IsRat.smul w.w727006 (IsRat.w219048 w.w727006 w549770 w736285) c
  refine ⟨c • w042989.w219048, w575374.mono ?_ ?_, ?_, ?_⟩
  ·
    have w118301 : |w042989.v463997| ≤ k * ((t : ℝ) * o + 4) := by
      rw [w192890]
      calc |∑ v, (w882505 v).v463997| ≤ ∑ v, |(w882505 v).v463997| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 4) := Finset.sum_le_sum fun v _ => w850081 v
        _ = k * ((t : ℝ) * o + 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [w652731]
    have hto : (t : ℝ) * o ≤ t := by simpa using mul_le_mul_of_nonneg_left w122121 w846707.le
    calc ((k : ℝ) * t)⁻¹ * (k * R + |w042989.v463997|) ≤ ((k : ℝ) * t)⁻¹ * (k * R + k * ((t : ℝ) * o + 4)) := by
          gcongr
      _ = (R + t * o + 4) / t := by field_simp; ring
      _ ≤ R₁ + o + 10 := by
          rw [div_le_iff₀ w846707]
          linarith
  ·
    have w157310 : (1 : ℝ) ≤ R := by
      have := mul_nonneg w846707.le w221876; linarith
    have w750551 : (t : ℝ) * (R₁ + D₁ + 1) ≤ M :=
      w357003 ▸ le_mul_of_one_le_right (by linarith) (by linarith)
    have w081190 : (0 : ℝ) < w508028 := by exact_mod_cast w950792
    have w958939 : (1 : ℝ) ≤ w508028 := by exact_mod_cast w950792
    have w341834 : Real.log (2 * w508028 * k * R) ≤ 9 * M := by
      rw [Real.log_mul (mul_pos (mul_pos two_pos w081190) w532320).ne' (ne_of_gt (by linarith)),
        Real.log_mul (mul_pos two_pos w081190).ne' w532320.ne', Real.log_mul (by norm_num) w081190.ne']
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h2 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos w532320
      have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have w721156 : 0 ≤ w357961.ht pt := Real.log_natCast_nonneg _
    have w262360 : 0 ≤ Real.log (2 * w508028 * k * R) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) w958939) w578897) w157310)
    have hsq : ((k : ℝ) * R) ^ 2 ≤ 36 * M ^ 2 := by
      calc ((k : ℝ) * R) ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (by positivity) w942730 2
        _ = 36 * M ^ 2 := by ring
    have w991063 : w357961.ht pt ≤ M := by linarith
    have e1 : ((k : ℝ) * R) ^ 2 * w357961.ht pt ≤ 36 * M ^ 3 := by
      calc ((k : ℝ) * R) ^ 2 * w357961.ht pt ≤ 36 * M ^ 2 * M := mul_le_mul hsq w991063 w721156 (by positivity)
        _ = 36 * M ^ 3 := by ring
    have e2 : 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * w508028 * k * R) ≤ 648000 * M ^ 3 := by
      calc 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * w508028 * k * R)
          = 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * w508028 * k * R)) := by ring
        _ ≤ 2000 * (36 * M ^ 2 * (9 * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq w341834 w262360 (by positivity)) (by norm_num)
        _ = 648000 * M ^ 3 := by ring
    have hbound : w.d.D w042989 ≤ 648037 * M ^ 3 := by linarith
    have w154388 : (10 : ℝ) ^ 6 ≤ M ^ 7 := by
      calc (10 : ℝ) ^ 6 ≤ 100 ^ 7 := by norm_num
        _ ≤ M ^ 7 := pow_le_pow_left₀ (by norm_num) hM1 7
    have hB0 : 0 ≤ 648037 * M ^ 3 := by positivity
    rw [w652731]
    calc ((k : ℝ) * t)⁻¹ * w.d.D w042989 ≤ ((k : ℝ) * t)⁻¹ * (648037 * M ^ 3) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ 1 * (648037 * M ^ 3) := mul_le_mul_of_nonneg_right hc1 hB0
      _ ≤ 10 ^ 6 * M ^ 3 := by linarith
      _ ≤ M ^ 7 * M ^ 3 := mul_le_mul_of_nonneg_right w154388 (by positivity)
      _ = M ^ 10 := by ring
  ·
    have w626213 : (w348812 w858857 w557112 hap w882505 R hzI).w932892 (v385319 pt) := w192740 w557112 hap hp hoff w882505 R hzI
    have w258694 : (w348812 w858857 w557112 hap w882505 R hzI).v565840.v892529 (v385319 pt) = w042989 := w904492.v999155.w775319 _ w626213
    have hd := w904492.w477901 (w348812 w858857 w557112 hap w882505 R hzI) (w143472 hν t R z X) rfl (v385319 pt) w626213.1
    rw [w258694] at hd
    have w833458 : ∀ v, dist (w882505 v) (w904492.w381057 R (t • (z v).Y X)) ≤ (t : ℝ) * o + 5 := by
      intro v
      rw [dist_comm]
      have w573381 : dist (t • (z v).Y X) (w882505 v) ≤ (t : ℝ) * o + 4 := by rw [dist_comm]; exact hdist v
      have := w199743 (w := w) (x := t • (z v).Y X) (w165265 (hzI v)) w573381
      linarith
    have hsum : ∑ v, dist ((w348812 w858857 w557112 hap w882505 R hzI).z v) ((w143472 hν t R z X).z v) ≤
        k * ((t : ℝ) * o + 5) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 5) := Finset.sum_le_sum fun v _ => w833458 v
        _ = k * ((t : ℝ) * o + 5) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := w560912.w473092 hm w042989 ((w143472 hν t R z X).v565840.v892529 (v385319 pt))
    show dist (c • w042989.w219048) (c • ((w143472 hν t R z X).v565840.v892529 (v385319 pt)).w219048) ≤ o + 10 / t
    rw [w903466.v039638, w652731]
    calc ((k : ℝ) * t)⁻¹ * dist w042989.w219048 ((w143472 hν t R z X).v565840.v892529 (v385319 pt)).w219048
        ≤ ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (hd.trans hsum)) (by positivity)
      _ = o + 5 / t := by field_simp
      _ ≤ o + 10 / t := by
          have : (5 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) w846707.le
          linarith
  ·
    refine v052466.w953472.mono sc.ω w892596 le_rfl ?_
    intro P _ hP w413384 s w378519 w657670 y z' hz'
    have w462963 : Function.Injective fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) :=
      fun a b h => w413384 (OnePoint.coe_injective h)
    have w908846 : ∀ v, w377981 (w858857 v) (w904492.v749107 (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) = 0 := by
      intro v
      show w377981 (w858857 v) (((ν v : ℤ) : w637941 P), 1) = 0
      simp [w377981, w101753, w004295]
    have hsr : (s : OnePoint (w637941 P)) ∉ Set.range fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) := by
      rintro ⟨v, w573381⟩
      exact w378519 v (OnePoint.coe_injective w573381).symm
    have w721173 : (w904492.v749107 (s : OnePoint (w637941 P))).1 * (pt.2 : w637941 P) =
        (w904492.v749107 (s : OnePoint (w637941 P))).2 * (pt.1 : w637941 P) := by
      show s * (pt.2 : w637941 P) = 1 * (pt.1 : w637941 P)
      rw [one_mul]; exact w657670
    have h := hP _ w462963 w908846 _ hsr w721173 z'
    simp only [hz'] at h
    have e1 : ∀ v, dist (w.A.w420401 P (w882505 v)) (t • y v) ≤
        ((t : ℝ) * o + 4) + t * dist (w.A.w420401 P ((z v).Y X)) (y v) := by
      intro v
      calc dist (w.A.w420401 P (w882505 v)) (t • y v)
          ≤ dist (w.A.w420401 P (w882505 v)) (w.A.w420401 P (t • (z v).Y X)) +
            dist (w.A.w420401 P (t • (z v).Y X)) (t • y v) := dist_triangle _ _ _
        _ ≤ ((t : ℝ) * o + 4) + t * dist (w.A.w420401 P ((z v).Y X)) (y v) := by
            gcongr
            · exact (w586893 P _ _).trans (hdist v)
            · rw [v746865.w817772, w903466.v039638]
    have e2 : |∑ v, (t • y v).v463997| ≤ t * ∑ v, |(y v).v463997| := by
      simp only [w560912.w064075]
      rw [← Finset.mul_sum, abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) t.2
    have w694113 : ∑ v, dist (w.A.w420401 P (w882505 v)) (t • y v) ≤
        k * ((t : ℝ) * o + 4) + t * ∑ v, dist (w.A.w420401 P ((z v).Y X)) (y v) := by
      calc _ ≤ ∑ v, (((t : ℝ) * o + 4) + t * dist (w.A.w420401 P ((z v).Y X)) (y v)) :=
            Finset.sum_le_sum fun v _ => e1 v
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    set w224615 := ∑ v, dist (w.A.w420401 P ((z v).Y X)) (y v)
    set w943200 := ∑ v, |(y v).v463997|
    have w630199 : (1 : ℝ) ≤ sc.T := by linarith
    have w036682 : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * w224615 + 1 / sc.T + t * w943200) ≤
        (w224615 + w943200) / k + o + 10 / t := by
      have w033666 : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * w224615 + 1 / sc.T + t * w943200) =
          o + 4 / t + (w224615 + w943200) / k + 1 / (k * t * sc.T) := by field_simp; ring
      have w574061 : (t : ℝ) ≤ k * t * sc.T := by
        calc (t : ℝ) = t * 1 := by ring
          _ ≤ t * (k * sc.T) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le w578897 w630199) w846707.le
          _ = k * t * sc.T := by ring
      have w727708 : 1 / ((k : ℝ) * t * sc.T) ≤ 1 / t := one_div_le_one_div_of_le w846707 w574061
      have w586233 : 4 / (t : ℝ) + 1 / t ≤ 10 / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) w846707.le
      rw [w033666]; linarith
    rw [v746865.w817772, w903466.v039638, w652731]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) w036682
    linarith [h, e2, w694113]

end w920300.w502244.w658928
