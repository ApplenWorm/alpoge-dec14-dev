import Mathlib
import P.M23527
import P.M19961
import P.M88524
import P.M61465
import P.M81923

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w897250

open Metric w099071.A.w112753

theorem w930730 (Y η A : ℝ) (δ : ℕ) (hY : 2 ≤ Y) (w458178 : 0 < η) (w387727 : η ≤ 1 / 4) (hA : 4 ≤ A) :
    2 ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (Y / η) ∧
      Real.log (Y + 1) ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (A * (Y + 2) ^ (2 * δ) / η) ∧
      Real.log (A * (Y + 2) ^ (2 * δ) / η) ≤ (A + 2 * δ + 1) * Real.log (Y / η) := by
  have hi : 4 ≤ 1 / η := by rw [le_div_iff₀ w458178]; linarith
  have w978429 : Y / η = Y * (1 / η) := by ring
  have w376869 : 4 * Y ≤ Y / η := by rw [w978429]; nlinarith
  have hℓ : 2 ≤ Real.log (Y / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / η) ≤ Real.log (Y / η) :=
    Real.log_le_log (by positivity) (by rw [w978429]; nlinarith)
  have h3 : Real.log (Y + 1) ≤ Real.log (Y / η) := Real.log_le_log (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have w831488 : 1 ≤ A * (Y + 2) ^ (2 * δ) / η := by
    rw [le_div_iff₀ w458178]
    nlinarith
  refine ⟨hℓ, h1, h2, h3, Real.log_nonneg w831488, ?_⟩
  have hle : A * (Y + 2) ^ (2 * δ) / η ≤ A * (Y / η) ^ (2 * δ + 1) := by
    rw [pow_succ, div_eq_mul_one_div (A * _), mul_assoc]
    have : (Y + 2) ^ (2 * δ) ≤ (Y / η) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have : 1 / η ≤ Y / η := by rw [w978429]; nlinarith
    gcongr
  refine (Real.log_le_log (by linarith) hle).trans ?_
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  push_cast
  nlinarith


theorem w158559 {D C1 w789840 E ℓ w678882 Λ lL w369714 w070838 w065886 w684624 c2 w260135 w176945 w646443 G : ℝ} (hD : 0 ≤ D) (w043364 : 0 ≤ w678882)
    (w437587 : 0 ≤ Λ) (w398075 : Λ ≤ D * w678882 * ℓ) (w788689 : 2 ≤ ℓ) (w240611 : 0 ≤ C1 + 1) (w457988 : 0 ≤ lL)
    (w717807 : lL ≤ C1 * ℓ) (w009678 : c2 ≤ w260135) (w589096 : 0 ≤ c2) (hcz : w684624 = w065886) (w104329 : w065886 ≤ w789840)
    (w019127 : 0 ≤ w065886) (w344882 : w176945 ≤ w646443) (w293525 : 0 ≤ w176945) (hG : G ≤ E * w678882) (w736210 : 0 ≤ G)
    (w722820 : w369714 / w070838 + 2 ≤ 3 * ℓ) (w597482 : 0 ≤ w369714 / w070838 + 2) :
    (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ + c2 * ((lL / Real.pi + 2) * Λ) + w684624 * (4 * Λ) +
      w065886 * (w369714 / w070838 + 2) * w176945 * G ≤
      ((C1 + 1) * D + w260135 * (C1 + 1) * D + 2 * w789840 * D + 2 * w789840 * w646443 * E) * w678882 * ℓ ^ 2 := by
  have hπ := Real.pi_gt_three
  have w467081 : lL / Real.pi ≤ lL := div_le_self w457988 (by linarith)
  have w051662 : lL / (2 * Real.pi) ≤ lL := div_le_self w457988 (by linarith)
  have w612771 : 0 ≤ w789840 := w019127.trans w104329
  have w054985 : 0 ≤ D * w678882 := mul_nonneg hD w043364
  have w144644 : 0 ≤ (C1 + 1) * ℓ := mul_nonneg w240611 (by linarith)
  have hm : lL / Real.pi + 2 ≤ (C1 + 1) * ℓ := by nlinarith
  have t1 : (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ ≤ (C1 + 1) * D * w678882 * ℓ ^ 2 := by
    have hm1 : max (lL / (2 * Real.pi) - 0) 0 + 2 ≤ (C1 + 1) * ℓ := by
      rw [sub_zero, max_eq_left (div_nonneg w457988 (by positivity))]
      nlinarith
    calc _ ≤ ((C1 + 1) * ℓ) * (D * w678882 * ℓ) := mul_le_mul hm1 w398075 w437587 w144644
      _ = _ := by ring
  have t2 : c2 * ((lL / Real.pi + 2) * Λ) ≤ w260135 * (C1 + 1) * D * w678882 * ℓ ^ 2 := by
    have : (lL / Real.pi + 2) * Λ ≤ ((C1 + 1) * ℓ) * (D * w678882 * ℓ) := mul_le_mul hm w398075 w437587 w144644
    calc _ ≤ w260135 * (((C1 + 1) * ℓ) * (D * w678882 * ℓ)) :=
          mul_le_mul w009678 this (by positivity) (w589096.trans w009678)
      _ = _ := by ring
  have w823203 : w684624 * (4 * Λ) ≤ 2 * w789840 * D * w678882 * ℓ ^ 2 := by
    rw [hcz]
    have h4 : 4 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    have : 4 * Λ ≤ 2 * (D * w678882 * ℓ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 w054985
      nlinarith
    calc _ ≤ w789840 * (2 * (D * w678882 * ℓ ^ 2)) := mul_le_mul w104329 this (by positivity) w612771
      _ = _ := by ring
  have w748634 : w065886 * (w369714 / w070838 + 2) * w176945 * G ≤ 2 * w789840 * w646443 * E * w678882 * ℓ ^ 2 := by
    have w144314 : 3 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    calc _ ≤ w789840 * (2 * ℓ ^ 2) * w646443 * (E * w678882) := by
          refine mul_le_mul ?_ hG w736210 (mul_nonneg (mul_nonneg w612771 (by positivity)) (w293525.trans w344882))
          refine mul_le_mul ?_ w344882 w293525 (mul_nonneg w612771 (by positivity))
          exact mul_le_mul w104329 (w722820.trans w144314) w597482 w612771
      _ = _ := by ring
  have : ((C1 + 1) * D + w260135 * (C1 + 1) * D + 2 * w789840 * D + 2 * w789840 * w646443 * E) * w678882 * ℓ ^ 2 =
      (C1 + 1) * D * w678882 * ℓ ^ 2 + w260135 * (C1 + 1) * D * w678882 * ℓ ^ 2 + 2 * w789840 * D * w678882 * ℓ ^ 2 +
        2 * w789840 * w646443 * E * w678882 * ℓ ^ 2 := by ring
  linarith

end w099071.A.w897250

namespace w099071.A

open Metric w099071.A.w112753 w099071.A.w897250

set_option maxHeartbeats 400000 in
theorem w551846 (w911673 : w456837) (h7 : w791640) : w466414 := by
  intro N δ g m p hg
  classical
  obtain ⟨K, w825489, w364377, hT⟩ := w215183 N δ g hg
  obtain ⟨D, hD, w237077⟩ := w574011 w911673 h7 N δ g m p hg
  set A : ℝ := max 4 ((w825489 + K) * m * (δ + 1) * 2 ^ δ) with w948971
  have w848249 : 4 ≤ A := le_max_left _ _
  set C1 : ℝ := A + 2 * δ + 1 with w821773
  set w789840 : ℝ := 1 + p * m * (K + 1) * δ with w435328
  set E : ℝ := (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) ^ 2 with hE
  refine ⟨(C1 + 1) * D + p * (K + 1) ^ 2 * (C1 + 1) * D + 2 * w789840 * D + 2 * w789840 * (K + 1) ^ p * E, ?_⟩
  intro ι _ J _ c w r η Y hι w513829 hc w713276 hr0 hr1 w458178 w387727 hY
  set L : ℝ := A * (Y + 2) ^ (2 * δ) / η with w842274
  obtain ⟨w788689, w534855, w790300, w545543, w457988, w717807⟩ := w930730 Y η A δ hY w458178 w387727 w848249
  set ℓ := Real.log (Y / η) with w832117
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have w794970 : η * L = A * (Y + 2) ^ (2 * δ) := by rw [w842274]; field_simp
  have w229907 : 4 ≤ L := by
    have : 4 * η ≤ A * (Y + 2) ^ (2 * δ) := by nlinarith
    rw [w842274, le_div_iff₀ w458178]
    linarith
  have w313478 : (w825489 + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L := by
    rw [w794970]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hne' : ∀ a, ∃ α, w875187 K g (w a α) ≠ 0 := by
    intro a
    obtain ⟨α, u, hu, w713276⟩ := w713276 a
    exact ⟨α, (hT (w a α)).2 ⟨u, hu, by rwa [← hc a α u hu]⟩⟩
  have hH := w666999 w948246 g c w r η L w825489 Y m hr0 w458178.le w229907 w364377 (by linarith) w513829 w313478
    (fun a α => (hT (w a α)).1) hne' hc
  have w055743 : ∀ a l, 0 ≤ w188202 K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hinj : Function.Injective (w534867 K) := fun x y h => Fin.ext (by simpa [w534867] using h)
  have hA2 := fun a => w300230 (Fin (K + 1)) (w188202 K g w a) (w534867 K) L (w055743 a) hinj (by linarith)
  choose cs hcs using hA2
  have hfin : ∀ (T : Type) [Fintype T] (U : T → Set ℂ) (M : ℝ), (∀ t, w310941 c r η (U t) M) →
      w310941 c r η (⋃ t, U t) (Fintype.card T * M) := by
    intro T _ U M hU
    have := w755257 ι J c r η (Fintype.card T) (fun j => U ((Fintype.equivFin T).symm j))
      (fun _ => M) (fun j => hU _)
    refine w804660 c r η this ?_ (by simp)
    intro u hu
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin T t, by simpa using ht⟩
  have w673303 := w237077 ι J c w r η hι w513829 hc w713276 hr0 hr1 w458178 w387727
  set Λ := D * r⁻¹ ^ 2 * Real.log (1 / η) with hΛ
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 := w673303 0 (Real.log L / (2 * Real.pi))
  have h2 := hfin (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2))
    (fun x => R ∩ {u | (-cs x.1 x.2 - Real.log L) / (2 * Real.pi) ≤ u.im ∧
      u.im ≤ (-cs x.1 x.2 + Real.log L) / (2 * Real.pi)})
    ((Real.log L / Real.pi + 2) * Λ) (fun x => w804660 c r η (w673303 _ _) le_rfl (by
      apply le_of_eq
      congr 1
      rw [show (-cs x.1 x.2 + Real.log L) / (2 * Real.pi) - (-cs x.1 x.2 - Real.log L) / (2 * Real.pi)
        = Real.log L / Real.pi by field_simp; ring, max_eq_left (div_nonneg w457988 hπ.le)]))
  have h3 := hfin {z // z ∈ w048403 K g w}
    (fun z => R ∩ {u | (z : ℂ).im - 1 ≤ u.im ∧ u.im ≤ (z : ℂ).im + 1}) (4 * Λ)
    (fun z => w804660 c r η (w673303 _ _) le_rfl (by
      apply le_of_eq
      rw [show (z : ℂ).im + 1 - ((z : ℂ).im - 1) = 2 by ring]
      norm_num))
  have w264725 := w407454 c r η (w407454 c r η (w407454 c r η h1 h2) h3) hH
  refine w804660 c r η w264725 ?_ ?_
  ·
    rintro u ⟨hR, w388665⟩
    have w456290 : 1 ≤ u.im := hR.2.2
    by_cases hq : L * ‖w221971 u‖ ≤ 1
    · by_cases hg' : ∀ a, w767388 (w188202 K g w a) (w534867 K) L (-2 * Real.pi * u.im)
      · by_cases hz : ∀ z ∈ w048403 K g w, 1 ≤ ‖u - z‖
        · exact Or.inr ⟨hR, w388665, hq, hg', hz⟩
        · push Not at hz
          obtain ⟨z, w023101, w922698⟩ := hz
          refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨z, w023101⟩, hR, ?_⟩))
          have := Complex.abs_im_le_norm (u - z)
          rw [Complex.sub_im, abs_le] at this
          constructor <;> simp only <;> linarith
      · push Not at hg'
        obtain ⟨a, ha⟩ := hg'
        obtain ⟨j, hj⟩ := hcs a _ ha
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, j), hR, ?_⟩)))
        rw [abs_lt] at hj
        constructor
        · rw [div_le_iff₀ (by positivity)]; nlinarith
        · rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine Or.inl (Or.inl (Or.inl ⟨hR, by linarith, ?_⟩))
      push Not at hq
      rw [w682405] at hq
      have w463900 := Real.log_pos hq
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at w463900
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  ·
    have w043364 : 0 ≤ r⁻¹ ^ 2 := by positivity
    have w398075 : Λ ≤ D * r⁻¹ ^ 2 * ℓ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_left w790300 (by positivity)
    have w437587 : 0 ≤ Λ := by rw [hΛ]; positivity
    have w467081 : Real.log L / Real.pi ≤ Real.log L := div_le_self w457988 (by linarith [Real.pi_gt_three])
    have w051662 : Real.log L / (2 * Real.pi) ≤ Real.log L :=
      div_le_self w457988 (by linarith [Real.pi_gt_three])
    have w104329 : ((w048403 K g w).card : ℝ) ≤ w789840 := by
      have hn : (w048403 K g w).card ≤ 1 + p * m * (K + 1) * δ := by
        unfold w048403
        refine (Finset.card_insert_le _ _).trans ?_
        have hs : (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
            (w101355 K g w x.1 x.2.1 x.2.2).roots.toFinset).card ≤
            Fintype.card (Σ a, J a × Fin (K + 1)) * δ := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun x _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (w569494 _))).trans ?_
          simp
        have hc : Fintype.card (Σ a, J a × Fin (K + 1)) ≤ p * m * (K + 1) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_prod, Fintype.card_fin]
          calc ∑ a, Fintype.card (J a) * (K + 1) ≤ ∑ _a : ι, m * (K + 1) :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (w513829 a)
            _ = Fintype.card ι * (m * (K + 1)) := by simp
            _ ≤ p * (m * (K + 1)) := Nat.mul_le_mul_right _ hι
            _ = p * m * (K + 1) := by ring
        have := Nat.mul_le_mul_right δ hc
        omega
      rw [w435328]
      exact_mod_cast hn
    have w019127 : (0 : ℝ) ≤ (w048403 K g w).card := by positivity
    have w612771 : 0 ≤ w789840 := w019127.trans w104329
    have w009678 : (Fintype.card (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2)) : ℝ) ≤ p * (K + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (by positivity)
    have w344882 : ((K : ℝ) + 1) ^ Fintype.card ι ≤ ((K : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) hι
    have w139988 : (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2 ≤ E * r⁻¹ ^ 2 := by
      have hri : 4 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr0]; linarith
      have : 8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2 ≤ (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) * r⁻¹ := by
        rw [show 8 / (r * (1 / (2 * (δ : ℝ) + 2))) = 8 / (1 / (2 * (δ : ℝ) + 2)) * r⁻¹ by
          field_simp]
        linarith
      rw [hE, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) this 2
    have w203211 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have w722820 : Real.log (Y + 1) / Real.log 2 + 2 ≤ 3 * ℓ := by
      have w209487 : ℓ ≤ 2 * ℓ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left w203211 (show 0 ≤ 2 * ℓ by linarith)
        linarith
      have : Real.log (Y + 1) / Real.log 2 ≤ 2 * ℓ := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have w240611 : 0 ≤ C1 + 1 := by rw [w821773]; linarith [w848249, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]
    exact w158559 hD w043364 w437587 w398075 w788689 w240611 w457988 w717807 w009678 (by positivity) (by rw [Fintype.card_coe]) w104329
      w019127 w344882 (by positivity) w139988 (by positivity) w722820
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Y + 1 by linarith); positivity)

end w099071.A
