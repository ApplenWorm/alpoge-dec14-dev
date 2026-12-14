module

public import P.M41197
public import P.M03709
public import P.M81980
public import P.M78389
public import P.M91487
public import P.M79883
public import P.M71475
public import P.M44530
public import P.M97057
public import P.M47164
public import P.M43192
public import P.M74540

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem v753035 (hH : w416668) (hR : w327258) : w603929 := by
  obtain ⟨w694429, w800729⟩ := w442816
  obtain ⟨C1, c1, h1⟩ := w275414
  obtain ⟨w790561, w905775, h4⟩ := w442416 hH hR
  obtain ⟨w998768, w383179, h5⟩ := w152640 hH
  obtain ⟨w570065, w548892, h7⟩ := w838651 hH
  obtain ⟨w915899, cn, hn⟩ := w842074
  obtain ⟨Cb, hb⟩ := w417269
  obtain ⟨w153377, w729349, hq⟩ := w856023 hH (w383179 + w548892)
  refine ⟨w694429 + C1 + w790561 + w998768 + w570065 + w915899 + Cb + w153377 + 1, c1 + w905775 + w383179 + w548892 + cn + w729349, ?_⟩
  generalize w517777 : w694429 + C1 + w790561 + w998768 + w570065 + w915899 + Cb + w153377 + 1 = C
  generalize w839225 : c1 + w905775 + w383179 + w548892 + cn + w729349 = c
  intro w sc g w080981 w619423 hΛ w282965 ε Θ r κ hε w243605 hη hκ hrn w156941 w263410 w886349 w612687 w285456 w641282 w731313 ϖ i₀ kl w202795
    w794563 w789783 hϖ w407437 w171090 N w595136 hN w105442 m hm1 w670618
  have hE : w579524 c sc g := ⟨w080981, w619423, hΛ, w282965⟩
  have hS : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 :=
    ⟨hε, w243605, hη, hκ, hrn, hm1, w670618, w156941, w263410, w886349, w612687, w285456, w641282, w731313, w794563, w789783, hϖ, w407437, w171090, hN,
      w105442⟩
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w169478 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have w394628 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast w670618) w156941
  obtain ⟨E, w701250, hinj, w148147, w526254, w674938, w594416, hreg⟩ :=
    w800729 C (by omega) Θ κ m N w169478 hm1 w285456 w641282 w263410 w394628 w105442
  refine ⟨w141851 E, w701250, hinj, w526254, fun R hR1 w043364 => ?_⟩
  have w384496 : ∀ {a : ℕ}, a ≤ C → (ϖ : ℝ) * Θ ^ a ≤ R := fun ha => le_trans (w739493 ϖ w650868 ha) hR1
  have w574061 : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by simp
  have w122819 := h4 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) E hreg
    w148147 hinj _ w526254 w594416 R (w384496 (by omega)) w043364
  rw [w574061] at w122819
  refine ⟨w122819.1, ?_⟩
  intro N₁ w832989 hN₁ hN₁' w922695 ζ hζ
  obtain ⟨Q, w307765, w146387, w376242, ⟨J⟩⟩ := hq w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795
    (hS.mono (by omega) (by omega)) w922695 _ w674938 w594416
  have w390316 : (0 : ℝ) ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
  have w916210 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ w383179 ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (w938305 sc w390316 (by omega)) w146387
  have w795270 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ w548892 ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (w938305 sc w390316 (by omega)) w146387
  have hQl : ∀ i : Fin (m + 1), Real.log ((fun _ : Fin (m + 1) => Q) i : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    fun _ => w376242
  have d1 := h1 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega))
    (w141851 E) hinj _ w526254 w594416 R (w384496 (by omega)) w043364 N₁ hN₁
  obtain ⟨-, d3, d2⟩ := h5 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795
    (hS.mono (by omega) (by omega)) (w141851 E) hinj _ w526254 w594416 (fun _ => Q) w916210 hQl J
  have w376859 := d2 N₁ hN₁ (le_trans (w106515 sc hε (by omega) (by omega)) hN₁') w922695 ζ hζ
  have w331617 := h7 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega))
    (w141851 E) hinj _ w526254 w594416 w390316 (fun _ => Q) w795270 hQl J w922695 R (w384496 (by omega)) w043364
  obtain ⟨w948946, w247376⟩ := hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795
    (hS.mono (by omega) (by omega)) (w141851 E) hinj _ w526254 w594416 R (w384496 (by omega)) w043364
  have w925458 := w345579 sc 5
  have w282388 := d1
  have w320423 := Le.v558824 w376859 w925458
  have w484735 := d3.trans w925458
  have hsup := w960670 (w137588 (𝓔 := w141851 E) (N₁ := N₁)) (w204465 (w := w) (w141851 E) N ϖ R)
    (w518276 (N := N) (Q := fun _ => Q) (w141851 E) fun α => (J α).tow223076.tow889322) (w889322.v361912 fun α => (ζ α).tow889322)
    (5 * m : ℝ≥0)
    (w009972 := 5 * κ * (w625294 m : ℝ) * ε + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
      2 * w648824.v670591 sc 6) w282388 w320423 w484735 (fun X hX => by
      have a := w122819.2 X hX
      have b := w331617 X hX
      ring_nf at a b w925458 ⊢
      linarith)
  have w482615 := hb C (by omega) ε r κ m ((5 * m : ℝ≥0) : ℝ) (w648824.v670591 sc 6)
    (v477383.w117493 (w204465 (w := w) (w141851 E) N ϖ R)) hε w243605 hκ hm1 w670618 (by norm_num) (w354834 sc 6)
    (w909758 sc 6) w948946 (by rw [mul_comm]; exact w247376)
  exact ⟨hsup.1, fun A X w611673 => (hsup.2 A X w611673).trans w482615⟩

theorem filter' (hH : w416668) : w603929 :=
  v753035 hH (w147195 hH)

end w920300.Filter
