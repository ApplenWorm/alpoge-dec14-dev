import P.M89898

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704
open scoped Classical

private theorem v578396 {V m e w123946 w344057 ty Y c w916632 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : w916632 ≤ A) (h1 : e * (V - w123946) ≤ w344057) (h2 : w344057 ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + w916632 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (w123946 + m * (m - 1) / 2 * c) + B + t := by
  have w747348 : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + w916632 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have w583709 : m * (m - 1) / 2 * (Y + c + w916632 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have w462446 := mul_le_mul_of_nonneg_left w583709 he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem w823173 : w228006 := by
  intro pl w097175 ch st left w312279 psum g d N₀ hg
  obtain ⟨w119390, w626069, w844735⟩ := w312279 d N₀
  choose w151962 w436837 w774704 using fun s => w097175.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), w151962 s := Finset.sum_nonneg fun s _ => w436837 s
  refine ⟨w119390 * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), w151962 s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨w123946, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨w123946 + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
  intro F K _ _ _ _ _ _ n C E _ _ _ X Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη hX w387345 hmo w495259
    hR w217862 hno
  obtain ⟨w934459, w985800⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ w387345
  obtain ⟨P⟩ := pl.w473136 F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, w852486⟩ := w844735 F K n C hd P Y s r g n₀ n₁ b u η _ e R w934459 hmo hgen hg h₀ h₁ hodd
    w387345.rat.2 w985800 fun l => (hR l).imp id fun ⟨ν, h, h'⟩ => ⟨ν, ch.w863747 F K n C X Y g ν l hX w934459.rat h, h'⟩
  obtain ⟨Z, w512847⟩ := w495259 _ ((((ch.form K X).2.2 Y).2.2 m).2.2 _ f w217862)
  obtain ⟨E', _, _, _, w004449, w459613⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans w004449)
  choose ι hι using fun a : F => (hFE.trans w004449) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, w500833⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T X Y s b f γ γ' hT w004449 w934459
    (fun j => w217862 ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have w055743 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := w387345.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := w387345.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have w547309 : 0 ≤ W := w055743.trans hW
  have x0 : 0 ≤ W + v341924 F + 1 := by positivity
  have x1 : 0 ≤ w119390 * (d * d + 1) * (W + v341924 F + 1) := by positivity
  have w838305 := mul_nonneg hS x0
  have w862646 : 0 ≤ (2 * g - 2) * N₀ * (W + v341924 F + 1) := by positivity
  have hh : w119390 * (finrank ℚ F * (finrank ℚ F * W) + ht b + v341924 F + 1) ≤ η + (w119390 * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), w151962 s + (2 * g - 2) * N₀) * (W + v341924 F + 1) := by
    have w223984 : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (v341924 F + 1) := by positivity
    have w501625 : w119390 * (finrank ℚ F * (finrank ℚ F * W) + ht b + v341924 F + 1) ≤ w119390 * ((d * d + 1) * (W + v341924 F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) w626069
    nlinarith
  have key := w512847 E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l w459613
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (w774704 s F hd b r u η hη w934459.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine v578396 hE (by exact_mod_cast hm) (w916632 := (2 * g - 2) * N₀) hη ?_ hlt key (w500833.trans (le_of_eq (by ring)))
    have : 0 ≤ w119390 * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' w687479).mapMatrix ((c ν w).map ι) = (algebraMap F w687479).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' w687479).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have w223984 : w151962 s ≤ ∑ s ∈ Finset.range (N₀ + 1), w151962 s :=
      Finset.single_le_sum (fun s _ => w436837 s) (Finset.mem_range.2 (by omega))
    have y2 : w151962 s * (ht b + v341924 F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), w151962 s) * (W + v341924 F + 1) :=
      mul_le_mul w223984 (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (w097175.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have w694113 : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := w852486 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.w427449 v)
    rw [hyf]
    simpa only [w839363, v481252, Matrix.map_apply, hι] using this

end w439130.w893729.v010040
