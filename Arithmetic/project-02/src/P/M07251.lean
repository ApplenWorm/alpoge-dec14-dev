module
public import P.M30286
public import P.M03232
public import P.M24525
public import P.M84485
public import P.M26877

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain w351061
open w439130.V.w618655

namespace w439130.w250134

variable {G : ℕ → ℕ} {i b g d : ℕ} {X : w194980 g d}

theorem w194980.v377743.w025880 (hG : w767388 G) (hg : g ≤ G^[i] b) (hd : d ≤ G^[i] b) {B : ℝ}
    (hB : 0 ≤ B) (h : X.v377743 B) : ∃ e, X.v162710 ((G^[i + 20] b : ℕ) * (B + X.size)) e := by
  obtain ⟨Λ, Λ', N, N', n', f, lam, f', w952561, hf, hf', hloc, hΛ, hN, hmul, w605702, w078144⟩ := h
  have w434411 := w604270 hB hf hf' hΛ hN hmul w605702 w078144
  obtain ⟨N₀, hN₀, w398897, hidx⟩ := hf.index
  obtain ⟨P, hP, w477261, w853819⟩ := w946549 hG X.finrank_eq hd hf.mem hN₀ hidx
  set L : ℕ := G^[i + 10] b with hL
  set T : ℕ := G^[i + 15] b with hT
  have hm : 8 * g - 8 ≤ L := hG.up (w462098 hG hg) (by omega)
  have hn : 7 * (g - 1) ≤ L :=
    hG.up (hG.v904578 (hG.v764192 (i := i) (by norm_num)) (hG.up (hG.v796781 hg) (by omega))) (by omega)
  have w004267 : 9 ≤ L := hG.up (hG.v764192 (i := i) (by norm_num)) (by omega)
  have hC : T * (8 * L) ≤ G^[i + 20] b :=
    hG.up (hG.v904578 (le_refl T) (hG.up (hG.v904578 (hG.v764192 (i := i + 8) (by norm_num)) (le_refl L))
      (by omega))) (by omega)
  have w050874 : (T : ℝ) * (8 * L) ≤ (G^[i + 20] b : ℕ) := by exact_mod_cast hC
  have w670618 : ((8 * g - 8 : ℕ) : ℝ) ≤ L := by exact_mod_cast hm
  have w575563 : (9 : ℝ) ≤ L := by exact_mod_cast w004267
  have hsize : 1 ≤ X.size := w964611 _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := w839491 _
  have w463900 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact w398897
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have w262360 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set B₁ := (2 * m + 8) * B + L * (B + X.size)
  have w628064 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have w016421 : ∀ j a, ht (P j a) ≤ B₁ := fun j a =>
    (hP j a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) w262360])
  have he := w839453.w702655 (i := i + 10) hG (w434411.mono w628064) hm hn (by positivity) w016421
  refine ⟨fun j => ∑ a, P j a • f a, ⟨⟨w853819.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ 8 * L * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg w262360 hB, mul_nonneg w262360 (by linarith : (0 : ℝ) ≤ X.size)]
    have w404670 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    show (T : ℝ) * (B₁ + 1) ≤ _
    calc (T : ℝ) * (B₁ + 1) ≤ T * (8 * L * (B + X.size)) := mul_le_mul_of_nonneg_left h1 w404670
      _ = T * (8 * L) * (B + X.size) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right w050874 (by linarith)
  · obtain ⟨hle, w503237⟩ := hloc l hl
    exact w020327 w477261 hle (fun c hc h hh => (X.place l hl).w042818 hc hh) w503237

theorem w346185.w025880 (hG : w767388 G) (h : w346185 G) (hg₂ : 2 ≤ g) (hg : g ≤ G^[i] b)
    (hd : d ≤ G^[i] b) (hX : X.w848576 (w256659 g)) (he : ∃ J e, X.v162710 J e) :
    ∃ e, X.v162710 ((G^[i + 30] b : ℕ) * X.size) e := by
  obtain ⟨J, e, w757178⟩ := he
  set C₀ : ℕ := G^[i + 20] b with hC₀
  set b' : ℕ := G^[i + 23] b with hb'
  have w735394 : 1 ≤ C₀ := hG.up (hG.v207317 (i := i)) (by omega)
  have hm : 4 * C₀ ≤ b' := hG.up (hG.v904578 (hG.v764192 (i := i + 19) (by norm_num)) (hG.up le_rfl (by omega)))
    (by omega)
  have w125360 : G b' = G^[i + 24] b := (Function.iterate_succ_apply' G (i + 23) b).symm
  have w739300 : 4 * C₀ ≤ G^[i + 24] b := hm.trans (hG.w324033 (by omega) le_rfl)
  have hgb : g ≤ b' := hG.up hg (by omega)
  have hdb : d ≤ b' := hG.up hd (by omega)
  have hsize : 1 ≤ X.size := w964611 _
  have w735590 : (1 : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast (hG.up (hG.v207317 (i := i)) (by omega) :
    1 ≤ G^[i + 24] b)
  have w285666 : ((4 * C₀ : ℕ) : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast w739300
  have w150770 : (1 : ℝ) ≤ C₀ := by exact_mod_cast w735394
  obtain ⟨J', hJ', e', w681963⟩ := w026200 (P := fun J => ∃ e, X.v162710 J e)
    (B := (G^[i + 24] b : ℕ) * X.size) (by positivity) ⟨J, e, w757178⟩ fun J ⟨e, he⟩ w513829 => by
      have w531709 : (G b' : ℝ) * X.size ≤ J := by rw [w125360]; exact w513829
      have w766263 := h g d (4 * C₀) b' hg₂ (by omega) hgb hdb hm X hX J e he w531709
      have h4 : (4 * C₀ : ℝ) * X.size ≤ J := by
        push_cast at w285666
        nlinarith
      have w632629 : 0 ≤ J := le_trans (by positivity) h4
      obtain ⟨e', w681963⟩ := w194980.v377743.w025880 hG hg hd (by positivity) w766263
      refine ⟨e', w681963.mono ?_⟩
      have hq : (C₀ : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ)) = J / 4 := by
        push_cast
        field_simp
      calc ((G^[i + 20] b : ℕ) : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ) + X.size)
          = J / 4 + C₀ * X.size := by rw [← hC₀, mul_add, hq]
        _ ≤ J / 2 := by linarith
  refine ⟨e', w681963.mono (hJ'.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  exact_mod_cast hG.w324033 (by omega) le_rfl

end w439130.w250134
