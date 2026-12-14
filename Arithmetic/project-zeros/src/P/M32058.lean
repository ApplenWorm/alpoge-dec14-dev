module

public import P.M02258
public import P.M93352
public import P.M89657
public import P.M78848
public import P.M97999
public import P.M64505

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865 w903466

variable {A : v746865} (d : v622112 A)

theorem w776567 {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + w894435 (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * w894435 (4 * R₀ + 3)) +
        3 * w894435 ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have w520164 : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast w520164
  have w844498 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have w640499 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have w966046 : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    have := w185867 (H := 1) (m := n) le_rfl (by linarith)
    simpa using this
  have m1 := w339620.w549371 (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have w066881 := w339620.w549371 (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have w894543 := w339620.w549371 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have w445726 : 0 ≤ Real.log (2 * (n : ℝ)) := le_trans w667311 hL
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have w087246 : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ 8 * (n : ℝ) ^ 2 * L := by
    have : (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) w445726
    linarith
  have w105579 : Real.log 2 * (R₁ * n) ≤ (n : ℝ) ^ 2 * L := by
    have : ((R₁ : ℝ) * n) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) w445726
    linarith
  have w358612 : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * w894435 (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have w575453 : 160 * (R₀ : ℝ) ^ 2 * X + 3 * w894435 (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at w066881; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX w966046 (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left w575453 (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have w862949 : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L / 4 := by
    have : (n : ℝ) ^ 2 * 4 ≤ n ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this w445726
    linarith
  push_cast at m1 w894543
  nlinarith

theorem w847137 {C : ℝ} (hC : 777 ≤ C) : d.w246758 C := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : w339620.v817492 a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have w181890 := h.w492462
  have w277029 := h.w763974
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have w350689 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_pos (div_pos (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast (show 0 < a by omega)))]
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    rw [one_mul]; exact_mod_cast (show a ≤ c by omega)
  have w333658 : w904492.w327685 (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have w495872 := w529903.w224457 d (hfin 0) w333658 hca
  have w463900 : Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) := by
    push_cast; rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  rw [w463900] at w495872
  have hb := h.v746011 d w495872
  have hab' := h.v834982 d (w744163 d (le_refl 200))
  have hg := w982506.w833699 h.v395425 d ν (show 2 * h.v395425.w492462 ≤ 2 * E.w492462 by rw [w277029, w181890]; omega)
  have hH : h.v395425.H = 1 := rfl
  have h3 : ∑ v, -d.w664959 ν (h.v395425.z v) = -(d.w664959 ν (E.z 0) + d.w664959 ν (E.z 1) + d.w664959 ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [hH, h3] at hg
  have hm := w776567 hR₀ hR₁ w181890
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have w074640 : 8 * (R₁ : ℝ) ^ 2 * Real.log c ≤ 9 * (R₁ : ℝ) ^ 2 * Real.log c := by
    have : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := by positivity
    linarith
  have hL : 0 ≤ (E.w492462 : ℝ) ^ 3 * Real.log (2 * E.w492462) := by
    apply mul_nonneg (by positivity)
    have : (2 * (E.w492462 : ℝ)) = ((2 * E.w492462 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  have w686387 := mul_le_mul_of_nonneg_right hC hL
  push_cast at hg
  nlinarith

end w883580.v602443
