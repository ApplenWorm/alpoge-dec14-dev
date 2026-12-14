module
public import P.M25131
public import P.M02695
public import P.M44989
public import P.M66627
public import P.M78089
public import P.M07785
public import P.M86677

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961
namespace w134746

def w517488 (Q : ℚ) (i j : ℕ) : ℚ := if j ≤ i then -(Q⁻¹) ^ (i - j + 1) else 0

def w972436 (Q : ℚ) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℚ := fun i j => w517488 Q i j

theorem w883637 {Q : ℚ} (hQ : Q ≠ 0) (e : ℕ) :
    w972436 Q e * w904492.w271316 (1 : ℚ) (-Q) e = 1 := by
  have hq : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ
  ext i k
  have hk : (k : ℕ) < e := k.isLt
  rw [Matrix.mul_apply]
  simp only [w972436, w904492.w271316]
  rw [Fin.sum_univ_eq_sum_range (fun j => w517488 Q i j *
    ((if j = (k : ℕ) + 1 then (1 : ℚ) else 0) + if j = (k : ℕ) then -Q else 0)) (e + 1)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), Matrix.one_apply]
  unfold w517488
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : ¬ ((k : ℕ) ≤ i) := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_neg a, if_neg b, if_neg c]
    ring
  · have c : i = k := Fin.ext h
    have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : (k : ℕ) ≤ i := by omega
    rw [if_neg a, if_pos b, if_pos c, show (i : ℕ) - k + 1 = 1 by omega]
    linear_combination hq
  · have a : (k : ℕ) + 1 ≤ i := by omega
    have b : (k : ℕ) ≤ i := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_pos a, if_pos b, if_neg c]
    obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) - (k + 1) + 1 = n + 1 := ⟨(i : ℕ) - (k + 1), rfl⟩
    rw [hn, show (i : ℕ) - k + 1 = n + 2 by omega]
    linear_combination (Q⁻¹) ^ (n + 1) * hq

theorem w696412 {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    |((w972436 (Q : ℚ) e i j : ℚ) : ℝ)| ≤ 1 / (Q : ℝ) := by
  have w669174 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w669174
  simp only [w972436, w517488]
  split_ifs
  · push_cast
    rw [abs_neg, abs_of_nonneg (pow_nonneg h0 _), one_div]
    exact pow_le_of_le_one h0 h1 (by omega)
  · simp only [Rat.cast_zero, abs_zero]
    positivity

theorem w356106 (d e : ℕ) (hd : 1 ≤ d) :
    2 * w894435 ((e + 1) * d + e * d) ≤ d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  unfold w894435
  have hc : (((e + 1) * d + e * d : ℕ) : ℝ) = ((e : ℝ) + 1) * d + e * d := by push_cast; ring
  rw [hc]
  have h1 : ((e : ℝ) + 1) * d + e * d ≤ 2 * ((e : ℝ) + 1) * d := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * (((e : ℝ) + 1) * d + e * d) := by nlinarith
  have w308160 : 0 ≤ Real.log (2 * (((e : ℝ) + 1) * d + e * d)) := Real.log_nonneg h2
  have hl : Real.log (2 * (((e : ℝ) + 1) * d + e * d)) ≤ Real.log (4 * d * ((e : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  calc 2 * ((((e : ℝ) + 1) * d + e * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d)))
      ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d))) := by gcongr
    _ ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (4 * d * ((e : ℝ) + 1))) := by gcongr
    _ = d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by ring

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w533150 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.v968609 S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.w445346 (S.map (w904492.w271316 (1 : L) (-(Q : L)) e)) ≤
      h.w445346 S - w322504.w553964 S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have w605187 : 1 ≤ Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast w605187
  have w307765 : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have w332728 : (0 : ℝ) < 1 / (Q : ℝ) := div_pos one_pos (by exact_mod_cast (show 0 < Q by omega))
  set m : Matrix (Fin (e + 1)) (Fin e) L := w904492.w271316 (1 : L) (-(Q : L)) e with hm
  have w710219 : m = (w904492.w271316 (1 : ℚ) (-(Q : ℚ)) e).map (algebraMap ℚ L) := by
    rw [w904492.w314081]; simp [hm]
  set w958869 : Matrix (Fin (e + 1)) (Fin e) (𝓞 L) := w904492.w271316 (1 : 𝓞 L) (-(Q : 𝓞 L)) e with w217731
  have w118301 : m = toF w958869 := by
    simp only [toF, w217731]; rw [w904492.w314081]; simp [hm]
  have w677183 : w958869 = (w904492.w271316 (1 : ℤ) (-(Q : ℤ)) e).map (Int.castRingHom (𝓞 L)) := by
    rw [w904492.w314081]; simp [w217731]
  obtain ⟨sZ, w862527⟩ := w668174.w143628 (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) e
  set w619142 := v675756 h.ω w958869 with w476979
  have hsplit : v675756 h.ω (sZ.map (Int.castRingHom (𝓞 L))) * w619142 = 1 := by
    rw [w476979, ← w919850, w677183, ← Matrix.map_mul, w862527, Matrix.map_one _ (map_zero _) (map_one _), w487452]
  set M := v675756 h.b m with hM
  have w406952 : M = w837720 ℚ w619142 := by rw [hM, w118301]; exact w671212 h.ω h.b h.b_eq w958869
  set T := v675756 h.b ((w972436 (Q : ℚ) e).map (algebraMap ℚ L)) with hT
  have w171548 : T * M = 1 := by
    rw [hT, hM, ← w919850, w710219, ← Matrix.map_mul, w883637 w307765,
      Matrix.map_one _ (map_zero _) (map_one _), w487452]
  have w536135 : w027489 T (1 / (Q : ℝ)) := by
    intro p q
    have w107972 : T p q = w972436 (Q : ℚ) e p.1 q.1 * Finsupp.single q.2 (1 : ℚ) p.2 := by
      rw [hT]
      show h.b.repr (algebraMap ℚ L (w972436 (Q : ℚ) e p.1 q.1) * h.b q.2) p.2 = _
      rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    have h1 := w696412 hQ e p.1 q.1
    have h2 : |((Finsupp.single q.2 (1 : ℚ) p.2 : ℚ) : ℝ)| ≤ 1 := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [w107972, Rat.cast_mul, abs_mul]
    calc _ ≤ (1 / (Q : ℝ)) * 1 := mul_le_mul h1 h2 (abs_nonneg _) w332728.le
      _ = _ := mul_one _
  have hw1 := h.w918207 S hS
  have w503105 : h.A.v968609 ((h.e (Fin e) S).map M) := v746865.w807091 M hw1
  have hS2 : h.e (Fin (e + 1)) (S.map m) = (h.e (Fin e) S).map M := h.e_map m S
  have hmul := h.deg.w912273 hw1 T M
  rw [w171548, v747052.Sub.w814341, inf_bot_eq, h.deg.w092019 hw1,
    h.deg.w384732 v746865.w870049 (v747052.Sub.v985778 M)] at hmul
  have w573381 : h.deg.w921249 (h.e (Fin e) S) M =
      h.deg.deg (h.e (Fin e) S) - h.deg.deg ((h.e (Fin e) S).map M) := by
    have w441061 : h.e (Fin e) S ⊓ v747052.Sub.v663963 M ⊥ = ⊥ := by
      refine eq_bot_iff.2 (inf_le_right.trans ?_)
      calc v747052.Sub.v663963 M (⊥ : h.A.M.Sub (Fin (e + 1) × h.D))
          ≤ v747052.Sub.v663963 M (v747052.Sub.v663963 T ⊥) := v747052.Sub.v698166 M bot_le
        _ = ⊥ := by rw [v747052.Sub.v915491, w171548, v747052.Sub.w814341]
    rw [w406952, h.deg.w830389 hw1]
    unfold v622112.w907786
    simp only [v746865.w373349, v746865.v569334]
    rw [← w406952, w441061, h.deg.w978364, w748890.w536047 hsplit]
    ring
  have hle := h.deg.w843038 w503105 w332728 w536135
  rw [v747052.Sub.v708928, w171548, v747052.Sub.v117787, h.w878645] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  have hb := w356106 (Fintype.card h.D) e w605187
  unfold Ext.w445346
  rw [hS2, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  have hfin : h.deg.deg ((h.e (Fin e) S).map M) =
      h.deg.deg (h.e (Fin e) S) + h.deg.w921249 ((h.e (Fin e) S).map M) T := by linarith
  rw [hfin]
  nlinarith [hle, hb]

end w134746
end w883580.Field
