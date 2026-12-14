module

public import P.M09698
public import P.M83858
public import P.M63324
public import P.M55680
public import P.M80867
public import P.M22827

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w120621 : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, v599770 v * ∑ i : Fin m,
          w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              v996149 v (w934137 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (w625294 m : ℝ) * w868153 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : w131897 → w799124 (w141851 E) N, w369767 X → ∀ B : w036615, B.Is X →
      -w530770 ((w954675 (w := w) (w141851 E) N ϖ R).Y X) (w036615.v480196 w.A.tow058570 B) ≤
        5 * m * H X + 5 * κ * (w625294 m : ℝ) * w868153 +
          15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) + w648824.v670591 sc 5 := by
  obtain ⟨C, c, w764905⟩ := w740223.w387479
  refine ⟨C, c, ?_⟩
  intro w sc g w556666 ε Θ r κ m N _ ϖ i₀ kl w202795 hS E hreg hE R hR₁ hR₂ X hX B hB
  set w523663 := w036615.v480196 w.A.tow058570 B with hnB
  have w143865 : w523663.v463997 = 0 := w600648.w238166 (w := w) B
  have hϖ : (0 : ℝ) < ϖ := by
    rw [hS.w631386]
    exact mul_pos (by norm_num) (mul_pos g.w751549 (Real.exp_pos _))
  have w010919 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  set w476996 : Fin 3 → w889322 w (w799124 (w141851 E) N) := fun i =>
    w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 (w141851 E) N)) with w808970
  set w208391 := w530770 ((v477383.w482450 w999859 (1, 0) ϖ R w476996).Y X) w523663 with w328233
  have hA : ((3 : ℝ) * ϖ)⁻¹ * ∑ i, w530770 (w904492.w381057 R (ϖ • (w476996 i).Y X)) w523663 ≤ w208391 := by
    have h := w394860.w491640 w999859 w167635 w010919 R w476996 X w523663 w143865
    have e : ((Nat.succ 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [e] at h
    exact h
  have w403411 : w530770 ((w954675 (w := w) (w141851 E) N ϖ R).Y X) w523663 = 3 * w208391 := by
    have e : (w954675 (w := w) (w141851 E) N ϖ R).Y X = (3 : ℝ≥0) • (v477383.w482450 w999859 (1, 0) ϖ R w476996).Y X := rfl
    rw [e, w126598, w328233]
    norm_num
  have w833458 : ∀ i : Fin 3, (ϖ : ℝ) * ((w364621 (w071925 i) : ℝ) * w530770 ((v211162 (w := w) m (w071925 i)
      (w877402 (w141851 E) N)).Y X) w523663) - ϖ * (m + w648824.v670591 sc 5 / 3) ≤ w530770 (w904492.w381057 R (ϖ • (w476996 i).Y X)) w523663 := by
    intro i
    have h := w764905 w sc g w556666 ε Θ r κ m N ϖ i₀ kl w202795 hS E hE R hR₁ hR₂ X hX B hB i
    have e : w530770 ((w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 (w141851 E) N))).Y X) w523663 =
        (w364621 (w071925 i) : ℝ) * w530770 ((v211162 (w := w) m (w071925 i) (w877402 (w141851 E) N)).Y X) w523663 :=
      w126598 _ _ _
    rw [e] at h
    exact h
  have w431676 : ∀ (i : Fin 3) (v : Fin 3), w071925 i = v253188 v →
      w530770 ((v211162 (w := w) m (w071925 i) (w877402 (w141851 E) N)).Y X) w523663 =
        -∑ j : Fin m, w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
          fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
            v996149 v (w934137 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) := by
    intro i v hiv
    rw [w600648.w311396 (w071925 i) (w877402 (w141851 E) N) X hX B hB, Finset.sum_range, hiv]
    congr 1
    exact Finset.sum_congr rfl fun j _ => w848601.w654719 E X hX v j
  set S : Fin 3 → ℝ := fun v => ∑ j : Fin m, w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
      fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
        v996149 v (w934137 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) with w677583
  have w029106 := w431676 0 2 rfl
  have hf1 := w431676 1 1 rfl
  have hf2 := w431676 2 0 rfl
  have hc0 : ((w364621 (w071925 0) : ℝ≥0) : ℝ) = 4 := by simp [w364621, w071925]
  have hc1 : ((w364621 (w071925 1) : ℝ≥0) : ℝ) = 3 := by simp [w364621, w071925]
  have w009678 : ((w364621 (w071925 2) : ℝ≥0) : ℝ) = 3 := by simp [w364621, w071925]
  have w308160 := w833458 0
  have w239942 := w833458 1
  have w667311 := w833458 2
  rw [hc0, w029106] at w308160
  rw [hc1, hf1] at w239942
  rw [w009678, hf2] at w667311
  rw [Fin.sum_univ_three] at hA
  have w191378 : v599770 0 = 3 / 5 := by simp [v599770, A]; norm_num
  have w591131 : v599770 1 = 3 / 5 := by simp [v599770, A]; norm_num
  have w652389 : v599770 2 = 4 / 5 := by simp [v599770, A]; norm_num
  rw [Fin.sum_univ_three, w191378, w591131, w652389, ← w848601.w522640 E X hX] at hreg
  set Q : ℝ := 4 * S 2 + 3 * S 1 + 3 * S 0 with hQ
  have hsum : (ϖ : ℝ) * (-Q - (3 * m + w648824.v670591 sc 5)) ≤
      w530770 (w904492.w381057 R (ϖ • (w476996 0).Y X)) w523663 + w530770 (w904492.w381057 R (ϖ • (w476996 1).Y X)) w523663 +
        w530770 (w904492.w381057 R (ϖ • (w476996 2).Y X)) w523663 := by
    have e : (ϖ : ℝ) * (-Q - (3 * m + w648824.v670591 sc 5)) =
        ((ϖ : ℝ) * (4 * -S 2) - ϖ * (m + w648824.v670591 sc 5 / 3)) + ((ϖ : ℝ) * (3 * -S 1) - ϖ * (m + w648824.v670591 sc 5 / 3)) +
          ((ϖ : ℝ) * (3 * -S 0) - ϖ * (m + w648824.v670591 sc 5 / 3)) := by
      rw [hQ]; ring
    rw [e]
    linarith
  have hC : (-Q - (3 * m + w648824.v670591 sc 5)) / 3 ≤ w208391 := by
    have e : (-Q - (3 * m + w648824.v670591 sc 5)) / 3 = ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + w648824.v670591 sc 5))) := by
      field_simp
    rw [e]
    calc ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + w648824.v670591 sc 5)))
        ≤ ((3 : ℝ) * ϖ)⁻¹ * (w530770 (w904492.w381057 R (ϖ • (w476996 0).Y X)) w523663 + w530770 (w904492.w381057 R (ϖ • (w476996 1).Y X)) w523663 +
          w530770 (w904492.w381057 R (ϖ • (w476996 2).Y X)) w523663) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ w208391 := hA
  have hL : 0 ≤ Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) := by
    have h := Real.log_natCast_nonneg (4 * ((m + 1) * κ))
    push_cast at h ⊢
    exact h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (3 : ℝ) * m ≤ 10 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) := by nlinarith
  rw [w403411]
  linarith

end w920300.Filter
