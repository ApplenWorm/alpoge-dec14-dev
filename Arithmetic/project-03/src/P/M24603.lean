import P.M57774
import P.M35996
import P.M05467

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype w595962 w277889
open scoped Nat

namespace w580204

variable {G : ℕ → ℕ}

theorem w614356 (h : w767388 G) {a : ℕ} (ha : 0 < a) : Lift G^[a] G^[a * 99] :=
  ⟨h.iterate ha, fun b => by rw [Function.iterate_mul]⟩

theorem w967015 {G' : ℕ → ℕ} (w513829 : v383889 1 G G') {m : ℕ} (hm : m ≤ 10 ^ 9) (b : ℕ) :
    G^[m] b ≤ G' b :=
  (w513829.1.w519721 (w513829.1.up (hm.trans (w513829.1.w001703 b)) (by norm_num))).trans (w513829.2 b)

theorem v119957 (h : w767388 G) {x b : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (h.w016201 i b)

theorem v005872 {M₁ : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {g n M : ℕ} (h₁ : 0 < M₁ g n) (hM : 0 < M)
    (hd : w037900 M₁ N g n ∣ M) : M₁ g n ∣ M ∧ 4 ∣ M ∧ w493923 g ≤ M ∧
      4 * (128 * 4 ^ g * (n + 1) * (g + 1)! * N g) ≤ M := by
  have hle := Nat.le_of_dvd hM hd
  unfold w037900 at hd hle
  refine ⟨(dvd_mul_right _ _).trans hd, ((dvd_mul_right 4 _).trans (dvd_mul_left _ _)).trans hd, ?_⟩
  have := Nat.le_mul_of_pos_left (4 * (w493923 g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g)) h₁
  generalize 128 * 4 ^ g * (n + 1) * (g + 1)! * N g = T at this hle ⊢
  generalize M₁ g n * (4 * (w493923 g + T)) = Z at this hle
  omega

end w580204

open w580204 in
theorem w152499 : w580204 := by
  intro w653367 w963781 w204204 w170526 w361248 M₁ N w158879 w932139
  refine ⟨fun g n hg => ⟨Nat.mul_pos (w158879 g n hg).1 (by unfold w493923; positivity),
    fun M hM hd => (w158879 g n hg).2 M hM ((dvd_mul_right _ _).trans hd)⟩, fun G G' w513829 => ?_⟩
  have h := w513829.1
  have L₀ : Lift G G^[99] := ⟨h, fun _ => le_rfl⟩
  have L₁ : Lift G^[99] G^[99 * 99] := w614356 h (by norm_num)
  have hF := w653367 G G^[99] L₀
  have hS := w361248 G G^[99] L₀
  refine ⟨fun g n hg => ⟨Nat.mul_pos (w158879 g n hg).1 (by unfold w493923; positivity), ?_⟩,
    fun g n hg => ⟨Nat.mul_pos (w158879 g n hg).1 (by unfold w493923; positivity), ?_⟩⟩
  · intro M hM hd τ hτ L _ _ i y hy s D w599326
    obtain ⟨-, h₄, w721173, -⟩ := v005872 (w158879 g n hg).1 hM hd
    rcases Nat.eq_zero_or_pos (D * (g + 1) + 2 * s) with hk | hk
    · have hs : s = 0 := by omega
      have hD : D = 0 := by
        have : D * (g + 1) = 0 := by omega
        simpa using this
      subst hs hD
      refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, 1, RingHom.ext fun _ => rfl,
        ⟨1, funext fun q => by simp [w205698]⟩, ?_⟩
      unfold w274347
      simp only [logHeight_one, Module.finrank_self, Nat.cast_one, div_one]
      exact add_nonneg (mul_nonneg (by positivity) (logHeight_nonneg y)) (by positivity)
    · obtain ⟨L', _, _, _, i', w, hi, hw, hh⟩ := w963781 G^[99] G^[99 * 99] L₁ hF g M (D * (g + 1) + 2 * s)
        (M ^ (g * D)) (G^[99] (g + M + s + D)) _ _ w721173 h₄ hk ((w170526 g M hM h₄).2 s D) ((hS g M hM).2 s D)
        τ hτ L i y hy
      refine ⟨L', _, _, _, i', w, hi, hw, hh.trans (add_le_add (le_of_eq (by push_cast; ring))
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))⟩
      have k₁ : D * (g + 1) + 2 * s ≤ G^[99] (g + n + M) :=
        h.up (h.v707039 (h.v904578 (v119957 h (by omega) 3)
          (h.v707039 (v119957 h (by omega) 2) (w439130.w276051.w991617.w574652 h (by norm_num) (by norm_num))))
          (h.v904578 (w439130.w276051.w991617.w574652 h (by norm_num) (by norm_num)) (v119957 h (by omega) 3)))
          (by norm_num)
      have k₂ : G^[99] (g + M + s + D) ≤ G^[99] (g + n + M) := h.w324033 le_rfl (by omega)
      have k₃ : g + M + (D * (g + 1) + 2 * s) + G^[99] (g + M + s + D) ≤ G^[101] (g + n + M) :=
        h.v707039 (h.up (h.v707039 (v119957 h (by omega) 99) k₁) (by norm_num)) (h.up k₂ (by norm_num))
      exact_mod_cast (h.w907279 (99 * 99) k₃).trans (w967015 w513829 (by norm_num) _)
  · intro M hM hd τ hτ L _ _ i y hy
    obtain ⟨-, h₄, w721173, hN⟩ := v005872 (w158879 g n hg).1 hM hd
    have w657095 := w932139 g M (by
      have : N g ≤ 128 * 4 ^ g * (n + 1) * (g + 1)! * N g :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega) h₄
    have w670458 : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hf : (0 : ℝ) < ((g + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hQ : ((128 * 4 ^ g * (n + 1) * (g + 1)! * N g : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast (by omega : 128 * 4 ^ g * (n + 1) * (g + 1)! * N g ≤ M).trans
          (Nat.le_self_pow two_ne_zero M)
      push_cast at hQ
      rw [lt_div_iff₀ (by positivity)]
      have e₁ : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) * (32 * ((g + 1)! : ℝ)) =
          128 * 4 ^ g * (n + 1 : ℝ) * ((g + 1)! : ℝ) * N g / M ^ 2 := by
        field_simp
        ring
      rw [e₁]
      calc _ ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hQ
        _ < Real.pi := by linarith [Real.pi_gt_three]
    obtain ⟨w713276, w800715⟩ := w204204 G^[99] G^[99 * 99] L₁ hF g M (g + 2) (M ^ g) (G^[99] (g + M)) _
      (w536392 M) w721173 h₄ (by omega) (w170526 g M hM h₄).1 (hS g M hM).1 n _ w657095 w670458 τ hτ
    intro D
    refine ⟨w713276, fun w hw => ?_⟩
    refine (le_of_eq (by push_cast; ring)).trans ((w800715 L i y w hy hw).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    have k₁ : g + 2 ≤ G^[99] (g + n + M) :=
      h.up (i := 1) ((by omega : g + 2 ≤ g + n + M + 2).trans (h.w188650 _)) (by norm_num)
    have k₂ : G^[99] (g + M) ≤ G^[99] (g + n + M) := h.w324033 le_rfl (by omega)
    have k₃ : g + M + (g + 2) + G^[99] (g + M) + n ≤ G^[102] (g + n + M) :=
      h.v707039 (h.v707039 (h.v707039 (v119957 h (by omega) 99) k₁) (h.up k₂ (by norm_num)))
        (v119957 h (by omega) 101)
    exact_mod_cast (h.w907279 (99 * 99) k₃).trans (w967015 w513829 (by norm_num) _)

end w439130.w611278.w960669
