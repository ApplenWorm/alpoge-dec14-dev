module
public import P.M03397

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section w991617
variable {F : Type} [Field F] [NumberField F]

private theorem w051990 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w472959 : ht (0 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, zero_div]

private theorem w645985 (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private def w964854 (N : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ j, ht (p.coeff j) ≤ N * (1 + H)

private theorem w413499 {N : ℕ} {H : ℝ} (hH : 0 ≤ H) : w964854 N H (0 : F[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_zero, w472959]
  positivity

private theorem w308559 {N : ℕ} {H : ℝ} {p : F[X]} (hp : w964854 N H p) :
    w964854 N H (-p) := by
  refine ⟨by rw [natDegree_neg]; exact hp.1, fun j => ?_⟩
  rw [coeff_neg, w645985]
  exact hp.2 j

private theorem w323363 {p : F[X]} {a k : ℕ} {h : ℝ} (hh : 0 ≤ h) (hd : p.natDegree ≤ a)
    (hc : ∀ j, ht (p.coeff j) ≤ h) :
    (X ^ k * p).natDegree ≤ k + a ∧ ∀ j, ht ((X ^ k * p).coeff j) ≤ h := by
  refine ⟨(natDegree_mul_le).trans (by have := natDegree_X_pow_le (R := F) k; omega), fun j => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hc _
  · rw [w472959]; exact hh

end w991617

private theorem w976837 {G : ℕ → ℕ} (w482950 : w648276) (hG : w767388 G) (g : ℕ) :
    (g + 2) ^ 50 ≤ G^[3] g := by
  obtain ⟨hlt, -, -, -, w682047, -⟩ := w482950 G hG
  have h2 : G^[2] g = G (G g) := by simp [Function.iterate_succ_apply']
  have w048693 : 2 ≤ G g := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hA : g + 2 ≤ G^[2] g := by
    rw [h2]; have := hlt g; have := hlt (G g); omega
  have hB : 50 ≤ G^[2] g := by
    rw [h2]
    have h1 := hG.2 (G g)
    have : 4 ^ 4 ≤ (G g + 2) ^ (G g + 2) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact ((w682047 2 g (g + 2) 50 hA hB).2.2.1)


private theorem w335388 {F : Type} [Field F] [NumberField F] (hMul : w950902)
    {g M : ℕ}
    (hM : (g + 2) ^ 50 ≤ M) {H : ℝ} (hH : 0 ≤ H) {p p' : F[X]} (hpd : p.natDegree ≤ (g + 2) ^ 12)
    (hph : ∀ j, ht (p.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H))
    (w279919 : p'.natDegree ≤ g + (g + 2) ^ 12)
    (w278364 : ∀ j, ht (p'.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H)) : w964854 M H (p * p') := by
  obtain ⟨B, w332491⟩ : ∃ B, B = (g + 2) ^ 12 := ⟨_, rfl⟩
  rw [← w332491] at hpd hph w279919 w278364
  have hgB : g + 2 ≤ B := w332491 ▸ Nat.le_self_pow (by norm_num) _
  have w547086 : 27 * B ^ 3 ≤ M := by
    have w502008 : (g + 2) ^ 50 = B ^ 3 * (g + 2) ^ 14 := by rw [w332491, ← pow_mul, ← pow_add]
    have w428469 : 27 ≤ (g + 2) ^ 14 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 14)
    calc 27 * B ^ 3 ≤ (g + 2) ^ 14 * B ^ 3 := Nat.mul_le_mul_right _ w428469
      _ = (g + 2) ^ 50 := by rw [w502008, mul_comm]
      _ ≤ M := hM
  refine ⟨(natDegree_mul_le).trans ?_, fun j => ?_⟩
  · have : 3 * B ≤ 27 * B ^ 3 := by
      have hB1 : 1 ≤ B := by omega
      have : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
      omega
    omega
  · have w689696 : (0 : ℝ) ≤ (B : ℝ) * (1 + H) := by positivity
    refine (hMul F p p' B (g + B) _ _ w689696 w689696 hpd w279919 hph w278364 j).trans ?_
    have w376570 : ((g : ℝ) + 2) ≤ B := by exact_mod_cast hgB
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hM' : (27 : ℝ) * (B : ℝ) ^ 3 ≤ M := by exact_mod_cast w547086
    have e1 : ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^     2 ≤ 9 * (B : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have e2 : 1 + (B : ℝ) * (1 + H) + (B : ℝ) * (1    + H) ≤ 3 * B * (1 + H) := by nlinarith
    calc ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^ 2 * (1   + (B : ℝ) * (1 + H) + (B : ℝ) * (1 + H))
        ≤ (9 * (B : ℝ) ^ 2) * (3 * B * (1 + H)) :=    by
          apply mul_le_mul e1 e2 (by positivity) (by  positivity)
      _ = (27 * (B : ℝ) ^ 3) * (1 + H) := by ring
      _ ≤ M * (1 + H) := by apply mul_le_mul_of_nonneg_right hM' (by linarith)

section Span
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w791617 (𝓑 : v354052 F K) {M : ℕ} {H : ℝ} {f : K} (c : Fin (𝓑.m + 1) → F[X])
    (hc : ∀ l, w964854 M H (c l)) (hf : f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) :
    𝓑.w158538 M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

private theorem w983824 (𝓑 : v354052 F K) {M : ℕ} {H : ℝ} {f : K}
    (c : Fin (𝓑.m + 1) → F[X]) (hc : ∀ l, w964854 M H (c l))
    (hf : f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.w520522 M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

end Span

theorem w264146 : w818930 := by
  intro hL hT w437969 hMul w003563 w858547 w926984 w482950 G hG F K _ _ _ _ 𝓑 P y g H hS
  have w065240 := w003563 hL w437969
  have w241891 := w858547 hT w437969
  have hH : 0 ≤ H := le_trans (by
    unfold v319926
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w051990 _) hS.height_le
  have hm : 𝓑.m ≤ g := by
    have h1 := hS.model.natDegree_eq
    have h2 := Module.finrank_eq_card_basis 𝓑.ω
    have h3 := hS.degree.1
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨w087246, c1, w094685, w610954, w907183, hc1, w057771⟩ := w065240 F K 𝓑 g H hH hm hS.w119525 hS.table
  obtain ⟨w105579, c2, w423175, w977204, w243955, w009678, w925554⟩ := w241891 F K 𝓑 g H hH hm hS.w119525 hS.table
  obtain ⟨w457693, e, ht', w399353, hd', hD', w111750, w927229⟩ := w926984 F K 𝓑
  have hm' : w457693.m ≤ g := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega
  have w836134 : ∀ l, w457693.d l ≤ g := fun l => (hd' l).symm ▸ hS.w119525 _
  have w219331 : ∀ l l' a j, ht ((w457693.table l l' a).coeff j) ≤ H := by
    intro l l' a j
    obtain ⟨j', hj'⟩ := w927229 l l' a j
    rw [hj']
    exact hS.table _ _ _ _
  obtain ⟨r1, d1, hr1, w552486, w321123, w110546, w571398⟩ := w065240 F K w457693 g H hH hm' w836134 w219331
  obtain ⟨r2, d2, w367731, w677725, w525351, w469865, w927542⟩ := w241891 F K w457693 g H hH hm' w836134 w219331
  simp only [w219004] at w610954 w907183 hc1 w977204 w243955 w009678 w552486 w321123 w110546 w677725 w525351 w469865
  have hM := w976837 w482950 hG g
  have w689696 : (0 : ℝ) ≤ (((g + 2) ^ 12 : ℕ) : ℝ) * (1 + H) := by positivity
  have w846707 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have Q : w964854 (G^[3] g) H (w087246 * w105579) := w335388 hMul hM hH w610954 w907183 (by omega) w243955
  have R : w964854 (G^[3] g) H (r1 * r2) := w335388 hMul hM hH w552486 w321123 (by omega) w525351
  refine ⟨w087246 * w105579, r1 * r2, mul_ne_zero w094685 w423175, mul_ne_zero hr1 w367731, Q.1, R.1,
    fun j => ⟨Q.2 j, R.2 j⟩, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      refine ⟨w791617 𝓑 (fun l => if l = 0 then w087246 * w105579 else 0)
        (fun l => by split_ifs; exacts [Q, w413499 hH]) ?_,
        w983824 𝓑 (fun l => if l = 0 then r1 * r2 else 0)
        (fun l => by split_ifs; exacts [R, w413499 hH]) ?_⟩
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [v354052.w792852, 𝓑.w692732]
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [v354052.w135738, 𝓑.w692732, 𝓑.d_zero]
    | some l =>
      refine ⟨w791617 𝓑 (fun b => w105579 * c1 l b)
        (fun b => w335388 hMul hM hH w977204 w243955 (by have := (hc1 l b).1; omega)
          (hc1 l b).2) ?_,
        w983824 𝓑 (fun a => -(r2 * d1 (e.symm l) (e.symm a)))
        (fun a => w308559 (w335388 hMul hM hH w677725 w525351
          (by have := (w110546 (e.symm l) (e.symm a)).1; omega) (w110546 _ _).2)) ?_⟩
      · change aeval 𝓑.t (w087246 * w105579) * 𝓑.D (𝓑.ω l) = _
        rw [map_mul, mul_comm (aeval 𝓑.t w087246), mul_assoc, w057771 l, Finset.mul_sum]
        simp only [map_mul, mul_assoc]
      · have w472615 : w457693.ω (e.symm l) = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by rw [w399353, e.apply_symm_apply]
        have key : 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = -w457693.D (w457693.ω (e.symm l)) := by
          rw [hD', w472615, neg_neg]
        change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t       ^ 𝓑.d l)) = _
        rw [key, ← ht', map_mul, mul_neg, mul_comm (aeval w457693.t r1), mul_assoc, w571398 (e.symm l),
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← e.sum_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [e.symm_apply_apply, w399353 b]
        simp only [map_neg, map_mul]
        ring
  · intro a
    obtain ⟨l, j⟩ := a
    have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
    have w940972 : (j : ℕ) ≤ g := by have := hS.w119525 l; omega
    have w105152 : 𝓑.d l - ((j : ℕ) + 2) ≤ g := by have := hS.w119525 l; omega
    refine ⟨w791617 𝓑 (fun b => w087246 * (X ^ (j : ℕ) * c2 l b))
      (fun b => w335388 hMul hM hH w610954 w907183
        (by have := (w323363 (k := (j : ℕ)) w689696 (w009678 l b).1 (w009678 l b).2).1; omega)
        (w323363 w689696 (w009678 l b).1 (w009678 l b).2).2) ?_,
      w983824 𝓑 (fun a => r1 * (X ^ (𝓑.d l - ((j : ℕ) + 2)) * d2 (e.symm l) (e.symm a)))
      (fun a => w335388 hMul hM hH w552486 w321123
        (by
          have := (w323363 (k := 𝓑.d l - ((j : ℕ) + 2)) w689696 (w469865 (e.symm l) (e.symm a)).1
            (w469865 _ _).2).1
          omega)
        (w323363 w689696 (w469865 _ _).1 (w469865 _ _).2).2) ?_⟩
    · change aeval 𝓑.t (w087246 * w105579) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) = _
      rw [show aeval 𝓑.t (w087246 * w105579) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          aeval 𝓑.t w087246 * 𝓑.t ^ (j : ℕ) * (aeval 𝓑.t w105579 * 𝓑.dual l) by rw [map_mul]; ring,
        w925554 l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_pow, aeval_X]
      ring
    · have w703458 : w457693.dual (e.symm l) = 𝓑.t ^ 𝓑.d l * 𝓑.dual l := by
        rw [w111750, e.apply_symm_apply]
      have key : 𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          w457693.t ^ (𝓑.d l - ((j : ℕ) + 2)) * w457693.dual (e.symm l) := by
        obtain ⟨k, hk⟩ : ∃ k, 𝓑.d l = (j : ℕ) + 2 + k := ⟨_, (Nat.add_sub_of_le hj).symm⟩
        rw [w703458, ht', show 𝓑.d l - ((j : ℕ) + 2) = k by omega,
          show 𝓑.t ^ 𝓑.d l = 𝓑.t ^ ((j : ℕ) + 2 + k) by rw [← hk], pow_add, inv_pow, pow_add]
        field_simp
      change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l)) = _
      rw [key, ← ht', show aeval w457693.t (r1 * r2) *
            (w457693.t ^ (𝓑.d l - ((j : ℕ) + 2)) * w457693.dual (e.symm l)) =
          aeval w457693.t r1 * w457693.t ^ (𝓑.d l - ((j : ℕ) + 2)) *
            (aeval w457693.t r2 * w457693.dual (e.symm l)) by rw [map_mul]; ring,
        w927542 (e.symm l), Finset.mul_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e.symm_apply_apply, w399353 b]
      simp only [map_mul, map_pow, aeval_X]
      ring

end w387988.w897473
