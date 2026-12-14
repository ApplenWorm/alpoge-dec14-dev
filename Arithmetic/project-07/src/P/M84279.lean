module
public import P.M54384
public import P.M83015
public import P.M18204
public import P.M54601
public import P.M80328

@[expose] public section

namespace w862880

private theorem w346459 {p : ℕ} [hpf : Fact p.Prime]
    (G : Matrix (Fin 2) (Fin 2) (ZMod p)) (hG : G.det = 1) (hG₀ : G 1 0 ≠ 0) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤ v655071 p G T := by
  classical
  have hp := hpf.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨w471743, hpL⟩ := w825463 hp2 hT hT₀
  have w420806 : 2 * p * (T / (2 * p)) ≤ T := Nat.mul_div_le T (2 * p)
  have w762939 : T < 2 * p * (T / (2 * p) + 1) := by
    have h1 := Nat.div_add_mod T (2 * p)
    have h2 := Nat.mod_lt T (show 0 < 2 * p by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  set L := T / (2 * p) with hL
  set P := (Finset.Ioc (L / 8) L).filter Nat.Prime with hP
  have w141082 : ∀ l ∈ P, l.Prime ∧ 2 * p < l ∧ L + 1 ≤ 8 * l ∧ l ≤ L := by
    intro l hl
    simp only [hP, Finset.mem_filter, Finset.mem_Ioc] at hl
    exact ⟨hl.2, by omega, by omega, hl.1.2⟩
  have w138394 : ∀ l ∈ P, (l : ZMod p) ≠ 0 := by
    intro l hl
    obtain ⟨w159769, w618899, -, -⟩ := w141082 l hl
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp w159769).1 hdvd
    omega
  have w860469 : ∀ l ∈ P, w810337 p (G 1 0) l * l ≤ T := by
    intro l hl
    obtain ⟨-, -, -, w717807⟩ := w141082 l hl
    have h1 : w810337 p (G 1 0) l * l ≤ 2 * p * l :=
      Nat.mul_le_mul_right _ (w577856 (G 1 0) l).le
    have h2 : 2 * p * l ≤ 2 * p * L := Nat.mul_le_mul_left _ w717807
    omega
  have w294159 : ∀ l ∈ P, T ≤ 17 * p * l := by
    intro l hl
    obtain ⟨-, -, w376869, -⟩ := w141082 l hl
    have h1 : 2 * p * (L + 1) ≤ 2 * p * (8 * l) := Nat.mul_le_mul_left _ w376869
    have h2 : 2 * p * (8 * l) ≤ 17 * p * l := by
      have e1 : 2 * p * (8 * l) = 16 * (p * l) := by ring
      have e2 : 17 * p * l = 17 * (p * l) := by ring
      omega
    omega
  have hs : ∀ c ∈ P.image (fun l => w810337 p (G 1 0) l * l),
      2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = G 1 0 := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨w159769, -, -, -⟩ := w141082 l hl
    refine ⟨?_, w860469 l hl, w694344 _ (w138394 l hl)⟩
    have h1 := w367722 p (G 1 0) l
    have h2 := w159769.two_le
    calc 2 ≤ 1 * 2 := by norm_num
      _ ≤ w810337 p (G 1  0) l * l := Nat.mul_le_mul (by omega) h2
  have w725415 := w605784 G hG (isUnit_iff_ne_zero.2 hG₀) _ hs
  rw [Finset.sum_image fun l hl l' hl' h => w382969 (G 1 0)
    ⟨(w141082 l hl).1, (w141082 l hl).2.1.le⟩ ⟨(w141082 l' hl').1, (w141082 l' hl').2.1.le⟩ h] at w725415
  have hper : ∀ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) ≤
      w775424 p (w810337 p (G 1 0) l * l) (G 0 0) (G 1 1) := by
    intro l hl
    obtain ⟨w159769, w618899, -, -⟩ := w141082 l hl
    exact w269996 hp w159769 w618899 hG₀ (w860469 l hl)
      (w361800 hp2 hT hT₀ (w294159 l hl)) _ _
  have hk : (0 : ℝ) < 3 * p * (Nat.log 2 p + 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  calc (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2)
      ≤ (L : ℝ) ^ 2 / (64 * Real.log L) / (3 * p * (Nat.log 2 p + 2)) :=
        w393726 hp2 hT hT₀
    _ ≤ (∑ l ∈ P, (l : ℝ)) / (3 * p * (Nat.log 2 p + 2)) := by
        gcongr
        exact Nat.w494327 w471743
    _ = ∑ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) := Finset.sum_div _ _ _
    _ ≤ ∑ l ∈ P, (w775424 p (w810337 p (G 1 0) l * l) (G 0 0) (G 1 1) : ℝ) :=
        Finset.sum_le_sum hper
    _ ≤ v655071 p G T := by exact_mod_cast w725415

theorem w574760 {p : ℕ} [Fact p.Prime] (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      v655071 p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T := by
  have w557112 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.det_coe
  by_cases h : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · rw [← w260289]
    refine w346459 _ ?_ ?_ hT hT₀
    · rw [Matrix.det_mul, w557112, Matrix.det_fin_two_of]
      ring
    · have h2 := w557112
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at h2
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, h,
        zero_mul, mul_one, zero_add]
      exact right_ne_zero_of_mul (h2 ▸ one_ne_zero)
  · exact w346459 _ w557112 h hT hT₀

end w862880
