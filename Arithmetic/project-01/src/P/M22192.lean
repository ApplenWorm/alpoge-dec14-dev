import P.M17130
import P.M94213

set_option autoImplicit false
noncomputable section
namespace w810138.w292825
open Matrix Complex w810138.w047994
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open w810138.w527224

theorem w158689 (n : ℤ) : ex n = 1 := by
  rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem w714227 (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem w118667 (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem w922891 {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h.ne'
  rwa [ex, mul_one_div]
theorem w557412 {M : ℕ} (h : 0 < M) (s : ℤ) : ∃ k : ℕ, ex (1 / (8 * M ^ 2)) ^ k = ex (s / M) := by
  have p : 0 < 8 * M ^ 2 := by positivity
  have : NeZero (8 * M ^ 2) := ⟨p.ne'⟩
  have w064955 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨k, -, hk⟩ := (w922891 p).eq_pow_of_pow_eq_one (ξ := ex (s / M)) (by
    rw [w118667, ← w158689 (8 * M * s)]; congr 1; push_cast; field_simp)
  exact ⟨k, by rw [← hk]; push_cast; rfl⟩

theorem w919560 (t0 : w988198) {N : ℕ} (hN : 0 < N) (r : ℤ) {a b : w613553 g → ℤ} (h : ∀ i, 2 * N * r ∣ a i - b i) :
    ∃ s : ℤ, ∀ τ : w300491 g, (w456816 τ fun i => (a i : ℚ) / N) = ex ((r * s : ℤ) / N) * w456816 τ fun i => (b i : ℚ) / N := by
  choose m hm using h
  have w314287 : (N : ℚ) ≠ 0 := by positivity
  have w966260 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨∑ j, (b (.inl j) * m (.inr j) - b (.inr j) * m (.inl j) + 2 * N * r * m (.inl j) * m (.inr j)),
    fun τ => ?_⟩
  have e : (fun i => (a i : ℚ) / N) = fun i => (b i : ℚ) / N + ((2 * r * m i : ℤ) : ℚ) := by
    funext i
    have : (a i : ℚ) = b i + 2 * N * r * m i := by
      exact_mod_cast (by linarith [hm i] : a i = b i + 2 * N * r * m i)
    rw [this]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (b i : ℚ) / N) fun i => 2 * r * m i]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp
theorem w895295 (t0 : w988198) {N : ℕ} (hN : 0 < N) {a b : w613553 g → ℤ} (h : ∀ i, (2 * N * N : ℤ) ∣ a i - b i) (τ : w300491 g) :
    (w456816 τ fun i => (a i : ℚ) / N) = w456816 τ fun i => (b i : ℚ) / N := by
  obtain ⟨s, hs⟩ := w919560 t0 hN N h
  have w966260 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hs, show (((N * s : ℤ) : ℂ)) / N = s by push_cast; field_simp, w158689, one_mul]
theorem w907084 {K : ℕ} {A B : v460876 g ℤ} (h : w217070 K A B) (a : w613553 g → ℤ) (i : w613553 g) :
    (K : ℤ) ∣ (A *ᵥ a) i - (B *ᵥ a) i := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact Finset.dvd_sum (s := Finset.univ) fun j _ => (h i j).mul_right (a j)
theorem w151254 {K : ℕ} {A : v460876 g ℤ} (h : w217070 K A 1) (a : w613553 g → ℤ) (i : w613553 g) :
    (K : ℤ) ∣ a i - (A *ᵥ a) i := by
  have := w907084 (w828437 h) a i
  rwa [one_mulVec] at this
theorem w243383 (M : ℕ) (τ : w300491 g) (c : w529675 g M) : w814753 M τ c = w456816 τ fun i => (((c i : ℕ) : ℤ) : ℚ) / M := by
  simp [w814753]
theorem w514522 (l : ℕ) (τ : w300491 g) (a : v574918 g) : w259060 (2 * l) τ a = w456816 τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  unfold w259060; congr 1; funext i; push_cast; ring

theorem w779257 (t0 : w988198) {M : ℕ} (M0 : 0 < M) (c₀ : w529675 g M) {u : ℕ → v460876 g ℤ}
    (hu : w217070 (2 * M) (u (2 * M ^ 2)) 1) : ∃ k : ℕ, ∀ σ τ τ', w180751 σ τ τ' u → w814753 M τ c₀ ≠ 0 →
      w814753 M τ' c₀ ≠ 0 ∧ (w217070 (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ex (1 / (8 * M ^ 2)) ^ k = 1) ∧
      ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
        σ (v482476 l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * v482476 l c₀ τ' (u N *ᵥ a) := by
  obtain ⟨s, hs⟩ := w919560 t0 M0 1 (a := fun i => (c₀ i : ℕ)) (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ))
    fun i => by simpa using w151254 hu (fun i => (c₀ i : ℕ)) i
  obtain ⟨k, hk⟩ := w557412 M0 (1 * s)
  refine ⟨k, fun σ τ τ' m n0 => ?_⟩
  obtain ⟨κ, w269957, hκ⟩ := m.val
  have e1 := hκ M (2 * M ^ 2) (by positivity) dvd_rfl fun i => (c₀ i : ℕ)
  have e2 := hs τ'
  rw [← w243383] at e1 e2
  rw [← hk] at e2
  have z0 : ex (1 / (8 * M ^ 2)) ^ k ≠ 0 := pow_ne_zero _ (w714227 _)
  have n1 := right_ne_zero_of_mul (e1 ▸ (map_ne_zero σ).2 n0)
  refine ⟨e2 ▸ mul_ne_zero z0 n1, fun h => ?_, fun l N w314287 d a => ?_⟩
  · rw [w243383, w895295 t0 M0 (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ)) fun i => by
      have := w151254 h (fun i => (c₀ i : ℕ)) i
      push_cast at this
      rwa [mul_assoc, ← sq]] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [v482476, v482476, map_div₀, w514522, w514522, hκ (4 * l) N w314287 (by convert d using 1; ring), e1, e2]
    field_simp

theorem w257109 {K : ℕ} {A : v460876 g ℤ} (d : 4 ∣ K) (h : w217070 4 A 1) (h' : w217070 K A 1 ∨ w217070 K A (-1)) :
    w217070 K A 1 := by
  refine h'.elim id fun h' i j => ?_
  have a := h i i
  have b := w628060 d h' i i
  simp only [Matrix.sub_apply, Matrix.neg_apply, one_apply_eq] at a b
  omega

theorem w950836 (a2 : v011509) (h4 : w347176) (t0 : w988198) : w550012 := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, -⟩ c₀ γ hγ w905775
  have c2 := w257109 (lv.2.1.mul_left 2) w905775 (w614713 lv hγ)
  obtain ⟨k, hk⟩ := w779257 t0 lv.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨c2, k, fun τ hτ n0 => ?_⟩
  obtain ⟨n1, z, h⟩ := hk _ _ _ ((h4 g).2 γ τ hτ (.inl w905775)) n0
  obtain ⟨s, s0, hs⟩ := ((a2 g M 𝒯 lv).1 γ).1 hγ τ hτ
  refine ⟨n1, ?_, fun l w702372 => ?_⟩
  · funext c
    rw [v455516, v455516, hs]
    exact mul_div_mul_left _ _ s0
  · have h1 : ∀ a, v482476 l c₀ τ a = _ := h l _ (by positivity) dvd_rfl
    refine ⟨h1, fun c => funext fun a => ?_⟩
    rw [h1, z (w628060 ⟨16 * l ^ 2, by ring⟩ c), one_mul, v482476, v482476, w514522, w514522,
      w895295 t0 (by omega) fun i => Dvd.dvd.trans ⟨M ^ 2, by push_cast; ring⟩ (w151254 c a i)]

end w810138.w292825
