module
public import P.M88359

@[expose] public section

noncomputable section
namespace w387988.w897473.w075433
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset

section Bounds
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem w764530 {N N' : ℕ} {x : F} {B B' : ℝ} (h : w326854 w N x B) (hN : N ≤ N')
    (hB : B ≤ B') (h0 : 0 ≤ B) : w326854 w N' x B' :=
  ⟨h.1.trans (mul_le_mul (by exact_mod_cast hN) hB h0 (Nat.cast_nonneg _)),
    fun hw => (h.2 hw).trans hB⟩

theorem w191723 {x : F} {B : ℝ} (h : w x ≤ B) : w326854 w 1 x B :=
  ⟨by simpa using h, fun _ => h⟩

theorem w957239 {N : ℕ} {x : F} {B : ℝ} (h : w x ≤ 1) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    w326854 w N x B :=
  w764530 w (w191723 w h) hN hB zero_le_one

theorem w923072 {N N' : ℕ} {x y : F} {B B' : ℝ} (hx : w326854 w N x B)
    (hy : w326854 w N' y B') : w326854 w (N * N') (x * y) (B * B') := by
  refine ⟨?_, fun hw => ?_⟩
  · rw [map_mul]
    calc w x * w y ≤ (N * B) * (N' * B') :=
          mul_le_mul hx.1 hy.1 (w.nonneg _) ((w.nonneg _).trans hx.1)
      _ = ((N * N' : ℕ) : ℝ) * (B * B') := by push_cast; ring
  · rw [map_mul]
    exact mul_le_mul (hx.2 hw) (hy.2 hw) (w.nonneg _) ((w.nonneg _).trans (hx.2 hw))

theorem w604073 {ι : Type} (s : Finset ι) {N : ℕ} (x : ι → F) {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ i ∈ s, w326854 w N (x i) B) : w326854 w (s.card * N) (∑ i ∈ s, x i) B := by
  refine ⟨?_, fun hw => ?_⟩
  · calc w (∑ i ∈ s, x i) ≤ ∑ i ∈ s, w (x i) := AbsoluteValue.sum_le w s x
      _ ≤ ∑ _i ∈ s, (N * B : ℝ) := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = ((s.card * N : ℕ) : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  · classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hw _ _).trans (sup_le ((h a (mem_insert_self a s)).2 hw)
        (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem w736526 {N : ℕ} {x ρ : F} {B B' : ℝ} (hρ : ρ ≠ 0) (h : w326854 w N (ρ * x) B')
    (hB : B' = w ρ * B) : w326854 w N x B := by
  have hp : 0 < w ρ := w.pos hρ
  subst hB
  obtain ⟨h1, h2⟩ := h
  rw [map_mul] at h1 h2
  refine ⟨?_, fun hw => ?_⟩
  · rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hp
  · exact le_of_mul_le_mul_left (h2 hw) hp

theorem w974567 (p : F[X]) {n : ℕ} {z : F} {ν : ℝ} (hn : p.natDegree ≤ n)
    (hp : ∀ j, w (p.coeff j) ≤ ν) (hz : w z ≤ 1) (hν : 0 ≤ ν) : w326854 w (n + 1) (p.eval z) ν := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have := w604073 w (Finset.range (n + 1)) (fun i => p.coeff i * z ^ i) hν fun i _ =>
    w191723 w (by
      rw [map_mul, map_pow]
      calc w (p.coeff i) * w z ^ i ≤ ν * 1 :=
            mul_le_mul (hp i) (pow_le_one₀ (w.nonneg _) hz) (by positivity) hν
        _ = ν := mul_one ν)
  simpa using this

theorem w865610 {N N₂ : ℕ} {x d u : F} {B B₂ : ℝ} (h : w326854 w N x (B * w d))
    (hu : w326854 w N₂ u B₂) (hu0 : u ≠ 0) (hB : 0 ≤ B) :
    w326854 w (N * N₂) x (B * B₂ * w (d / u)) := by
  have hd : w d = w (d / u) * w u := by rw [← map_mul, div_mul_cancel₀ d hu0]
  rw [hd] at h
  refine ⟨?_, fun hw => ?_⟩
  · calc w x ≤ N * (B * (w (d / u) * w u)) := h.1
      _ ≤ N * (B * (w (d / u) * (N₂ * B₂))) := by gcongr; exact hu.1
      _ = ((N * N₂ : ℕ) : ℝ) * (B * B₂ * w (d / u)) := by push_cast; ring
  · calc w x ≤ B * (w (d / u) * w u) := h.2 hw
      _ ≤ B * (w (d / u) * B₂) := by gcongr; exact hu.2 hw
      _ = B * B₂ * w (d / u) := by ring

theorem w574076 {x : F} (hw : IsNonarchimedean w) (hx : w x < 1) : w (x + 1) = 1 := by
  apply le_antisymm
  · exact (hw x 1).trans (sup_le hx.le (by simp))
  · by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have h1 : w ((x + 1) + -x) ≤ w (x + 1) ⊔ w (-x) := hw _ _
    rw [map_neg_eq_map, add_neg_cancel_comm, map_one] at h1
    exact absurd h1 (not_le.2 (sup_lt_iff.2 ⟨hlt, hx⟩))

theorem w723514 {m n G₃ : ℕ} {ι : Type} [Fintype ι] {z : F} {ν M : ℝ}
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → F) (v : ι → F) (hz : w z ≤ 1) (hν : 1 ≤ ν)
    (hc : ∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν)
    (he : ∀ l, w326854 w G₃ (e l) (ν ^ G₃)) (w573381 : ∀ i, w (v i) ≤ M) (hM : 0 ≤ M) :
    w326854 w ((m + 1) * (Fintype.card ι * ((n + 1) * G₃ * 1))) (∑ l, ∑ i, (c l i).eval z * e l * v i)
      (ν * ν ^ G₃ * M) := by
  have w221587 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ ν * ν ^ G₃ * M := by positivity
  have := w604073 w univ _ hB fun l _ => w604073 w univ _ hB fun i _ =>
    w923072 w (w923072 w (w974567 w (c l i) (hc l i).1 (hc l i).2 hz w221587) (he l))
      (w191723 w (w573381 i))
  simpa using this
end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def w484265 (O : v566686 F K) : Prop := ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = v080867 O f) ∧
  (∀ c : F, v080867 O (algebraMap F K c) = c) ∧ ∀ f, v080867 O f ≠ 0 → f⁻¹ ∈ O.1

variable {O : v566686 F K}

theorem w127389 (hO : w484265 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    v080867 O (f + g) = v080867 O f + v080867 O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem w289981 (hO : w484265 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    v080867 O (f * g) = v080867 O f * v080867 O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem w118507 (hO : w484265 O) (c : F) : v080867 O (algebraMap F K c) = c := by
  obtain ⟨-, -, h, -⟩ := hO
  exact h c

theorem w505549 (hO : w484265 O) : v080867 O 0 = 0 := by
  simpa using w118507 hO 0

theorem w958109 (hO : w484265 O) : v080867 O 1 = 1 := by
  simpa using w118507 hO 1

theorem w797314 (hO : w484265 O) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    v080867 O (f ^ n) = v080867 O f ^ n := by
  induction n with
  | zero => simpa using w958109 hO
  | succ n ih => rw [pow_succ, w289981 hO (pow_mem hf n) hf, ih, pow_succ]

theorem w963184 (hO : w484265 O) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ v080867 O (∑ i ∈ s, f i) = ∑ i ∈ s, v080867 O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w505549 hO
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (mem_insert_of_mem hi)
    have w741467 := hf a (mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem w741467 ih'.1, by rw [w127389 hO w741467 ih'.1, ih'.2]⟩

theorem w196657 (hO : w484265 O) {f : K} (hf : f ∈ O.1) (h : v080867 O f ≠ 0) :
    f⁻¹ ∈ O.1 ∧ v080867 O f⁻¹ = (v080867 O f)⁻¹ := by
  have hi : f⁻¹ ∈ O.1 := by
    obtain ⟨-, -, -, h'⟩ := hO
    exact h' f h
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact h (w505549 hO)
  refine ⟨hi, ?_⟩
  have := w289981 hO hf hi
  rw [mul_inv_cancel₀ w029106, w958109 hO] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem w927960 (hO : w484265 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1)
    (h : v080867 O g ≠ 0) : v080867 O (f / g) = v080867 O f / v080867 O g := by
  obtain ⟨hi, w573381⟩ := w196657 hO hg h
  rw [div_eq_mul_inv, w289981 hO hf hi, w573381, div_eq_mul_inv]

theorem w331018 (hO : w484265 O) {x : K} (hx : x ∈ O.1) (p : F[X]) :
    aeval x p ∈ O.1 ∧ v080867 O (aeval x p) = p.eval (v080867 O x) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using And.intro (O.2.1 a) (w118507 hO a)
  · rw [map_add, eval_add]
    exact ⟨add_mem hp.1 hq.1, by rw [w127389 hO hp.1 hq.1, hp.2, hq.2]⟩
  · have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp [pow_succ, mul_assoc]
    have e' : (C a * X ^ (n + 1)).eval (v080867 O x) =
        (C a * X ^ n).eval (v080867 O x) * v080867 O x := by
      simp [pow_succ, mul_assoc]
    rw [e, e']
    exact ⟨mul_mem h.1 hx, by rw [w289981 hO h.1 hx, h.2]⟩

theorem w191594 (hO : w484265 O) {ι : Type} [Fintype ι] {m : ℕ} {x : K} (hx : x ∈ O.1)
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → K) (v : ι → K) (he : ∀ l, e l ∈ O.1)
    (w573381 : ∀ i, v i ∈ O.1) :
    v080867 O (∑ l, ∑ i, aeval x (c l i) * e l * v i) =
      ∑ l, ∑ i, (c l i).eval (v080867 O x) * v080867 O (e l) * v080867 O (v i) := by
  have w220495 : ∀ l i, aeval x (c l i) * e l * v i ∈ O.1 ∧
      v080867 O (aeval x (c l i) * e l * v i) =
        (c l i).eval (v080867 O x) * v080867 O (e l) * v080867 O (v i) := by
    intro l i
    have h1 := w331018 hO hx (c l i)
    refine ⟨mul_mem (mul_mem h1.1 (he l)) (w573381 i), ?_⟩
    rw [w289981 hO (mul_mem h1.1 (he l)) (w573381 i), w289981 hO h1.1 (he l), h1.2]
  have w908846 : ∀ l, (∑ i, aeval x (c l i) * e l * v i) ∈ O.1 ∧
      v080867 O (∑ i, aeval x (c l i) * e l * v i) =
        ∑ i, (c l i).eval (v080867 O x) * v080867 O (e l) * v080867 O (v i) := by
    intro l
    obtain ⟨h1, h2⟩ := w963184 hO univ _ fun i _ => (w220495 l i).1
    exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun i _ => (w220495 l i).2⟩
  obtain ⟨-, h2⟩ := w963184 hO univ _ fun l _ => (w908846 l).1
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => (w908846 l).2
end Values

section w093809
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem w552000 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w941336 {x : F} {H : ℝ} (hx : x = 0 ∨ x = 1) (hH : 0 ≤ H) :
    ht x ≤ H := by
  rcases hx with rfl | rfl <;> simpa [ht, Height.logHeight₁_zero, Height.logHeight₁_one] using hH

theorem w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w539986, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w539986 i j).trans hH, fun j => (hBc j).trans hH, he⟩

theorem w947328 {t y : K} {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : v208099 F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hg]
  · apply w941336 _ hH
    rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · apply w941336 _ hH
    rw [coeff_one]
    split_ifs <;> simp

theorem w378783 {t y : K} {g : ℕ} {H : ℝ} (w846707 : t ≠ 0) {n : ℕ} (hn : n ≤ g)
    (hH : 0 ≤ H) : v208099 F t y g H (t ^ n)⁻¹ := by
  refine ⟨1, X ^ n, pow_ne_zero _ X_ne_zero, ⟨by simp, fun i => ?_⟩, by simpa using hn,
    fun i j => ?_, fun j => ?_, by simp [w846707]⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · apply w941336 _ hH
    rw [coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  · apply w941336 _ hH
    rw [coeff_X_pow]
    split_ifs <;> simp
end w093809

section Point
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w816044 (𝓑 : v354052 F K) {O : v566686 F K} (hO : w484265 O)
    (w : AbsoluteValue F ℝ) {ν : ℝ} (hν : 1 ≤ ν) {n G₃ : ℕ} {x r : K} (hx : x ∈ O.1)
    (hxw : w (v080867 O x) ≤ 1) (hr : r ∈ O.1) (hr0 : v080867 O r ≠ 0) (e : Fin (𝓑.m + 1) → K)
    (he : ∀ l, e l ∈ O.1 ∧ w326854 w G₃ (v080867 O (e l)) (ν ^ G₃)) (gen v : Option (Fin (𝓑.m + 1)) → K)
    (hgen : ∀ i, gen i ∈ O.1 ∧ 𝓑.D (gen i) ∈ O.1 ∧ w326854 w G₃ (v080867 O (gen i)) (ν ^ G₃))
    (w573381 : ∀ i, v i ∈ O.1 ∧ w (v080867 O (v i)) = w (v080867 O r) * w (v080867 O (𝓑.D (gen i))))
    (hpos : ∃ i, v080867 O (𝓑.D (gen i)) ≠ 0) (w713276 : ∀ i, 𝓑.D (gen i) ≠ 0 → v080867 O (gen i) ≠ 0)
    (w290170 : ∀ a, 𝓑.s a ∈ O.1) (w214008 : ∀ a b, 𝓑.v615937 a b ∈ O.1)
    (hs : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r * 𝓑.s a = ∑ l, ∑ i, aeval x (c l i) * e l * v i)
    (hW : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r ^ 3 * 𝓑.v615937 a b = ∑ l, ∑ i, aeval x (c l i) * e l * w849192 v i) :
    ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, w326854 w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1)) * G₃) (v080867 O (𝓑.s a))
        (ν ^ (1 + G₃ + G₃) * w (v080867 O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (v080867 O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (v080867 O (𝓑.s a)) ≤ w (v080867 O (𝓑.D u)) ∧
          w (v080867 O (𝓑.v615937 a b)) ≤ w (v080867 O (𝓑.D u)) ^ 3) := by
  classical
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image univ (fun i => w (v080867 O (𝓑.D (gen i)))) univ_nonempty
  obtain ⟨i₁, hi₁⟩ := hpos
  have hM : 0 < w (v080867 O (𝓑.D (gen i₀))) := lt_of_lt_of_le (w.pos hi₁) (hmax i₁ (mem_univ _))
  have hD0 : 𝓑.D (gen i₀) ≠ 0 := by
    intro h
    rw [h, w505549 hO, map_zero] at hM
    exact lt_irrefl _ hM
  have hg0 := w713276 i₀ hD0
  have hrw : 0 < w (v080867 O r) := w.pos hr0
  have w230514 : ∀ i, w (v080867 O (v i)) ≤ w (v080867 O r) * w (v080867 O (𝓑.D (gen i₀))) := fun i => by
    rw [(w573381 i).2]
    exact mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) hrw.le
  have w221587 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have w365541 : ∀ a, w326854 w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1))) (v080867 O (𝓑.s a))
      (ν * ν ^ G₃ * w (v080867 O (𝓑.D (gen i₀)))) := by
    intro a
    obtain ⟨c, hc, heq⟩ := hs a
    have h2 := w723514 w c (fun l => v080867 O (e l)) (fun i => v080867 O (v i)) hxw hν hc
      (fun l => (he l).2) w230514 (by positivity)
    rw [← w191594 hO hx c e v (fun l => (he l).1) (fun i => (w573381 i).1), ← heq,
      w289981 hO hr (w290170 a), Fintype.card_option, Fintype.card_fin] at h2
    exact w736526 w hr0 h2 (by ring)
  refine ⟨i₀, hD0, fun a => ?_, fun h1 hw => ?_⟩
  · have := w865610 w (w365541 a) (hgen i₀).2.2 hg0 (by positivity)
    rw [← w927960 hO (hgen i₀).2.1 (hgen i₀).1 hg0] at this
    have hp : ν ^ (1 + G₃ + G₃) = ν * ν ^ G₃ * ν ^ G₃ := by ring
    rw [hp]
    exact this
  · subst h1
    have w731111 : w (v080867 O (gen i₀)) ≤ 1 := by simpa using (hgen i₀).2.2.2 hw
    have w249287 : ∀ a, w (v080867 O (𝓑.s a)) ≤ w (v080867 O (𝓑.D (gen i₀))) := fun a => by
      simpa using (w365541 a).2 hw
    have hwr : ∀ a b, w (v080867 O (𝓑.v615937 a b)) ≤ w (v080867 O (𝓑.D (gen i₀))) ^ 3 := by
      intro a b
      obtain ⟨c, hc, heq⟩ := hW a b
      have hX : 0 ≤ w (v080867 O r) * w (v080867 O (𝓑.D (gen i₀))) := by positivity
      have w592256 : ∀ i, w849192 v i ∈ O.1 ∧
          w (v080867 O (w849192 v i)) ≤ (w (v080867 O r) * w (v080867 O (𝓑.D (gen i₀)))) ^ 3 := by
        intro i
        have w254759 := mul_mem (w573381 i.1).1 (w573381 i.2.1).1
        refine ⟨mul_mem w254759 (w573381 i.2.2).1, ?_⟩
        simp only [w849192]
        rw [w289981 hO w254759 (w573381 i.2.2).1, w289981 hO (w573381 i.1).1 (w573381 i.2.1).1, map_mul,
          map_mul, pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (w230514 _) (w230514 _) (w.nonneg _) hX) (w230514 _) (w.nonneg _)
          (mul_nonneg hX hX)
      have h2 := w723514 w c (fun l => v080867 O (e l))
        (fun i => v080867 O (w849192 v i)) hxw le_rfl hc (fun l => (he l).2)
        (fun i => (w592256 i).2) (by positivity)
      rw [← w191594 hO hx c e _ (fun l => (he l).1) (fun i => (w592256 i).1), ← heq,
        w289981 hO (pow_mem hr 3) (w214008 a b), w797314 hO hr] at h2
      exact (w736526 w (pow_ne_zero 3 hr0) h2 (B := w (v080867 O (𝓑.D (gen i₀))) ^ 3)
        (by rw [map_pow]; ring)).2 hw
    rcases eq_or_lt_of_le w731111 with h | h
    · exact ⟨gen i₀, .inl rfl, h, rfl, fun a b => ⟨w249287 a, hwr a b⟩⟩
    · have hD1 : 𝓑.D (gen i₀ + 1) = 𝓑.D (gen i₀) := by
        rw [map_add, Derivation.map_one_eq_zero, add_zero]
      refine ⟨gen i₀ + 1, .inr rfl, ?_, hD1, fun a b => ?_⟩
      · rw [w127389 hO (hgen i₀).1 (one_mem _), w958109 hO]
        exact w574076 w hw h
      · rw [hD1]
        exact ⟨w249287 a, hwr a b⟩
end Point

end w387988.w897473.w075433
