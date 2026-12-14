import P.M64043
import P.M90715
import P.M71038

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

theorem w432204.w280352 : ∃ s : w432204 g M, s.v223920 ∧ s.w581994 = w899672 M := by
  let s : w432204 g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h : s.w581994 = w899672 M := by
    funext P r
    simp [w432204.w581994, s]
  have k (P) : s.w891620 P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, w971137.v122109, fun r => by simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem w432204.w904714 (r s : w432204 g M) :
    ∃ u : w432204 g M, ∀ P Q R, r.w891620 P Q → s.w891620 Q R → u.w891620 P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.w088344.comp r.w088344, s.w152155.comp r.w152155,
    fun x => by rw [mul_pow, r.w033751, s.w033751, one_mul], fun χ h => s.w537560 _ (r.w537560 χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', w090228, w761428, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero w090228 c0, mul_ne_zero w761428 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, w432204.w581994, h', w432204.w581994, w432204.w581994, Sum.map_map, Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem w432204.v223920.w904714 {r s : w432204 g M} (hr : r.v223920) (hs : s.v223920) :
    ∃ u : w432204 g M, u.v223920 ∧ ∀ P Q R, r.w891620 P Q → s.w891620 Q R → u.w891620 P R := by
  obtain ⟨u, hu⟩ := r.w904714 s
  refine ⟨u, ⟨fun X hX => ?_, fun Z w512847 => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, w512847, e'⟩ := hs.1 Y hY
    exact ⟨Z, w512847, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z w512847
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem w510370 {K : ℕ} (h : w652623 K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, w090440 P (fun i => n i / M) ≤ w090440 P fun i => l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | w090440 P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * w090440 P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i, b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [w090440, mul_add] at h2
    have w911673 : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at w911673
      exact w911673.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : w090440 P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by simp [w090440, w463381]
  obtain ⟨n, hn, min⟩ := Set.exists_min_image _ (fun n : Fin g → ℤ => w090440 P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : w090440 P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem w599383 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : V (Fin g)) (x : Fin g → ℝ) :
    w090440 (Ω, z + w443008 Ω a) x = w090440 (Ω, z) (x + a.1) - w090440 (Ω, z) a.1 := by
  have e (i) : (w443008 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← w892125]; simp [w443008, w040329]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [w090440, w463381, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib, mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem v354052.w811406 (h : v354052 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, w757441 M (Ω, w) ∧ z = w + w443008 Ω (v422919 M l) := by
  obtain ⟨n, hn⟩ := w510370 (P := (Ω, z)) h.v834982 hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ w040329 x) i).re
  refine ⟨(-n, fun i => M * m i), z + w443008 Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l => ?_⟩, ?_⟩
  · have : ((z + w443008 Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ w040329 x) i).re - m i := by
      simp [w443008, w040329]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [w599383 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : v422919 M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [v422919, w502884, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.w499241.w867373
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem w660104 (hM : M ≠ 0) (h₂ : Even M) (h : w421579 Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen v155653 Ω W) (z : Fin g → ℂ) :
    ∃ (s : w432204 g M) (w : Fin g → ℂ), s.v223920 ∧ s.w891620 (Ω, z) (W, w) := by
  have w020667 {Z : Matrix (Fin g) (Fin g) ℂ} (k : w421579 Z) (w) : ∃ a, w443008 Z a = w := by
    obtain ⟨E, hE⟩ := k.w867373
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := w432204.w280352 (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, w971137.v122109, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.w862070
    obtain ⟨s, hs⟩ := T.w660104 hM h₂
    have k (Z) (w512847 : w421579 Z) (a) : s.w891620 (Z, w443008 Z a) (f Z, w443008 (f Z) (T.map a)) :=
      (hf Z w512847).2.2.elim fun κ => hs _ _ κ a w512847 (hf Z w512847).1
    have mod : s.v223920 := by
      constructor
      · rintro ⟨Z, v⟩ w512847
        obtain ⟨a, rfl⟩ := w020667 (Z := Z) w512847 v
        exact ⟨_, (hf Z w512847).1, k Z w512847 a⟩
      · rintro ⟨Z, v⟩ w512847
        obtain ⟨a, rfl⟩ := w020667 (Z := Z) w512847 v
        obtain ⟨Y, hY, rfl⟩ := (hf Z w512847).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.w904714 mod
    obtain ⟨a, rfl⟩ := w020667 (w923339 c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (w923339 c h) a)⟩

theorem w811406 (hM : M ≠ 0) (h₂ : Even M) (h : w421579 P.1) :
    ∃ (s : w432204 g M) (Q : w312489 g), s.v223920 ∧ w757441 M Q ∧ s.w891620 P Q := by
  obtain ⟨W, hW, c⟩ := w453894 h
  obtain ⟨r, v, r₁, r₂⟩ := w660104 hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.w811406 hM v
  obtain ⟨s, hs⟩ := w428862 (g := g) hM l
  have mod : s.v223920 := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - w443008 X.1 (v422919 M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + w443008 X.1 (v422919 M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - w443008 X.1 (v422919 M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.w904714 mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.w499241)⟩

end w595962
