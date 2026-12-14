import P.M94682

noncomputable section

namespace w439130.w618655.w506110

open Module w848704 w893729 w824234
open scoped Classical

def w083519 {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (i j u : ℕ) : k :=
  if u % 2 = 0 then v036057 r x u / x (2 * i) else v189870 1 (v036057 r x) (u / 2) / v189870 1 x j

def w588642 {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (m n N : ℕ) (f : k) : Prop :=
  ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * v189870 1 x j = 0 ∨
    v692232 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * v189870 1 x j ^ n)) (w083519 r x i j)

theorem v373408 {k : Type} [Field k] {r : ℕ} {x : ℕ → k} {m n N : ℕ} :
    v010796 r x m n N ↔ ∃ f ≠ (0 : k), w588642 r x m n N f := Iff.rfl

section
variable {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {r : ℕ} {x : ℕ → k} {x' : ℕ → k'}

theorem w637770 (h : ∀ u < 2 * r, x' u = σ (x u)) (u : ℕ) : v036057 r x' u = σ (v036057 r x u) := by
  unfold v036057
  split_ifs with hu
  · exact h u hu
  · simp

theorem w516067 (h : ∀ u < 2 * r, x' u = σ (x u)) {j : ℕ} (hj : j ≤ 2 * r) : v189870 1 x' j = σ (v189870 1 x j) := by
  cases j with
  | zero => exact (map_one σ).symm
  | succ j => exact h j hj

theorem w219709 (h : ∀ u < 2 * r, x' u = σ (x u)) {i j : ℕ} (hi : i < r) (hj : j ≤ 2 * r) :
    w083519 r x' i j = σ ∘ w083519 r x i j := by
  funext u
  simp only [w083519, Function.comp]
  split_ifs
  · rw [map_div₀, w637770 σ h, h _ (by omega)]
  · rw [map_div₀, w516067 σ h hj]
    congr 1
    cases u / 2 with
    | zero => exact (map_one σ).symm
    | succ j => exact w637770 σ h j

theorem w787525 (hC : w634652) (h : ∀ u < 2 * r, x' u = σ (x u)) {m n N : ℕ} {f : k} :
    w588642 r x' m n N (σ f) ↔ w588642 r x m n N f := by
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => forall₂_congr fun l hl => ?_
  rw [w219709 σ h hi hj, w516067 σ h hj, h (2 * i) (by omega), h (2 * l + 1) (by omega), ← hC.map σ, ← map_mul,
    map_eq_zero]
  simp only [map_div₀, map_mul, map_pow]

end

theorem w487747 {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : j ≤ 2 * r) :
    v189870 1 (v036057 r x) j = v189870 1 x j := by
  cases j with
  | zero => rfl
  | succ j => exact ite_eq_left hj

theorem w430608 {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : 2 * r < j) :
    v189870 1 (v036057 r x) j = 0 := by
  cases j with
  | zero => omega
  | succ j => exact ite_eq_right (by omega)

theorem w693740 (hP : v010040.w110534) (ι : Type) [Finite ι] (a : ι → w687479) : ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra E w687479) (_ : Ext E), ∀ i, w231743 E (a i) := by
  have := Fintype.ofFinite ι
  obtain ⟨E, _, _, _, -, h⟩ := (hP.plain ℚ).2.1 (Finset.univ.image a)
  obtain ⟨T, -⟩ := hP.ext E
  exact ⟨E, _, inferInstance, _, T, fun i => h _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

theorem v812981 (w592866 : v999155.v866444) {E : Type} [Field E] [NumberField E] [Algebra E w687479] (T : Ext E)
    {A B C : AbsoluteValue w687479 ℝ → ℝ} {a b c p q n e : ℝ} {g : w687479} (hg : w231743 E g)
    (hA : T.v333875 A = finrank ℚ E * a ∧ v999155.v869863 T A) (hB : T.v333875 B = finrank ℚ E * b ∧ v999155.v869863 T B)
    (hC : T.v333875 C = finrank ℚ E * c ∧ v999155.v869863 T C)
    (h : ∀ v : AbsoluteValue w687479 ℝ, Real.log (v g) + p * A v ≤ q * B v + n * C v + e ∧
      (IsNonarchimedean v → Real.log (v g) + p * A v ≤ q * B v + n * C v)) : p * a ≤ q * b + n * c + e := by
  obtain ⟨w173738, s1, s2, -, w886459⟩ := w592866 E T
  obtain ⟨g1, g2⟩ := w886459 g hg
  obtain ⟨a1, a2⟩ := s2 A p hA.2
  obtain ⟨w747348, w583709⟩ := s2 B q hB.2
  obtain ⟨c1, c2⟩ := s2 C n hC.2
  obtain ⟨l1, w079641, -⟩ := s1 _ _ g1 a1
  obtain ⟨r1, r2, -⟩ := s1 _ _ w747348 c1
  have := (s1 _ _ l1 r1).2.2 e (fun v => (h _).1) fun v => (h _).2 (w173738 v)
  rw [w079641, r2, g2, a2, w583709, c2, hA.1, hB.1, hC.1] at this
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact le_of_mul_le_mul_left (by linarith) hd

theorem w488754 {ι : Type} [Finite ι] (a : ι → w687479) : 0 ≤ v319926 a :=
  div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

end w439130.w618655.w506110
