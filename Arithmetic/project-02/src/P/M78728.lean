import P.M76444

noncomputable section

namespace w439130.w893729.v425721

open Filter Module w902588 IntermediateField w848704
open scoped Classical Pointwise

namespace w407809

theorem v233583 {m n : ℕ} {ε x y h c : ℝ} (hε : 0 < ε) (hm : 1 < ε * m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (w660186 : ((m * n + 1 : ℕ) : ℝ) * x ≤ ((m * n : ℕ) : ℝ) * y + n * h + c) :
    x - y ≤ ε * h + |c| := by
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have w301124 := mul_nonneg hε.le hh
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at w660186
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hm
        linarith
      · exact_mod_cast h0
    push_cast at w660186
    have hN : (1 : ℝ) ≤ m * n := by nlinarith
    have h1 : 0 ≤ n * h * (ε * m - 1) := mul_nonneg (mul_nonneg (by linarith) hh) (by linarith)
    have h2 : 0 ≤ (m * n - 1) * |c| := mul_nonneg (by linarith) hc0
    have h3 : (m * n : ℝ) * (x - y) ≤ (m * n) * (ε * h + |c|) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)

variable {I : Type} {U : Filter I} {K : Type} [Field K] {φ : I → K → w687479}

theorem w082589 (hH : ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
      (∀ᶠ i in U, 0 ≤ v840495 (φ i) S ∧ v840495 (φ i) (S * T) = v840495 (φ i) S + v840495 (φ i) T) ∧
      (v441415 S T → ∃ C, ∀ᶠ i in U, v840495 (φ i) S ≤ v840495 (φ i) T + C))
    (h1 : ∀ f i, v840495 (φ i) {f} = 0) (R : Finset K) {r : K} (hr : r ∈ R) (hr0 : r ≠ 0) :
    ∀ k : ℕ, ∀ᶠ i in U, v840495 (φ i) (R ^ k) = k * v840495 (φ i) R := by
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h1]; simp
  | succ k ih =>
    filter_upwards [ih, (hH (R ^ k) R ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩ ⟨r, hr, hr0⟩).1]
      with i hi hi'
    rw [pow_succ, hi'.2, hi]
    push_cast
    ring

end w407809

open w407809 in
theorem w604204 : w276543 := by
  intro hA hH hM w123472 w738232 I U K _ _ _ φ κ _ a hφ halg A f hf w850081 ε hε
  obtain ⟨S, T, hSA, w146135, ⟨s0, w017561, hs0⟩, ⟨t0, w065494, w846707⟩, hfe⟩ := hf
  have hSn : ∃ s ∈ S, s ≠ 0 := ⟨s0, w017561, hs0⟩
  have w536135 : ∃ s ∈ T, s ≠ 0 := ⟨t0, w065494, w846707⟩
  have w967767 : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
      ∀ i : K →+* Ω, v463997 (fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ T)) ≤
        v463997 fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) := by
    intro L Ω _ _ _ t ht i
    have h0 := w850081 L Ω t ht i
    have heq : (fun b : w267866 L t => f ⟨Ω, i, w691979 b.1⟩) = fun b =>
        Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) - Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ T) :=
      funext fun b => w322333 i hfe (w691979 b.1)
    rw [heq] at h0
    have w961691 := ((hM K L Ω t ht i).2 S s0 w017561 hs0).1
    have hTs := ((hM K L Ω t ht i).2 T t0 w065494 w846707).1
    have w222759 := hA.mean L Ω t ht
    have hsub := w222759.map₂ (fun x y => x - y) _ _ (by simp) w961691 hTs
    have w081924 := w222759.w327158.add _ _ hsub hTs
    have e2 : ((fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) -
        Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ T)) + fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ T)) =
        fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) := by
      funext b
      simp
    rw [e2] at w081924
    linarith
  have : Fintype κ := Fintype.ofFinite κ
  set H : Finset K := insert 1 (Finset.univ.image a) with w736681
  have w385406 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hadj : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      rw [w736681, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact one_mem _
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        exact subset_adjoin _ _ hx
    · rw [adjoin_le_iff]
      rintro x ⟨j, rfl⟩
      exact subset_adjoin _ _ (by simp [w736681])
  have w656948 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := by
    rw [hadj]
    exact halg
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have w582384 : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨g, n, hg, hdom⟩ := w123472 K S T H m w385406 hSn w536135 w656948 w967767
  obtain ⟨w119855, w775326, w050718⟩ := hH I U K φ κ a hφ halg
  have w876650 : ∃ s ∈ {g} * T ^ (m * n + 1), s ≠ 0 :=
    ⟨g * t0 ^ (m * n + 1), Finset.mul_mem_mul (Finset.mem_singleton_self g) (Finset.pow_mem_pow w065494),
      mul_ne_zero hg (pow_ne_zero _ w846707)⟩
  have w515559 : ∃ s ∈ S ^ (m * n) * H ^ n, s ≠ 0 :=
    ⟨s0 ^ (m * n) * 1 ^ n, Finset.mul_mem_mul (Finset.pow_mem_pow w017561) (Finset.pow_mem_pow w385406),
      by simp [hs0]⟩
  have w691000 : ∃ s ∈ H, s ≠ 0 := ⟨1, w385406, one_ne_zero⟩
  have hgn : ∃ s ∈ ({g} : Finset K), s ≠ 0 := ⟨g, Finset.mem_singleton_self g, hg⟩
  have w773064 : ∀ (R : Finset K) (r : K), r ∈ R → r ≠ 0 → ∀ k : ℕ, ∃ s ∈ R ^ k, s ≠ 0 :=
    fun R r hr hr0 k => ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩
  obtain ⟨C', hC'⟩ := (w119855 _ _ w876650 w515559).2 hdom
  have w417174 := (w119855 {g} (T ^ (m * n + 1)) hgn (w773064 T t0 w065494 w846707 _)).1
  have w679729 := (w119855 (S ^ (m * n)) (H ^ n) (w773064 S s0 w017561 hs0 _) (w773064 H 1 w385406 one_ne_zero _)).1
  have w485854 := w082589 w119855 w775326 T w065494 w846707 (m * n + 1)
  have pS := w082589 w119855 w775326 S w017561 hs0 (m * n)
  have w816214 := w082589 w119855 w775326 H w385406 one_ne_zero n
  have w253057 := (w119855 S T hSn w536135).1
  have w905124 := (w119855 T S w536135 hSn).1
  have w123713 := (w119855 H S w691000 hSn).1
  have w239445 := w050718 κ a
  have tot := w738232 I U K φ κ a hφ halg S T hSn w536135 f hfe
  refine ⟨|C'|, S ∪ T, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hSA w146135
  filter_upwards [hC', w417174, w679729, w485854, pS, w816214, w253057, w905124, w123713, w239445, tot] with
    i hC w280364 w401147 w020711 w214428 w562591 w236715 w454190 w419467 w858915 w817831
  intro E _ _ _ T' w660186
  obtain ⟨hsupp, w446516⟩ := w817831 E T' w660186
  refine ⟨hsupp, ?_⟩
  rw [w446516]
  have w012825 : ((m * n + 1 : ℕ) : ℝ) * v840495 (φ i) T ≤ ((m * n : ℕ) : ℝ) * v840495 (φ i) S +
      n * v840495 (φ i) H + C' := by
    rw [w280364.2, w401147.2, w020711, w214428, w562591, w775326] at hC
    linarith
  have hk := v233583 hε w582384 w454190.1 w236715.1 w419467.1 w012825
  have w408099 : v840495 (φ i) H = ht fun j => φ i (a j) := w858915
  rw [w408099] at hk
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hk hd
  linarith

end w439130.w893729.v425721
