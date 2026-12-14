import P.M22463

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w455204 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

def w291650 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ w370835 x ∧ w370835 x ≤ w168457 x ∧ w370835 (x * y) ≤ w370835 x + w370835 y

def w399559 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (w582906 n k : ℝ) * τ l ≤ w927159 n k τ l ∧ w927159 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : w056039 ι Unit s, 0 ≤ w716883 (s := s) n k τ u l ∧ w716883 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, w716883 (s := s) n k τ u (w147868 j () 1) = w927159 n k τ (u j) * w029735 n k

def w816906 : Prop := w291650 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) →
    M ≠ 0 → w370835 M ≤ k * J →
  (∀ j < s, g j ≤ w093005 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ w744622 s z u M ∧ w370835 (z (u j)) ≤ w885182 k * J / 4 ∧
    0 ≤ w451514 k γ j ∧ w451514 k γ j + 1 / (w093005 k : ℝ) ≤ g j * (w370835 (z (u j)) / (w885182 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  w744622 s z u M ≠ 0 ∧ w370835 (w744622 s z u M) ≤ w093005 k * (w885182 k * J)

def w289893 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ w455204 k * J → (∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, w859413 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      w716883 (s := s) n k τ u (Sum.inl l) * (w885182 k * J) ∧
    Q' * (w168457 (w696057 (s := s) n k q J z u c (Sum.inl l)) - w859413 (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      w885182 k * J) ∧
  w859413 (s := s) n k q J τ z u w568198 * Real.log q ≤ w716883 (s := s) n k τ u w568198 * (w885182 k * J) ∧
    Q' * (w168457 (w696057 (s := s) n k q J z u c w568198) - w859413 (s := s) n k q J τ z u w568198 * Real.log q) ≤
        w885182 k * J

def w827347 : Prop := w291650 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ w455204 k * J → Q' * Real.log q ≤ w885182 k * J →
        (∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    w859413 (s := s) n k q J τ z u (w147868 j () a) * Real.log q ≤
        w716883 (s := s) n k τ u (w147868 j () a) * (w885182 k * J) ∧
    Q' * (w168457 (w696057 (s := s) n k q J z u c (w147868 j () a)) - w859413 (s := s) n k q J τ z u
        (w147868 j () a) * Real.log q) ≤
      w885182 k * J

def w280023 : Prop := w291650 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ w455204 k * J → Q' * Real.log q ≤ w885182 k * J → Q' * Real.log (3 + v200100 F) ≤
        w885182 k * J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          v200100 F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    w859413 (s := s) n k q J τ z u (w147868 j () a) * Real.log q ≤
        w716883 (s := s) n k τ u (w147868 j () a) * (w885182 k * J) ∧
    Q' * (w168457 (w696057 (s := s) n k q J z u c (w147868 j () a)) - w859413 (s := s) n k q J τ z u
        (w147868 j () a) * Real.log q) ≤
      w885182 k * J

def w879171 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (w993658 Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ w993658 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, w837088 k w993658 J (ρ i)) →
  ∀ i : w844196 κ Unit s, w837088 (w093005 k) Q' (w885182 k * J) (w126728 n k τ (w479713 n k τ ρ) ρ u i)

def w084592 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : w844196 κ Unit s,
    aeval (fun l => (w696057 n k q J z u c l : F) / (q : F) ^ w859413 n k q J τ z u l)
        (w126728 n k τ (w479713 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, w696057 n k q J z u c (w829441 (ι := ι) s j) = z (u j)

def w885836 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (w195741 (s := s) w E U) =
      w195741 (s := s) w E (MvPolynomial.map σ U)

def w744728 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (w927159 n k τ) a ≤ w479713 n k τ ρ i) ∧
    w479713 n k τ ρ i ≤ (n + 1) * k ^ 3

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w455204 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

private theorem v508280 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (w513829 : 0 < J)
    (h : w168457 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ w168457 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 w513829
  linarith

theorem w917853 (hH : w291650) (hW : w399559) (hP : w816906) : w118186 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M w513829 hz hu hM w354958
  have w551961 : ∀ l, 0 ≤ τ l := fun l => v508280 w513829 (hz l).1
  exact ⟨w551961, (hW ι n s k τ u hn hnk fun l => ⟨w551961 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M w513829 hz hu hM w354958⟩

theorem w137577 (hS : w879171) (hV : w084592) : w316820 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ w993658 Q' J z ρ u τ q c w513829 hQ hτ hρ hq
  obtain ⟨w307406, w618899⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk w993658 Q' J ρ u τ w513829 hQ hτ (fun i => (hρ i).1) i, w307406 i⟩, w618899⟩

theorem w192533 (hM : w885836) (hW : w744728) : w380016 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (w927159 n k τ) (w479713 n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [w126728]

end w439130.w906888.w735106

end

end

noncomputable section
namespace w439130.w906888.w735106
open NumberField

namespace w116665

theorem w796135 (a : ℤ) : 0 ≤ v023688 a := Real.log_nonneg (le_max_left _ _)

theorem w291279 (a b : ℤ) : v023688 (a * b) ≤ v023688 a + v023688 b := by
  unfold v023688
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem w191515 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end w116665

open w116665 in
theorem w692435 : w291650 := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (w796135 _) hd.le
  · unfold w370835 w439130.v896959.w168457 v023688
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((w191515 x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold w370835
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (w291279 _ _) hd.le

end w439130.w906888.w735106

end

noncomputable section
namespace w439130.w906888.w735106
open MvPolynomial
open w439130.E.w735106 (w147868 w582906 w455204 w927159 w885182 w029735 w232697 w110935)

namespace w606897

theorem w333439 (n k : ℕ) : (w582906 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [w582906]

theorem w002612 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    w927159 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold w927159
  rw [Nat.ceil_le, w333439]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem w013660 (k : ℕ) (hk : 1 ≤ k) : 0 < w455204 k ∧ w455204 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w911673 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold w455204
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem w557314 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (w582906 n k : ℝ) ∧ 1 / (w582906 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w376869 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [w333439]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) w376869⟩

theorem w681934 (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ w885182 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [w885182, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem w642834 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / w885182 k ∧ a / w885182 k ≤ 1 / 4 := by
  have h4 := w681934 k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem w353753 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ w029735 n k ∧ w029735 n k ≤ 1 / 4 := by
  have := w013660 k hk
  have := w557314 n k hk
  exact w642834 k hk (by linarith) (by linarith)

theorem w585878 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w156710 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold w029735 w455204 w885182
    rw [w333439]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := w642834 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [w885182] using this.2

theorem w231793 {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (w927159 n k τ l : ℝ) * w029735 n k ∧ (w927159 n k τ l : ℝ) * w029735 n k ≤
        1 / 4 := by
  have ht := w353753 n k hk
  have hκ : (w927159 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast w002612 n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (w927159 n k τ l : ℝ) * w029735 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := w585878 n k hk hnk

theorem w440824 {ι : Type} (w : ι → ℕ) (i : ι) : w110935 w (X i : MvPolynomial ι ℤ) = w i := by
  simp [w110935, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end w606897

open w606897 in
theorem w067748 : w399559 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := w353753 n k hk
  have he := w013660 k hk
  have hr := w557314 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, w002612 n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact w231793 n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [w716883, w232697, w699046, w440824] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [w681934 k hk])
      · simpa [one_div] using w231793 n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using w642834 k hk (a := 1 / 4 + w455204 k) (by linarith) (by linarith)
      · simpa [one_div] using w642834 k hk (a := 1 / (w582906 n k : ℝ) + 2 * w455204 k) (by linarith)
            (by linarith)
  · simp [w716883, w232697, w147868, w699046, w440824]

end w439130.w906888.w735106

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w093005 w885182 w451514)

namespace w819522

variable {F : Type} [Field F] [NumberField F]

theorem w661882 (hH : w291650) : w370835 (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : w168457 (0 : 𝓞 F) = 0 := by simp [w439130.v896959.w168457, NumberField.house]
  linarith

theorem w536749 (hH : w291650) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    w370835 (M * ∏ i ∈ Finset.range t, f i) ≤ w370835 M + ∑ i ∈ Finset.range t, w370835 (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end w819522

open w819522 in
theorem w233035 : w816906 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M w513829 hz hg hM w354958
  have w532320 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast w532320
  have w306636 : (0 : ℝ) < k := by linarith
  have w895601 : (k : ℝ) ≠ 0 := ne_of_gt w306636
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr w306636
  have hL : ∀ j, 0 ≤ w370835 (z (u j)) ∧ w370835 (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have w713276 : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, w661882 hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : w744622 s z u M ≠ 0 := by
    unfold w744622
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact w713276 j j.isLt
  have w890153 : ((w885182 k : ℕ) : ℝ) = 4 * k := by simp [w885182]
  have w121855 : ((w093005 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [w093005]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨w163131, w528902, hγ'⟩ := hg j hj
    have w813352 : (0 : ℝ) < 4 * k := by linarith
    have e1 : w451514 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [w451514, w890153]
    refine ⟨?_, w713276 j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans w163131 (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold w744622
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [w890153]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) w813352.le
    · have e2 : (g j : ℝ) * (w370835 (z (u j)) / ((w885182 k : ℕ) * J)) =
          (g j * (w370835 (z (u j)) / J)) / (4 * k) := by
        rw [w890153]; field_simp
      rw [e1, e2, w121855]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have w053627 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have w740289 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have w157548 : (γ j + 1 / k) / (4 * k) ≤ (g j * (w370835 (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have w065034 : w370835 (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ w513829]; linarith [(hL j).2]
      have w678697 : 0 ≤ w370835 (z (u j)) / J := div_nonneg (hL j).1 w513829.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast w163131
      have := mul_le_mul hgk w065034 w678697 (by linarith)
      nlinarith
  · have w482950 : w370835 (w744622 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold w744622
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (w536749 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, w370835 (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [w121855, w890153]
    have w181692 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right w181692 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open MvPolynomial

theorem v878620 : w885836 := by
  intro ι s R R' _ _ σ w E U
  unfold w195741
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end w439130.w906888.w735106

end

end
