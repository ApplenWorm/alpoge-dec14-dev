module
public import P.M44629

public section

noncomputable section
namespace w387988.w530595.v801307
open Module Polynomial IntermediateField w387988.w897473

variable {K : Type} [Field K] [Algebra ℚ K]

private def w146028 (s : K) (n : ℕ) : Submodule ℚ K where
  carrier := {f | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    (s ∈ O → f ∈ O) ∧ (s ∉ O → f / s ^ n ∈ O)}
  add_mem' {f g} hf hg O hO := ⟨fun h => add_mem ((hf O hO).1 h) ((hg O hO).1 h),
    fun h => by rw [add_div]; exact add_mem ((hf O hO).2 h) ((hg O hO).2 h)⟩
  zero_mem' O _ := ⟨fun _ => zero_mem O, fun _ => by rw [zero_div]; exact zero_mem O⟩
  smul_mem' c f hf O hO := by
    simp only [Algebra.smul_def, mul_div_assoc]
    exact ⟨fun h => mul_mem (hO c) ((hf O hO).1 h), fun h => mul_mem (hO c) ((hf O hO).2 h)⟩

private lemma w291274 (s f : K) (n : ℕ) : f ∈ w146028 s n ↔ ∀ O : ValuationSubring K,
    (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ (s ∉ O ∧ f / s ^ n ∈ O) := by
  refine ⟨fun hf O hO => ?_, fun hf O hO => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · by_cases hs : s ∈ O
    · exact Or.inl ((hf O hO).1 hs)
    · exact Or.inr ⟨hs, (hf O hO).2 hs⟩
  · exact (hf O hO).resolve_right fun h => h.1 hs
  · rcases hf O hO with h | h
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem h (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) n)
    · exact h.2

private lemma w682605 (s : K) (n : ℕ) (p : ℚ[X]) (hp : p ∈ degreeLT ℚ (n + 1)) :
    aeval s p ∈ w146028 s n := by
  have hd : p.natDegree < n + 1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
      exact_mod_cast hp
  intro O hO
  rw [aeval_eq_sum_range' hd]
  refine ⟨fun hs => sum_mem fun i _ => ?_, fun hs => ?_⟩
  · rw [Algebra.smul_def]
    exact mul_mem (hO _) (pow_mem hs i)
  · have hs0 : s ≠ 0 := fun h => hs (h ▸ zero_mem O)
    rw [Finset.sum_div]
    refine sum_mem fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Algebra.smul_def, mul_div_assoc, div_eq_mul_inv, mul_comm (s ^ i), ← inv_pow_sub₀ hs0 hi]
    exact mul_mem (hO _) (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) _)

private def v905534 (s : K) (n : ℕ) : degreeLT ℚ (n + 1) →ₗ[ℚ] w146028 s n :=
  LinearMap.codRestrict (w146028 s n) ((aeval s).toLinearMap ∘ₗ (degreeLT ℚ (n + 1)).subtype)
    fun p => w682605 s n p p.2

private lemma w966697 {s : K} (hs : Transcendental ℚ s) (n : ℕ) : Function.Injective (v905534 s n) := by
  intro p q h
  apply Subtype.ext
  exact transcendental_iff_injective.mp hs (congrArg Subtype.val h)

private lemma w616836 (n : ℕ) : finrank ℚ (degreeLT ℚ (n + 1)) = n + 1 := by
  rw [(degreeLTEquiv ℚ (n + 1)).finrank_eq, finrank_fin_fun]

private lemma w293740 {s : K} (hK : w030724 ℚ K) (hs : ℚ⟮s⟯ = ⊤) :
    Transcendental ℚ s := by
  obtain ⟨⟨t, ht, -⟩, w005232⟩ := hK
  intro halg
  obtain ⟨c, hc⟩ := w005232 s halg
  have hbot : ℚ⟮s⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have htop : t ∈ (⊥ : IntermediateField ℚ K) := hbot ▸ hs ▸ mem_top
  obtain ⟨d, rfl⟩ := mem_bot.mp htop
  exact ht (isAlgebraic_algebraMap d)

theorem w291227 (w199792 : w283900) : w816580 := by
  intro K _ _ s hK hs
  have w592256 := w293740 hK hs
  obtain ⟨n₀, hn₀⟩ := w199792 ℚ K hK s w592256
  set n := max n₀ (w236986 ℚ K) with hn
  have key := hn₀ n (le_max_left _ _) (w146028 s n) fun f => w291274 s f n
  rw [finrank_eq_one_iff_eq_top.mpr hs, mul_one] at key
  have hg : w236986 ℚ K ≤ n := le_max_right _ _
  have hpos : 0 < finrank ℚ (w146028 s n) := by omega
  have : FiniteDimensional ℚ (w146028 s n) := Module.finite_of_finrank_pos hpos
  have hle := LinearMap.finrank_le_finrank_of_injective (w966697 w592256 n)
  rw [w616836] at hle
  omega

end w387988.w530595.v801307
