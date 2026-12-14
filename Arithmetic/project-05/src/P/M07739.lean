import P.M33794
import P.M39056

section

open w403962.v724242
namespace w595962

open NumberField IntermediateField

def w085875 (b : ℕ) (δ : w687479) {K : w158202} (A : w440208 K) : Prop :=
  w752377 A ≤ b ∧ ∀ (w : w745039 K) (E : w758628 w), ‖E.e δ‖ = 1 →
    w145920 A w

end w595962

end

section

open w403962.v724242 w403962.v227629
namespace w595962

open NumberField

theorem w960682 {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {ι τ : K →+* PadicAlgCl p}
    (hu : ∀ z, ∃ w, ‖ι z‖ = ‖ι w‖ ∧ τ w = ι w) (h : ∀ x : 𝓞 K, ‖ι x - τ x‖ < 1) : ι = τ := by
  obtain ⟨i, hi⟩ :=
    Finite.exists_max fun i => ‖ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i)‖
  let j := algebraMap (𝓞 K) K
  have h0 : ∀ x : 𝓞 K, ‖ι x - τ x‖ ≤ _ :=
    w877358.w151391 ((ι.comp j).toAddMonoidHom -
      (τ.comp j).toAddMonoidHom) (norm_nonneg _) hi
  have h1 := h (RingOfIntegers.basis K i)
  have h2 := fun z (hz : ‖ι z‖ ≤ 1) => w877358.w313645 h1 h0 hz
  have hx := w877358.w914980 ι (RingOfIntegers.basis K i)
  generalize (RingOfIntegers.basis K i : K) = x at h0 h1 h2 hx
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (RingHom.ext fun y =>
    sub_eq_zero.1 (norm_le_zero_iff.1 ((h0 y).trans ?_)))
  obtain ⟨N, -, -, hN, h3⟩ := w877358.w193063 ι
  have w462571 : ∀ i : ℕ, ‖ι x ^ i‖ ≤ 1 :=
    fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have h4 : ‖ι (x ^ (N + 1) - x)‖ < 1 := by
    rw [map_sub, map_pow, show ι x ^ (N + 1) - ι x = ι x * (ι x ^ N - 1) by ring, norm_mul]
    rcases hx.eq_or_lt with h5 | h5
    · rw [h5, one_mul]; exact h3 x h5
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h5 (w877358.w131943
        (w462571 N) norm_one.le)
  have w911673 : ‖ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x)‖ ≤ ‖ι (x ^ (N + 1) - x)‖ * ‖ι x - τ x‖ := by
    obtain ⟨w, e, e'⟩ := hu (x ^ (N + 1) - x)
    rcases eq_or_ne (x ^ (N + 1) - x) 0 with h5 | h5
    · simp [h5]
    have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h5)
    have := h2 ((x ^ (N + 1) - x) / w) (by rw [map_div₀, norm_div, ← e, div_self pos.ne'])
    rwa [map_div₀, map_div₀, e', ← sub_div, norm_div, ← e, div_le_iff₀ pos, mul_comm] at this
  generalize ‖ι (x ^ (N + 1) - x)‖ = c at h4 w911673
  suffices ‖ι x - τ x‖ ≤ c * ‖ι x - τ x‖ by nlinarith [norm_nonneg (ι x - τ x)]
  set S := ∑ i ∈ Finset.range (N + 1), ι x ^ i * τ x ^ (N + 1 - 1 - i) with hS
  have h7 : ‖S‖ < 1 := by
    have e : S = ((N + 1 : ℕ) : PadicAlgCl p) * ι x ^ N - ∑ i ∈ Finset.range (N + 1),
        ι x ^ i * (ι (x ^ (N + 1 - 1 - i)) - τ (x ^ (N + 1 - 1 - i))) := by
      have := geom_sum₂_self (ι x) (N + 1)
      rw [Nat.add_sub_cancel] at this
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [map_pow, Nat.add_sub_cancel]; ring
    rw [e]
    refine w877358.w190484 ?_ (w877358.w969967 _ one_pos fun i _ => ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
        (v106995.w013709.2 hN) (w462571 N)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (w462571 i) (norm_nonneg _)
        ((h2 _ (by rw [map_pow]; exact w462571 _)).trans_lt h1)
  have w376869 : ‖1 - S‖ = 1 := by
    simpa using w877358.w731530 (a := 1) (b := 1 - S) (by simpa using h7)
  have w004267 : ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x) = -((1 - S) * (ι x - τ x)) := by
    rw [sub_mul, hS, geom_sum₂_mul, map_sub, map_sub, map_pow, map_pow]; ring
  rwa [w004267, norm_neg, norm_mul, w376869, one_mul] at w911673

variable {K L : w158202} [NumberField K] [NumberField L] {p : ℕ} [Fact p.Prime]
    {ι : w687479 →+* PadicAlgCl p}

theorem w983457 (le : K ≤ L) (h : ∀ γ : w115993 K, w762857 ι 1 γ.1 →
    ∀ z ∈ L, γ.1 z = z) {κ : Type}
    (b : Module.Basis κ ℤ (𝓞 L)) {γ : w115993 K} {z : w687479} (hz : z ∈ L) (ne : γ.1 z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ.1 (b i : L) - (b i : L))‖ := by
  by_contra! c
  refine ne (ι.injective (RingHom.congr_fun (w960682 (ι := ι.comp (algebraMap L w687479))
    (τ := ι.comp ((γ.1 : w687479 →+* w687479).comp (algebraMap L w687479))) (fun x => ?_) fun x =>
      ?_) ⟨z, hz⟩).symm)
  · obtain ⟨w, e⟩ := w877358.w995603 K p ι x fun s f => h s f x x.2
    exact ⟨⟨w, le w.2⟩, e, congrArg ι (γ.2 w w.2)⟩
  induction b.mem_span x using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    exact ((norm_sub_rev _ _).trans (congrArg norm (map_sub ι _ _)).symm).trans_lt (c i)
  | zero => simp
  | add _ _ _ _ u v =>
    push_cast
    rw [map_add, map_add, add_sub_add_comm]
    exact w877358.w666758 u v
  | smul n y _ u =>
    rw [show ((n • y : 𝓞 L) : L) = n • (y : L) from map_zsmul (algebraMap (𝓞 L) L) n y, map_zsmul,
      map_zsmul,
      ← smul_sub, zsmul_eq_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one _ _)
      (norm_nonneg _) u

end w595962

end
