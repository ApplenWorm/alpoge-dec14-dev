import Mathlib
import P.M33870
import P.M96595
import P.M43736
import P.M13626
import P.M04772

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

private lemma w035970 {R ι : Type} [CommRing R] (I : Ideal R) (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, f i - 1 ∈ I) : (∏ i ∈ s, f i) - 1 ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have h1 : f x - 1 ∈ I := h x (Finset.mem_insert_self x s)
    have h2 : (∏ i ∈ s, f i) - 1 ∈ I := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have : f x * ∏ i ∈ s, f i - 1 = f x * ((∏ i ∈ s, f i) - 1) + (f x - 1) := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ h2) h1

private lemma w451249 (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ) {ι : Type} (s : Finset ι)
    (a : 𝓞 K) (b : ι → 𝓞 K) (ha : a ≠ 0) (hb : ∀ i ∈ s, b i ≠ 0) :
    w484103 K M ψ (Ideal.span {a * ∏ i ∈ s, b i}) =
      w484103 K M ψ (Ideal.span {a}) * ∏ i ∈ s, w484103 K M ψ (Ideal.span {b i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hb' : ∀ i ∈ s, b i ≠ 0 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hbx : b x ≠ 0 := hb x (Finset.mem_insert_self x s)
    have hP : a * ∏ i ∈ s, b i ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr hb')
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a * (b x * ∏ i ∈ s, b i) = (a * ∏ i ∈ s, b i) * b x := by ring
    rw [e, ← Ideal.span_singleton_mul_span_singleton,
      w782079 (K := K) (M := M) ψ (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
        (by rwa [ne_eq, Ideal.span_singleton_eq_bot]), ih hb']
    ring

theorem w586278 (hH : w632576) (h₁ : w603684) (h₂ : w854414) (K M : Type) [Field K]
    [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ)
    (hψ : Function.Injective ψ) : w173839 K M ψ := by
  classical
  obtain ⟨m₁, hm₁, hs₁, hk⟩ := w031501 hH h₁ h₂ ψ hψ
  obtain ⟨m₂, hm₂, hs₂, hn⟩ := w318161 hH h₁ h₂ ψ hψ
  have hm : m₁ * m₂ ≠ ⊥ := mul_ne_zero hm₁ hm₂
  have hle₁ : m₁ * m₂ ≤ m₁ := Ideal.mul_le_left
  have hle₂ : m₁ * m₂ ≤ m₂ := Ideal.mul_le_right
  refine ⟨m₁ * m₂, hm, ?_, ?_⟩
  · intro p hp
    rw [Ideal.IsPrime.mul_le hp.isPrime, hs₁ p hp, hs₂ p hp, or_self]
  intro a ha0 w350689
  set m := m₁ * m₂ with w358442
  let E : {v : InfinitePlace K // v.IsReal} → 𝓞 K → ℝ := fun v x => embedding_of_isReal v.2 (x : K)
  have w113343 : ∀ v x y, E v (x * y) = E v x * E v y := fun v x y => by
    simp only [E]
    push_cast
    exact map_mul _ _ _
  have w524879 : ∀ v (s : Finset {v : InfinitePlace K // v.IsReal}) (f : _ → 𝓞 K),
      E v (∏ i ∈ s, f i) = ∏ i ∈ s, E v (f i) := fun v s f => by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, w113343, ih]
  have Ene : ∀ v x, x ≠ 0 → E v x ≠ 0 := fun v x hx => by
    simp only [E, ne_eq, map_eq_zero, RingOfIntegers.coe_eq_zero_iff]
    exact hx
  let w128421 : {v : InfinitePlace K // v.IsReal} → 𝓞 K := fun v =>
    if w573381 : v ∈ w685162 K M then (hn m hm hle₂ v w573381).choose else 1
  have hb : ∀ v ∈ w685162 K M, w128421 v ≠ 0 ∧ w128421 v - 1 ∈ m ∧ E v (w128421 v) < 0 ∧
      (∀ w ∈ w685162 K M, w ≠ v → 0 < E w (w128421 v)) ∧
      w484103 K M ψ (Ideal.span {w128421 v}) = -1 := fun v w573381 => by
    simp only [w128421, dite_eq_left, w573381]
    exact (hn m hm hle₂ v w573381).choose_spec
  let N := (w685162 K M).filter fun v => ¬ 0 < E v a
  have w858904 : ∀ v ∈ N, v ∈ w685162 K M := fun v w573381 => (Finset.mem_filter.mp w573381).1
  let c := a * ∏ v ∈ N, w128421 v
  have hc0 : c ≠ 0 := mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun v w573381 => (hb v (w858904 v w573381)).1)
  have hc1 : c - 1 ∈ m := by
    have hP := w035970 m N w128421 fun v w573381 => (hb v (w858904 v w573381)).2.1
    have : c - 1 = a * ((∏ v ∈ N, w128421 v) - 1) + (a - 1) := by simp only [c]; ring
    rw [this]
    exact m.add_mem (m.mul_mem_left _ hP) w350689
  have hcpos : ∀ w ∈ w685162 K M, 0 < E w c := by
    intro w hw
    simp only [c, w113343, w524879]
    by_cases w627839 : w ∈ N
    · have haw : E w a < 0 := by
        have h1 : ¬ 0 < E w a := (Finset.mem_filter.mp w627839).2
        exact lt_of_le_of_ne (not_lt.mp h1) (Ene w a ha0)
      rw [← Finset.mul_prod_erase N _ w627839, ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg haw (hb w hw).2.2.1) (Finset.prod_pos fun v w573381 => ?_)
      have hvw : v ≠ w := Finset.ne_of_mem_erase w573381
      exact (hb v (w858904 v (Finset.mem_of_mem_erase w573381))).2.2.2.1 w hw (Ne.symm hvw)
    · have haw : 0 < E w a := by
        by_contra h
        exact w627839 (Finset.mem_filter.mpr ⟨hw, h⟩)
      refine mul_pos haw (Finset.prod_pos fun v w573381 => ?_)
      have hvw : w ≠ v := fun h => w627839 (h ▸ w573381)
      exact (hb v (w858904 v w573381)).2.2.2.1 w hw hvw
  have w804738 : w930419 K M m 1 := ⟨one_ne_zero, by simp, fun v _ => by simp⟩
  have w925049 : w930419 K M m c := ⟨hc0, hc1, fun v w573381 => hcpos v w573381⟩
  have htop : (⊤ : Ideal (𝓞 M)) ≠ ⊥ := top_ne_bot
  have w664614 : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have hrel : w139705 K M m (Ideal.span {c}) ⊤ := by
    refine ⟨1, c, ⊤, ⊤, w804738, w925049, htop, htop, w664614, w664614, ?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul, mul_one, mul_comm]
  have w882262 : Ideal.span {c} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hcop : IsCoprime (Ideal.span {c}) m := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have : (1 : 𝓞 K) = c - (c - 1) := by ring
    rw [this]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self c))
      (Ideal.mem_sup_right hc1)
  have w313712 : w484103 K M ψ (Ideal.span {c}) = 1 := (hk m hm hle₁ _ w882262 hcop).mpr hrel
  have hsplit : w484103 K M ψ (Ideal.span {c}) =
      w484103 K M ψ (Ideal.span {a}) * (-1) ^ N.card := by
    rw [w451249 K M ψ N a w128421 ha0 fun v w573381 => (hb v (w858904 v w573381)).1,
      Finset.prod_congr rfl fun v w573381 => (hb v (w858904 v w573381)).2.2.2.2, Finset.prod_const]
  have hrhs : ∏ v ∈ w685162 K M, w527396 (embedding_of_isReal v.2 (a : K)) = (-1) ^ N.card := by
    simp only [w527396]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hss : ((-1 : ℂ) ^ N.card) * (-1) ^ N.card = 1 := by
    rw [← mul_pow]; norm_num
  rw [hrhs]
  calc w484103 K M ψ (Ideal.span {a})
      = w484103 K M ψ (Ideal.span {a}) * ((-1) ^ N.card * (-1) ^ N.card) := by rw [hss, mul_one]
    _ = (w484103 K M ψ (Ideal.span {a}) * (-1) ^ N.card) * (-1) ^ N.card := by ring
    _ = (-1) ^ N.card := by rw [← hsplit, w313712, one_mul]

end w507089

end v648205
