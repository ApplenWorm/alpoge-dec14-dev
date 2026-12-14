import P.M36082
import P.M12290
import P.M11349

noncomputable section

open w439130.V

namespace w439130.w733592.w206183

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w234314 {B : Type} [Fintype B] (h : B → K) (hh : ∀ β, h β ≠ 0)
    (hdom : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ β, (h β)⁻¹ ∈ O) :
    ∃ c : B → K, (∀ β, c β ∈ Algebra.adjoin k (Set.range h)) ∧ ∑ β, c β * h β = 1 := by
  set A := (Algebra.adjoin k (Set.range h)).toSubring
  have hA : ∀ β, h β ∈ A := fun β => Algebra.subset_adjoin ⟨β, rfl⟩
  let y : B → A := fun β => ⟨h β, hA β⟩
  have hI : Ideal.span (Set.range y) = ⊤ := by
    by_contra hI
    obtain ⟨V, w030833, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    obtain ⟨β, hβ⟩ := hdom V fun a =>
      w030833 (Subalgebra.mem_toSubring.mpr ((Algebra.adjoin k (Set.range h)).algebraMap_mem a))
    have hn : h β ∈ V.nonunits := hV ⟨y β, Ideal.subset_span ⟨β, rfl⟩, rfl⟩
    exact (V.mem_nonunits_iff_or.mp hn).elim (hh β) (· hβ)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hI ▸ Submodule.mem_top : (1 : A) ∈ Ideal.span _)
  refine ⟨fun β => c β, fun β => (c β).2, ?_⟩
  simpa [y] using congrArg Subtype.val hc

theorem w985024 {F : Type} [Field F] (z : v294081 K F) (w : AbsoluteValue F ℝ) (S : Finset k) :
    1 ≤ ∏ a ∈ S, max 1 (w (z.val (algebraMap k K a))) :=
  Finset.one_le_prod₀ fun _ _ => le_max_left _ _

theorem w691141 {F : Type} [Field F] (z : v294081 K F) (w : AbsoluteValue F ℝ) {S T : Finset k} (hST : S ⊆ T)
    {e d : ℕ} (hed : e ≤ d) :
    (∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))) ^ e ≤ (∏ a ∈ T, max 1 (w (z.val (algebraMap k K a)))) ^ d :=
  (pow_le_pow_left₀ (zero_le_one.trans (w985024 z w S))
    (Finset.prod_le_prod_of_subset_of_one_le₀ hST (fun _ _ => zero_le_one.trans (le_max_left _ _))
      fun _ _ _ => le_max_left _ _) e).trans (pow_le_pow_right₀ (w985024 z w T) hed)

theorem w795075 {F B : Type} [Field F] {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    (s : Finset B) (x : B → F) {C : ℝ} (hC : 0 ≤ C) (hx : ∀ β ∈ s, w (x β) ≤ C) : w (∑ β ∈ s, x β) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert β s hβ ih =>
    rw [Finset.sum_insert hβ]
    exact (hw _ _).trans (max_le (hx β (Finset.mem_insert_self β s))
      (ih fun γ hγ => hx γ (Finset.mem_insert_of_mem hγ)))

theorem w444007 {B : Type} (h : B → K) {x : K} (hx : x ∈ Algebra.adjoin k (Set.range h)) :
    ∃ (S : Finset k) (M e : ℕ), ∀ (F : Type) [Field F] (z : v294081 K F) (w : AbsoluteValue F ℝ),
      (∀ β, h β ∈ z.A) → (∀ a ∈ S, algebraMap k K a ∈ z.A) → (∀ β, w (z.val (h β)) ≤ 1) →
        x ∈ z.A ∧ w (z.val x) ≤ M * (∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))) ^ e ∧
        (IsNonarchimedean w → w (z.val x) ≤ (∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))) ^ e) := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨β, rfl⟩ := hx
    exact ⟨∅, 1, 0, fun F _ z w hA _ hw => ⟨hA β, by simpa using hw β, fun _ => by simpa using hw β⟩⟩
  | algebraMap a =>
    refine ⟨{a}, 1, 1, fun F _ z w _ hS _ => ⟨hS a (Finset.mem_singleton_self a), ?_, fun _ => ?_⟩⟩ <;>
      simp
  | add x y _ _ hx hy =>
    obtain ⟨S₁, M₁, e₁, h₁⟩ := hx
    obtain ⟨S₂, M₂, e₂, h₂⟩ := hy
    refine ⟨S₁ ∪ S₂, M₁ + M₂, max e₁ e₂, fun F _ z w hA hS hw => ?_⟩
    obtain ⟨hxA, hxw, hxn⟩ := h₁ F z w hA (fun a ha => hS a (Finset.mem_union_left _ ha)) hw
    obtain ⟨hyA, hyw, w286368⟩ := h₂ F z w hA (fun a ha => hS a (Finset.mem_union_right _ ha)) hw
    have hP₁ := w691141 z w (Finset.subset_union_left : S₁ ⊆ S₁ ∪ S₂) (le_max_left e₁ e₂)
    have hP₂ := w691141 z w (Finset.subset_union_right : S₂ ⊆ S₁ ∪ S₂) (le_max_right e₁ e₂)
    refine ⟨add_mem hxA hyA, ?_, fun hn => ?_⟩
    · rw [w494146.v854966 z hxA hyA, Nat.cast_add, add_mul]
      exact (w.add_le _ _).trans (add_le_add (hxw.trans (mul_le_mul_of_nonneg_left hP₁ (Nat.cast_nonneg _)))
        (hyw.trans (mul_le_mul_of_nonneg_left hP₂ (Nat.cast_nonneg _))))
    · rw [w494146.v854966 z hxA hyA]
      exact (hn _ _).trans (max_le ((hxn hn).trans hP₁) ((w286368 hn).trans hP₂))
  | mul x y _ _ hx hy =>
    obtain ⟨S₁, M₁, e₁, h₁⟩ := hx
    obtain ⟨S₂, M₂, e₂, h₂⟩ := hy
    refine ⟨S₁ ∪ S₂, M₁ * M₂, e₁ + e₂, fun F _ z w hA hS hw => ?_⟩
    obtain ⟨hxA, hxw, hxn⟩ := h₁ F z w hA (fun a ha => hS a (Finset.mem_union_left _ ha)) hw
    obtain ⟨hyA, hyw, w286368⟩ := h₂ F z w hA (fun a ha => hS a (Finset.mem_union_right _ ha)) hw
    have hP₁ := w691141 z w (Finset.subset_union_left : S₁ ⊆ S₁ ∪ S₂) (le_refl e₁)
    have hP₂ := w691141 z w (Finset.subset_union_right : S₂ ⊆ S₁ ∪ S₂) (le_refl e₂)
    have hP := zero_le_one.trans (w985024 z w (S₁ ∪ S₂))
    refine ⟨mul_mem hxA hyA, ?_, fun hn => ?_⟩
    · rw [w494146.v939105 z hxA hyA, map_mul, pow_add, Nat.cast_mul,
        mul_mul_mul_comm]
      exact mul_le_mul (hxw.trans (mul_le_mul_of_nonneg_left hP₁ (Nat.cast_nonneg _)))
        (hyw.trans (mul_le_mul_of_nonneg_left hP₂ (Nat.cast_nonneg _))) (w.nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hP _))
    · rw [w494146.v939105 z hxA hyA, map_mul, pow_add]
      exact mul_le_mul ((hxn hn).trans hP₁) ((w286368 hn).trans hP₂) (w.nonneg _) (pow_nonneg hP _)

theorem w437497 {k K : Type} [Field k] [Field K] [Algebra k K] {B : Type} [Finite B] (g : B → K) (f : K)
    (hg : ∀ β, g β ≠ 0) (hdom : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ β, f / g β ∈ O) :
    ∃ (S : Finset k) (M e : ℕ), 1 ≤ M ∧ ∀ (F : Type) [Field F] (z : v294081 K F), f ∈ z.A → f⁻¹ ∈ z.A →
      (∀ β, g β ∈ z.A) → (∀ a ∈ S, algebraMap k K a ∈ z.A) → ∀ w : AbsoluteValue F ℝ,
        w (z.val f) ≤ M * (∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))) ^ e * ⨆ β, w (z.val (g β)) ∧
        (IsNonarchimedean w →
          w (z.val f) ≤ (∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))) ^ e * ⨆ β, w (z.val (g β))) := by
  classical
  have := Fintype.ofFinite B
  by_cases hf : f = 0
  · refine ⟨∅, 1, 0, le_rfl, fun F _ z _ _ _ _ w => ?_⟩
    have h0 : z.val f = 0 := by
      rw [hf, w494146.w557432 z (zero_mem _)]
      exact map_zero z.φ
    have hS : 0 ≤ ⨆ β, w (z.val (g β)) := Real.iSup_nonneg fun β => w.nonneg _
    rw [h0, map_zero]
    exact ⟨by simpa using hS, fun _ => by simpa using hS⟩
  set h : B → K := fun β => g β / f
  have hh : ∀ β, h β ≠ 0 := fun β => div_ne_zero (hg β) hf
  obtain ⟨c, hc, hsum⟩ := w234314 h hh fun O hO => by
    obtain ⟨β, hβ⟩ := hdom O hO
    exact ⟨β, by simpa [h, inv_div] using hβ⟩
  choose S M e hM using fun β => w444007 h (hc β)
  refine ⟨Finset.univ.biUnion S, 1 + ∑ β, M β, ∑ β, e β, Nat.le_add_right 1 _,
    fun F _ z hfA w794279 hgA hSA w => ?_⟩
  set E := ∑ β, e β
  set P := ∏ a ∈ Finset.univ.biUnion S, max 1 (w (z.val (algebraMap k K a)))
  have hP : 1 ≤ P ^ E := one_le_pow₀ (w985024 z w _)
  have w790002 : 0 ≤ P ^ E := zero_le_one.trans hP
  have w487440 : ∀ β, (∏ a ∈ S β, max 1 (w (z.val (algebraMap k K a)))) ^ e β ≤ P ^ E := fun β =>
    w691141 z w (Finset.subset_biUnion_of_mem S (Finset.mem_univ β))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
  have w147219 : ∀ β, h β ∈ z.A := fun β => by simpa [h, div_eq_mul_inv] using mul_mem (hgA β) w794279
  have w294705 : ∀ β, ∀ a ∈ S β, algebraMap k K a ∈ z.A := fun β a ha =>
    hSA a (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ β, ha⟩)
  set T := ⨆ β, w (z.val (g β))
  have w060250 : ∀ β, w (z.val (g β)) ≤ T := fun β =>
    le_ciSup (f := fun β => w (z.val (g β))) (Finite.bddAbove_range _) β
  have hT : 0 ≤ T := Real.iSup_nonneg fun β => w.nonneg _
  have hM1 : (1 : ℝ) ≤ ((1 + ∑ β, M β : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 1 _
  have hM' : ((∑ β, M β : ℕ) : ℝ) ≤ ((1 + ∑ β, M β : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left _ _
  rcases le_or_gt (w (z.val f)) T with hle | hlt
  · have h1 : T ≤ P ^ E * T := le_mul_of_one_le_left hT hP
    refine ⟨hle.trans (h1.trans ?_), fun _ => hle.trans h1⟩
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg w790002 hT) hM1
  have ha : 0 < w (z.val f) := w.pos (w726078.v422543 z hfA w794279 hf)
  have hw1 : ∀ β, w (z.val (h β)) ≤ 1 := by
    intro β
    rw [show h β = g β * f⁻¹ from div_eq_mul_inv _ _, w494146.v939105 z (hgA β) w794279,
      w726078.v122144 z hfA w794279, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one ha]
    exact (w060250 β).trans hlt.le
  have hK : f = ∑ β, c β * g β := by
    have hhf : ∀ β, h β * f = g β := fun β => div_mul_cancel₀ (g β) hf
    calc f = f * ∑ β, c β * h β := by rw [hsum, mul_one]
      _ = ∑ β, c β * (h β * f) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      _ = _ := by simp only [hhf]
  have w970366 : ∀ β, c β ∈ z.A := fun β => (hM β F z w w147219 (w294705 β) hw1).1
  have w036682 : z.val f = ∑ β, z.val (c β) * z.val (g β) := by
    rw [hK, w494146.v082918 z _ _ fun β => mul_mem (w970366 β) (hgA β)]
    exact Finset.sum_congr rfl fun β _ => w494146.v939105 z (w970366 β) (hgA β)
  refine ⟨?_, fun hn => ?_⟩
  · rw [w036682]
    calc w (∑ β, z.val (c β) * z.val (g β)) ≤ ∑ β, w (z.val (c β) * z.val (g β)) := w.sum_le _ _
      _ ≤ ∑ β, (M β : ℝ) * P ^ E * T := Finset.sum_le_sum fun β _ => by
        rw [map_mul]
        exact mul_le_mul ((hM β F z w w147219 (w294705 β) hw1).2.1.trans
          (mul_le_mul_of_nonneg_left (w487440 β) (Nat.cast_nonneg _))) (w060250 β) (w.nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) w790002)
      _ = ((∑ β, M β : ℕ) : ℝ) * P ^ E * T := by rw [← Finset.sum_mul, ← Finset.sum_mul]; push_cast; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM' w790002) hT
  · rw [w036682]
    refine w795075 hn _ _ (mul_nonneg w790002 hT) fun β _ => ?_
    rw [map_mul]
    exact mul_le_mul (((hM β F z w w147219 (w294705 β) hw1).2.2 hn).trans (w487440 β)) (w060250 β) (w.nonneg _) w790002

end w439130.w733592.w206183
