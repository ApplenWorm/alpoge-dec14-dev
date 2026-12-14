module
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.v651840

namespace w267866
variable {K : Type} [Field K] (σ : w267866 K)

theorem w557432 {g : K} (hg : g ∈ σ.z.A) : σ.z.val g = σ.z.φ ⟨g, hg⟩ := by
  simp only [v294081.val, hg, ↓reduceDIte]

theorem w065116 (g : K) : 0 ≤ σ.size g := σ.w.nonneg _

theorem w300192 : 0 < σ.μ := lt_of_lt_of_le one_pos σ.one_le

theorem v247258 : σ.size 0 = 0 := by
  rw [size, σ.w557432 σ.z.A.zero_mem]
  show σ.w (σ.z.φ 0) = 0
  rw [map_zero, map_zero]

theorem v826187 : σ.size 1 = 1 := by
  rw [size, σ.w557432 σ.z.A.one_mem]
  show σ.w (σ.z.φ 1) = 1
  rw [map_one, map_one]

theorem w838423 {a b : K} (ha : a ∈ σ.z.A) (hb : b ∈ σ.z.A) : σ.size (a * b) = σ.size a * σ.size b := by
  rw [size, size, size, σ.w557432 ha, σ.w557432 hb, σ.w557432 (σ.z.A.mul_mem ha hb), ← map_mul σ.w,
    ← map_mul σ.z.φ]
  rfl

theorem w445156 {a b : K} (ha : a ∈ σ.z.A) (hb : b ∈ σ.z.A) :
    σ.size (a + b) ≤ σ.μ * max (σ.size a) (σ.size b) := by
  have h : σ.z.val (a + b) = σ.z.val a + σ.z.val b := by
    rw [σ.w557432 ha, σ.w557432 hb, σ.w557432 (σ.z.A.add_mem ha hb), ← map_add]
    rfl
  rw [size, h]
  exact σ.add_le _ _

theorem w745277 {a : K} (ha : a ∈ σ.z.A) : σ.size (-a) = σ.size a := by
  have h : σ.z.val (-a) = -σ.z.val a := by
    rw [σ.w557432 ha, σ.w557432 (σ.z.A.neg_mem ha), ← map_neg]
    rfl
  rw [size, size, h, AbsoluteValue.map_neg]

theorem w714121 {g : K} (hg : g ≠ 0) (h₁ : g ∈ σ.z.A) (h₂ : g⁻¹ ∈ σ.z.A) :
    σ.size g * σ.size g⁻¹ = 1 := by
  rw [← σ.w838423 h₁ h₂, mul_inv_cancel₀ hg, σ.v826187]

end w267866

section Limit
variable {K ι : Type} [Field K] (U : Ultrafilter ι) (σ : ι → w267866 K) (hA : ∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A)

def w555737 : Subring K where
  carrier := {g | ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n}
  zero_mem' := ⟨0, Filter.Eventually.of_forall fun i => by rw [(σ i).v247258, pow_zero]; exact zero_le_one⟩
  one_mem' := ⟨0, Filter.Eventually.of_forall fun i => by rw [(σ i).v826187, pow_zero]⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    filter_upwards [hn, hm, hA a, hA b] with i h₁ h₂ ha hb
    rw [(σ i).w838423 ha hb, pow_add]
    exact mul_le_mul h₁ h₂ ((σ i).w065116 _) (pow_nonneg (σ i).w300192.le _)
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m + 1, ?_⟩
    filter_upwards [hn, hm, hA a, hA b] with i h₁ h₂ ha hb
    have hμ := (σ i).one_le
    calc (σ i).size (a + b) ≤ (σ i).μ * max ((σ i).size a) ((σ i).size b) := (σ i).w445156 ha hb
      _ ≤ (σ i).μ * (σ i).μ ^ max n m :=
        mul_le_mul_of_nonneg_left (max_le (h₁.trans (pow_le_pow_right₀ hμ (le_max_left n m)))
          (h₂.trans (pow_le_pow_right₀ hμ (le_max_right n m)))) (σ i).w300192.le
      _ = (σ i).μ ^ (max n m + 1) := by rw [pow_succ, mul_comm]
  neg_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by filter_upwards [hn, hA a] with i h ha; rwa [(σ i).w745277 ha]⟩

theorem w873520 {g : K} :
    g ∈ w555737 U σ hA ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n := Iff.rfl

theorem w744500 (g : K) : g ∈ w555737 U σ hA ∨ g⁻¹ ∈ w555737 U σ hA := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact Or.inl (w555737 U σ hA).zero_mem
  by_cases h : ∀ᶠ i in U, (σ i).size g ≤ 1
  · exact Or.inl ((w873520 U σ hA).2 ⟨0, by simpa only [pow_zero] using h⟩)
  · refine Or.inr ((w873520 U σ hA).2 ⟨0, ?_⟩)
    filter_upwards [U.eventually_not.2 h, hA g, hA g⁻¹] with i hi h₁ h₂
    have h₃ := (σ i).w714121 hg h₁ h₂
    have h₄ := (σ i).w065116 g⁻¹
    rw [pow_zero]
    rw [not_le] at hi
    nlinarith

def w294141 : ValuationSubring K :=
  ValuationSubring.ofSubring (w555737 U σ hA) (w744500 U σ hA)

theorem w695946 {g : K} :
    g ∈ w294141 U σ hA ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n :=
  ValuationSubring.mem_ofSubring _ _ _

theorem w216868 {g : K} (hg : g ≠ 0) :
    g⁻¹ ∉ w294141 U σ hA ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1 := by
  rw [w695946, not_exists]
  refine forall_congr' fun n => ?_
  rw [← Ultrafilter.eventually_not]
  refine Filter.eventually_congr ?_
  filter_upwards [hA g, hA g⁻¹] with i h₁ h₂
  have h := (σ i).w714121 hg h₁ h₂
  have hs : 0 < (σ i).size g := by
    rcases ((σ i).w065116 g).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h
      exact absurd h zero_ne_one
  rw [not_le, eq_inv_of_mul_eq_one_right h, ← one_div, lt_div_iff₀ hs]

end Limit

theorem w462093 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ≠ 0) :
    O.valuation x < 1 ↔ x⁻¹ ∉ O := by
  rw [← not_le, Valuation.one_le_val_iff _ hx, ValuationSubring.valuation_le_one_iff]

theorem w909166 {K : Type} [Field K] (w848696 : ValuationSubring K) :
    ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K, algebraMap K _ g ∈ O ↔ g ∈ w848696 := by
  set f := algebraMap K (AlgebraicClosure K)
  obtain ⟨O, hO⟩ := (w848696.toLocalSubring.map f).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hO
  refine ⟨O, fun g => ⟨fun hg => ?_, fun hg => hle (Subring.mem_map.2 ⟨g, hg, rfl⟩)⟩⟩
  by_contra hg₀
  have w713276 : g ≠ 0 := by
    rintro rfl
    exact hg₀ w848696.zero_mem
  have hinv : g⁻¹ ∈ w848696 := (w848696.mem_or_inv_mem g).resolve_left hg₀
  let x : (w848696.toLocalSubring.map f).toSubring := ⟨f g⁻¹, Subring.mem_map.2 ⟨g⁻¹, hinv, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle x) := by
    refine IsUnit.of_mul_eq_one ⟨f g, hg⟩ (Subtype.ext ?_)
    show f g⁻¹ * f g = 1
    rw [← map_mul, inv_mul_cancel₀ w713276, map_one]
  obtain ⟨y, hy⟩ := (IsUnit.of_map (Subring.inclusion hle) x hu).exists_right_inv
  have h₁ : f g⁻¹ * (y : AlgebraicClosure K) = 1 := congrArg Subtype.val hy
  have h₂ : (y : AlgebraicClosure K) = f g := by
    rw [eq_inv_of_mul_eq_one_right h₁, map_inv₀, inv_inv]
  obtain ⟨z, hz, w931373⟩ := Subring.mem_map.1 y.2
  rw [h₂] at w931373
  exact hg₀ (f.injective w931373 ▸ hz)

theorem w128899 : w275202 := by
  intro K hK ι U σ hA
  obtain ⟨O, hO⟩ := w909166 (w294141 U σ hA)
  refine ⟨O, fun g => ⟨(hO g).trans (w695946 U σ hA), ?_⟩⟩
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero, map_zero]
    exact iff_of_true zero_lt_one fun n =>
      Filter.Eventually.of_forall fun i => by rw [(σ i).v247258, mul_zero]; exact zero_lt_one
  · rw [w462093 O ((map_ne_zero _).2 hg), ← map_inv₀, hO]
    exact w216868 U σ hA hg

end w439130.V.v651840
