module
public import P.M41776

@[expose] public section

noncomputable section
namespace w439130.V.v665907
open NumberField Height Module w351061

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma w570976 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma w695033 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma w552000 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) w570976.le

private lemma w158926 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma w658758 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma w080101 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := w570976 (F := F)
  have h := logHeight₁_add_le x y
  rw [w695033] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma w212495 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma w120988 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma w644862 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, w158926, le_refl]
  | succ n ih =>
    push_cast
    have h := w080101 (n : F) 1
    rw [w658758] at h
    linarith

private lemma w602686 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact w644862 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, w120988]
    exact w644862 _

private lemma w080727 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := w748277 (r.num : F) (r.den : F)⁻¹
  rw [w212495] at h1
  have h2 := w602686 (F := F) r.num
  have h3 := w644862 (F := F) r.den
  linarith

end Height

section Value
variable {K F : Type} [Field K] [Field F]

private lemma w557432 (z : v294081 K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [v294081.val, hx]

private lemma v767216 (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]
  exact map_zero z.φ

private lemma v511997 (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem _)]
  exact map_one z.φ

private lemma v854966 (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z (add_mem hx hy), w557432 z hx, w557432 z hy, ← map_add]
  rfl

private lemma v939105 (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy, ← map_mul]
  rfl

private lemma v122144 (z : v294081 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, v767216, inv_zero]
  · have h : z.val x * z.val x⁻¹ = 1 := by rw [← v939105 z hx hx', mul_inv_cancel₀ h0, v511997]
    exact (inv_eq_of_mul_eq_one_right h).symm

private lemma v009364 (z : v294081 K F) (n : ℕ) : z.val (n : K) = n := by
  rw [w557432 z (natCast_mem _ n)]
  have e : (⟨(n : K), natCast_mem _ n⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
  rw [e, map_natCast]

private lemma v245946 (z : v294081 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [w557432 z (intCast_mem _ a)]
  have e : (⟨(a : K), intCast_mem _ a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [e, map_intCast]

private lemma w221808 [CharZero K] [CharZero F] (z : v294081 K F) (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e1 := v939105 z hr (natCast_mem _ r.den)
  have e2 : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀]
    exact_mod_cast r.den_nz
  rw [e2, v245946, v009364] at e1
  have w694113 : (r : F) = r.num / r.den := Rat.cast_def r
  rw [w694113, eq_div_iff (by exact_mod_cast r.den_nz)]
  exact e1.symm

end Value

private theorem w555299 {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K) {f : K}
    (hf : f ∈ IntermediateField.adjoin ℚ (Set.range y)) :
    ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K F),
      (∀ g ∈ G, g ∈ z.A) → f ∈ z.A ∧ ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i))) := by
  classical
  have hS : ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K F), 0 ≤ ∑ i, ht (z.val (y i)) :=
    fun F _ _ z => Finset.sum_nonneg fun i _ => w552000 _
  have w463900 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨{y i}, 1, zero_le_one, fun F _ _ z hz => ⟨hz _ (Finset.mem_singleton_self _), ?_⟩⟩
    have h : ht (z.val (y i)) ≤ ∑ j, ht (z.val (y j)) :=
      Finset.single_le_sum (f := fun j => ht (z.val (y j))) (fun j _ => w552000 _) (Finset.mem_univ i)
    linarith
  | algebraMap r =>
    rw [eq_ratCast (algebraMap ℚ K) r]
    refine ⟨{(r : K)}, (r.num.natAbs + r.den) * Real.log 2, mul_nonneg (by positivity) w463900,
      fun F _ _ z hz => ⟨hz _ (Finset.mem_singleton_self _), ?_⟩⟩
    rw [w221808 z r (hz _ (Finset.mem_singleton_self _))]
    have h := w080727 (F := F) r
    have h' := hS F z
    have hc : 0 ≤ ((r.num.natAbs : ℝ) + r.den) * Real.log 2 := mul_nonneg (by positivity) w463900
    nlinarith [mul_nonneg hc h']
  | add x x' _ _ ih ih' =>
    obtain ⟨G, C, hC, h⟩ := ih
    obtain ⟨G', C', hC', h'⟩ := ih'
    refine ⟨G ∪ G', Real.log 2 + C + C', by linarith, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_union_left _ hg)
    obtain ⟨hx', b'⟩ := h' F z fun g hg => hz g (Finset.mem_union_right _ hg)
    refine ⟨add_mem hx hx', ?_⟩
    rw [v854966 z hx hx']
    have s := w080101 (z.val x) (z.val x')
    have h0 := hS F z
    nlinarith [mul_nonneg w463900 h0]
  | mul x x' _ _ ih ih' =>
    obtain ⟨G, C, hC, h⟩ := ih
    obtain ⟨G', C', hC', h'⟩ := ih'
    refine ⟨G ∪ G', C + C', by linarith, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_union_left _ hg)
    obtain ⟨hx', b'⟩ := h' F z fun g hg => hz g (Finset.mem_union_right _ hg)
    refine ⟨mul_mem hx hx', ?_⟩
    rw [v939105 z hx hx']
    have s := w748277 (z.val x) (z.val x')
    nlinarith
  | inv x _ ih =>
    obtain ⟨G, C, hC, h⟩ := ih
    refine ⟨insert x⁻¹ G, C, hC, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_insert_of_mem hg)
    have hx' := hz _ (Finset.mem_insert_self _ _)
    refine ⟨hx', ?_⟩
    rw [v122144 z hx hx', w212495]
    exact b

theorem w726772 : w260402 := by
  intro K _ _ τ _ y E hE
  classical
  choose G C hC h using fun f : E => w555299 y (hE f f.2)
  refine ⟨Finset.univ.biUnion G, ∑ f, C f, Finset.sum_nonneg fun f _ => hC f, ?_⟩
  intro F _ _ z hz f hf
  have hS : 0 ≤ 1 + ∑ i, ht (z.val (y i)) := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => w552000 (z.val (y i))
    linarith
  obtain ⟨-, b⟩ := h ⟨f, hf⟩ F z fun g hg => hz g (Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, hg⟩)
  calc ht (z.val f) ≤ C ⟨f, hf⟩ * (1 + ∑ i, ht (z.val (y i))) := b
    _ ≤ (∑ f, C f) * (1 + ∑ i, ht (z.val (y i))) :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun f _ => hC f) (Finset.mem_univ _)) hS

end w439130.V.v665907
