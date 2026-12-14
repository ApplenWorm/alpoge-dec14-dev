import P.M76444

noncomputable section

namespace w439130.w893729.v425721.w595488

open Filter
open scoped Pointwise

variable {K : Type} (τ : v359570 K)

theorem w621365 (S : Finset K) : 0 ≤ τ.v479243 S := by
  unfold v359570.v479243
  exact Real.iSup_nonneg fun _ => τ.v.nonneg _

theorem v304917 {S : Finset K} {a : K} (ha : a ∈ S) : τ.v (τ.φ a) ≤ τ.v479243 S := by
  unfold v359570.v479243
  exact le_ciSup (f := fun b : S => τ.v (τ.φ b)) (Set.finite_range _).bddAbove ⟨a, ha⟩

theorem v281426 {S : Finset K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ S, τ.v (τ.φ a) ≤ c) : τ.v479243 S ≤ c := by
  unfold v359570.v479243
  exact Real.iSup_le (fun a => h a a.2) hc

theorem v443853 : τ.v479243 ∅ = 0 :=
  le_antisymm (v281426 τ le_rfl fun a ha => absurd ha (Finset.notMem_empty a)) (w621365 τ _)

theorem v688826 {S : Finset K} (hS : S.Nonempty) : ∃ a ∈ S, τ.v479243 S = τ.v (τ.φ a) := by
  have : Nonempty S := hS.coe_sort
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b : S => τ.v (τ.φ b))
  exact ⟨a, a.2, ha.symm⟩

theorem v789672 [DecidableEq K] (S T : Finset K) : τ.v479243 (S ∪ T) = max (τ.v479243 S) (τ.v479243 T) := by
  apply le_antisymm
  · refine v281426 τ ((w621365 τ S).trans (le_max_left _ _)) fun a ha => ?_
    rcases Finset.mem_union.mp ha with h | h
    · exact (v304917 τ h).trans (le_max_left _ _)
    · exact (v304917 τ h).trans (le_max_right _ _)
  · exact max_le (v281426 τ (w621365 τ _) fun a ha => v304917 τ (Finset.mem_union_left T ha))
      (v281426 τ (w621365 τ _) fun a ha => v304917 τ (Finset.mem_union_right S ha))

theorem v609092 (a : K) : τ.v479243 {a} = τ.v (τ.φ a) :=
  le_antisymm (v281426 τ (τ.v.nonneg _) fun b hb => by rw [Finset.mem_singleton.mp hb])
    (v304917 τ (Finset.mem_singleton_self a))

theorem v044886 [Field K] [DecidableEq K] {S T : Finset K}
    (hm : ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b) : τ.v479243 (S * T) = τ.v479243 S * τ.v479243 T := by
  apply le_antisymm
  · refine v281426 τ (mul_nonneg (w621365 τ S) (w621365 τ T)) fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hc
    rw [hm a ha b hb, map_mul]
    exact mul_le_mul (v304917 τ ha) (v304917 τ hb) (τ.v.nonneg _) (w621365 τ S)
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [v443853, zero_mul]
      exact w621365 τ _
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [v443853, mul_zero]
      exact w621365 τ _
    obtain ⟨a, ha, w986238⟩ := v688826 τ hS
    obtain ⟨b, hb, w779527⟩ := v688826 τ hT
    rw [w986238, w779527, ← map_mul, ← hm a ha b hb]
    exact v304917 τ (Finset.mul_mem_mul ha hb)

theorem v373408 [Field K] {S : Finset K} (h0 : τ.φ 0 = 0) (w713276 : ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0) :
    0 < τ.v479243 S ↔ ∃ a ∈ S, a ≠ 0 := by
  constructor
  · intro hpos
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [v443853] at hpos
      exact absurd hpos (lt_irrefl 0)
    obtain ⟨a, ha, w986238⟩ := v688826 τ hS
    refine ⟨a, ha, fun h => ?_⟩
    rw [w986238, h, h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨a, ha, ha0⟩
    exact (τ.v.pos (w713276 a ha ha0)).trans_le (v304917 τ ha)

theorem w254328 [Field K] (S T : Finset K) :
    ∀ᶠ τ in gen K, ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  exact w142993.mul a b

theorem w226728 [Field K] (S : Finset K) : ∀ᶠ τ in gen K, ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0 := by
  rw [eventually_all_finset]
  intro a _
  by_cases ha : a = 0
  · exact .of_forall fun _ h => absurd ha h
  · exact (w142993.v915263 ha).mono fun _ h _ => h

end w439130.w893729.v425721.w595488

namespace w439130.w893729.v425721

open Filter
open scoped Classical Pointwise

theorem w283979 : w515864 := by
  intro K _ S T
  refine ⟨fun τ => ⟨w595488.w621365 τ S, w595488.v789672 τ S T,
    fun a ha => w595488.v304917 τ ha, w595488.v609092 τ, w595488.v688826 τ⟩, ?_⟩
  filter_upwards [w595488.w254328 S T, w142993.v665726, w595488.w226728 S] with τ hm h0 w713276
  exact ⟨w595488.v044886 τ hm, w595488.v373408 τ h0 w713276⟩

end w439130.w893729.v425721
