module
public import P.M31310
public import P.M11189
public import P.M23106

@[expose] public section

noncomputable section

namespace w439130.w611278

variable {g M : ℕ}

private theorem w270107 {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (F : Finset (Submodule ℚ E)) (hV : V ≠ ⊥) (hF : ∀ U ∈ F, ¬ V ≤ U) :
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U := by
  classical
  let p : {U // U ∈ insert ⊥ F} → Submodule ℚ V := fun U => U.1.comap V.subtype
  have hp : ∀ U, p U ≠ ⊤ := by
    rintro ⟨U, hU⟩ h
    have hle : V ≤ U := Submodule.comap_subtype_eq_top.mp h
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hV (le_bot_iff.mp hle)
    · exact hF U hU hle
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun h0 => hx ⟨⊥, Finset.mem_insert_self _ _⟩ ?_,
    fun U hU hxU => hx ⟨U, Finset.mem_insert_of_mem hU⟩ hxU⟩
  change (x : E) ∈ (⊥ : Submodule ℚ E)
  rw [h0]
  exact Submodule.zero_mem _

private theorem w018888 (w062432 : w688208 g M) :
    ∃ σ₀ : w935068 g 2 → w935068 g M, w908040 σ₀ ∧ (w890875 M σ₀).1 ≠ 0 := by
  obtain ⟨t, ht⟩ := w208607 (g := g)
  obtain ⟨σ₀, w645331, w713276⟩ := w062432.2 _ ht
  obtain ⟨x, w972444, hx1⟩ := w959643 ht 1
  refine ⟨σ₀, w645331, fun h => w713276 ?_⟩
  have w573381 : w439130.w056416.w999892.v080867 x (w890875 M σ₀).1 = 0 := by rw [h, map_zero]
  have w728137 : (w890875 M σ₀).1 = ∏ s, w252331 M (σ₀ s) := by
    simp [w890875]
  rw [w728137, map_prod] at w573381
  rw [← w573381, w941579, ← w972444]
  refine Finset.prod_congr rfl fun s _ => ?_
  change _ = (w252331 M (σ₀ s)).1 x
  rw [w025360, hx1, one_mul]

theorem w466598.w583003 (hN2 : v276569.w338484) (w062432 : w688208 g M)
    (P : w466598 g M)
    (hQ : ∀ Q : Ideal P.ring, Q.IsPrime →
      (∀ σ, w908040 σ → ∀ x : P.ring,
        (x : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ).1 → x ∈ Q) →
      2 ≤ Q.height) :
    ∃ (σ₀ : w935068 g 2 → w935068 g M) (n₂ : (w935068 g 2 → w935068 g M) → ℤ),
      w908040 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → w908040 σ) ∧ (w890875 M σ₀).1 ≠ 0 ∧
      w692956 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
        (x₁ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 →
        (x₂ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) →
        IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂) := by
  classical
  have hmem : ∀ σ, algebraMap (w034115 g) (w951984 g) (w890875 M σ).1 ∈ P.ring := fun σ => by
    rw [← P.w423736 σ]
    exact P.w007966 _
  have : IsNoetherianRing P.ring := isNoetherianRing_of_fg ⟨Finset.univ.image P.w763552, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have : IsIntegrallyClosed P.ring := P.normal
  let χ : {σ : w935068 g 2 → w935068 g M // w908040 σ} → P.ring :=
    fun σ => ⟨_, hmem σ.1⟩
  obtain ⟨σ₀, w645331, h₀⟩ := w018888 (M := M) w062432
  have w460252 : ∀ i, χ i ∈ Submodule.span ℚ (Set.range χ) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have w549795 : χ ⟨σ₀, w645331⟩ ≠ 0 := by
    intro h
    apply h₀
    apply IsFractionRing.injective (w034115 g) (w951984 g)
    rw [map_zero]
    exact congrArg Subtype.val h
  have hprime : ∀ Q : Ideal P.ring, Q.IsPrime → Ideal.span (Set.range χ) ≤ Q → 2 ≤ Q.height := by
    intro Q hQp hle
    refine hQ Q hQp fun σ hσ x hx => ?_
    rw [show x = χ ⟨σ, hσ⟩ from Subtype.ext hx]
    exact hle (Ideal.subset_span ⟨_, rfl⟩)
  obtain ⟨F, w737560, hreg, -⟩ := hN2 ℚ P.ring χ hprime (χ ⟨σ₀, w645331⟩) (w460252 _) w549795
  obtain ⟨x, hxV, hx0, hxF⟩ := w270107 (Submodule.span ℚ (Set.range χ)) F
    (fun h => w549795 ((Submodule.mem_bot ℚ).mp (h ▸ w460252 _))) w737560
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  choose m hm using fun i => hb i (Finset.mem_univ i)
  have w055743 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  let n₂ : (w935068 g 2 → w935068 g M) → ℤ := fun σ =>
    if h : w908040 σ then m ⟨σ, h⟩ else 0
  let c : P.ring := ((b : ℤ) : ℚ) • x
  have w093242 : c ∈ Submodule.span ℚ (Set.range χ) := Submodule.smul_mem _ _ hxV
  have hcF : ∀ U ∈ F, c ∉ U := fun U hU hc => hxF U hU ((U.smul_mem_iff w055743).mp hc)
  have hc0 : c ≠ 0 := smul_ne_zero w055743 hx0
  have hmi : ∀ i, ((b : ℤ) : ℚ) * q i = (m i : ℚ) := fun i => by
    rw [← zsmul_eq_mul, ← hm i, eq_intCast]
  have e1 : (c : w951984 g) = ∑ i, ((m i : ℤ) : w951984 g) *
      algebraMap (w034115 g) (w951984 g) (w890875 M i.1).1 := by
    have hc : (c : w951984 g) = P.ring.val (∑ i, ((b : ℤ) : ℚ) • q i • χ i) := by
      rw [← Finset.smul_sum, hq]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, hmi, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  have e2 : algebraMap (w034115 g) (w951984 g) (w692956 M n₂) = ∑ i, ((m i : ℤ) : w951984 g) *
      algebraMap (w034115 g) (w951984 g) (w890875 M i.1).1 := by
    rw [w692956, map_sum, ← Fintype.sum_subtype_add_sum_subtype w908040]
    have hz : ∀ i : {σ // ¬ w908040 σ},
        algebraMap (w034115 g) (w951984 g) ((n₂ i.1 : w034115 g) * (w890875 M i.1).1) = 0 :=
      fun i => by rw [show n₂ i.1 = 0 from dite_eq_right_iff.mpr fun h => absurd h i.2, Int.cast_zero, zero_mul, map_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₂ i.1 = m i from dite_eq_left_of_eq_true (eq_true i.2), map_mul, map_intCast]
  have w621615 : (c : w951984 g) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) := e1.trans e2.symm
  refine ⟨σ₀, n₂, w645331, fun σ hσ => ?_, h₀, fun h => hc0 ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · by_contra hp
    exact hσ (by simp [n₂, hp])
  · apply Subtype.ext
    rw [w621615, h, map_zero]
    rfl
  · have e₁ : x₁ = χ ⟨σ₀, w645331⟩ := Subtype.ext h₁
    have e₂ : x₂ = c := Subtype.ext (h₂.trans w621615.symm)
    subst e₁ e₂
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isSMulRegular_algebraMap_iff _).mpr (hreg c w093242 hcF)

end w439130.w611278
