import Mathlib
import P.M30228
import P.M61628
import P.M03726
import P.M52450
import P.M83779
import P.M10402
import P.M04454

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem w439852 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ w502884 K M v α i → y ∈ w502884 K M v α j →
      x * y ∈ w502884 K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ w502884 K M v α j →
      v089970 K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ w502884 K M v α j ∧
          w225675 K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ w502884 K M v α j →
      w225675 K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ w502884 K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * v089970 K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ w502884 K M v α k → w - 1 ∈ w502884 K M v α j →
      z * w ∈ w502884 K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (w283728 α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, w107972⟩ : ∃ f : Additive (w925005 K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : w925005 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [w107972, w107972] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have w081924 : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [w107972, w107972, w107972]; rfl
  have w579418 : val 0 = 1 := by rw [w107972]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← w081924, neg_add_cancel, w579418]
  have w167269 : ∀ x, val x - 1 ∈ w502884 K M v α j := by
    intro x; rw [w107972]; exact (w484331 α hα c hmul j hj _).1 (Additive.toMul x).2
  have w062960 : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ w502884 K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using v593534 α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (w484331 α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [w107972]; exact IsUnit.unit_spec hu
  choose T hT using fun x => w062960 (v089970 K M (v.adicCompletion K) σ (val x)) (by
    rw [show v089970 K M (v.adicCompletion K) σ (val x) - 1 = v089970 K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact w521856 α σ j _ (w167269 x))
  let S : AddMonoid.End (Additive (w925005 K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, w579418, map_one])
      map_add' := fun x y => hinj (by rw [hT, w081924, w081924, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = v089970 K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = v089970 K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, v834731]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', w963817, ← ih, ← hS]
      rfl
  have w194011 : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, v089970 K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact w579418
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← w081924]
      rfl
  have hN : ∀ x, val (w413431.w917488 S (orderOf σ) x) = w225675 K M (v.adicCompletion K) (val x) := by
    intro x
    rw [w801692 σ hσ, ← w194011]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = v089970 K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨w946805, w636690⟩ : ∃ w946805 : ℕ → AddSubgroup (Additive (w925005 K M v α j)),
      ∀ r x, x ∈ w946805 r ↔ val x - 1 ∈ w502884 K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ w502884 K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ w502884 K M v α (j + r) := ha
          have hb' : val b - 1 ∈ w502884 K M v α (j + r) := hb
          show val (a + b) - 1 ∈ w502884 K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [w081924]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (w167269 b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ w502884 K M v α (j + r)
          rw [w579418, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ w502884 K M v α (j + r) := ha
          show val (-a) - 1 ∈ w502884 K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (w167269 (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have w462571 : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, v834731]
    rfl
  have hanti : ∀ r, w946805 (r + 1) ≤ w946805 r := by
    intro r x hx
    rw [w636690] at hx ⊢
    exact w283728 α (by push_cast; omega) hx
  have htop : w946805 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [w636690]; simpa using w167269 x
  have w936621 : ∀ r x, x ∈ w946805 r → S x ∈ w946805 r := by
    intro r x hx
    rw [w636690] at hx ⊢
    rw [hS1]; exact w521856 α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ w946805 r) → x = 0 := by
    intro x hx
    apply hinj
    rw [w579418]
    refine sub_eq_zero.1 (w960817 α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (w636690 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact w283728 α hk this
    · have := (w636690 (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (w925005 K M v α j), (∀ r, y r ∈ w946805 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ w946805 r := by
    intro y hy
    obtain ⟨s, hs⟩ := w790411 α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, w081924]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((w636690 r _).1 (hy r)) (w167269 _))
    have hs0 : s - 1 ∈ w502884 K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, w579418] using this
    obtain ⟨w986635, hsx⟩ := w062960 s hs0
    refine ⟨w986635, fun r => ?_⟩
    rw [w636690, sub_eq_add_neg w986635, w081924, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (w167269 _)
  have w904342 : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have w586492 : ∀ r x, x ∈ w946805 r → S x - x ∈ w946805 (r + 1) →
      ∃ y ∈ w946805 r, x - w413431.w917488 S (orderOf σ) y ∈ w946805 (r + 1) := by
    intro r x hx w507174
    rw [w636690] at hx w507174
    rw [hcast] at w507174
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : v089970 K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ w502884 K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), w081924, hS] at w507174
      have h1 : v089970 K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (v089970 K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(v089970 K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ w507174 (w167269 x)
    obtain ⟨b, hb, hab⟩ := w828995 α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ w502884 K M v α j := w283728 α (by omega) hb
    obtain ⟨y, hy⟩ := w062960 (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [w636690, hy]; simpa using hb
    · rw [w636690, hcast, sub_eq_add_neg x, w081924]
      have hq' := hneg (w413431.w917488 S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := w978348 α c hmul (j + r) hi b hb
      have h1 : val x * val (-w413431.w917488 S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ b) -
            (w225675 K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ b))) *
            val (-w413431.w917488 S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (w167269 _)
  have g1 : ∀ r x, x ∈ w946805 r → w413431.w917488 S (orderOf σ) x ∈ w946805 (r + 1) →
      ∃ y ∈ w946805 r, x - (y - S y) ∈ w946805 (r + 1) := by
    intro r x hx w374197
    rw [w636690] at hx w374197
    rw [hcast, hN] at w374197
    have hi : (c : ℤ) < j + r := by omega
    have hc := w978348 α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have w592256 : ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ (val x - 1) ∈ w502884 K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ (val x - 1) = (w225675 K M (v.adicCompletion K) (val x) - 1) -
          (w225675 K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem w374197 hc
    obtain ⟨b, hb, hab⟩ := w885325 α hα σ hσ (j + r) (val x - 1) hx w592256
    have hbj : b ∈ w502884 K M v α j := w283728 α (by omega) hb
    obtain ⟨y, hy⟩ := w062960 (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [w636690, hy]; simpa using hb
    · rw [w636690, hcast, show x - (y - S y) = x + S y + -y by abel, w081924, w081924, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have w359668 : v089970 K M (v.adicCompletion K) σ b ∈ w502884 K M v α (j + r) := w521856 α σ _ _ hb
      have w728137 : (val x - 1) * v089970 K M (v.adicCompletion K) σ b ∈ w502884 K M v α (j + r + 1) :=
        w283728 α (by omega) (hmul _ _ _ _ hx w359668)
      have h1 : val x * v089970 K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - v089970 K M (v.adicCompletion K) σ b)) + (val x - 1) * v089970 K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab w728137) (w167269 _)
  have hH := w091923 S (orderOf σ) w462571 w946805 hanti htop w936621 hsep hcomp w586492 g1
  have w446696 : ∀ x, S x = x → ∃ y, w413431.w917488 S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [w904342, hx, sub_self]
    have hsub : Subsingleton (w413431.v019152 S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (w413431.w917488 S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have w593734 : ∀ x, w413431.w917488 S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (w413431.w917488 S (orderOf σ)).ker := by
      show w413431.w917488 S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (w413431.w881043 S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (w413431.w917488 S (orderOf σ)).ker) :
        (w413431.w917488 S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (w413431.w917488 S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← w904342]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu w254702 => ?_⟩
  · obtain ⟨x, hx⟩ := w062960 u hu
    obtain ⟨y, hy⟩ := w446696 x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : w925005 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← w107972]; exact w167269 y, ?_⟩
    rw [← w107972, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := w062960 u hu
    obtain ⟨y, hy⟩ := w593734 x (hinj (by rw [hN, hx, w579418]; exact w254702))
    refine ⟨((Additive.toMul y : w925005 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← w107972]; exact w167269 y, ?_⟩
    rw [← w107972, ← hx, ← hS, ← w081924, ← hy, sub_add_cancel]


end v349236

end w836705

end w507089

end v648205
