module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace w552359
open Finset Filter Topology

variable {M : Type*} [Mul M] [One M]

structure Cone (c : M → ℝ) (C : Set (M → ℝ)) : Prop where
  closed : IsClosed C
  add : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C
  smul : ∀ f ∈ C, ∀ a : ℝ, 0 ≤ a → a • f ∈ C
  tr : ∀ f ∈ C, ∀ S, (fun U => f (S * U)) ∈ C
  comm : ∀ f ∈ C, ∀ S T U, f (S * (T * U)) = f (T * (S * U))
  one : ∀ f ∈ C, ∀ S, f (S * 1) = f S
  w236842 : ∀ f ∈ C, ∀ U, 0 ≤ f U ∧ f U ≤ c U * f 1

variable {c : M → ℝ} {C : Set (M → ℝ)}

lemma Cone.v600148 (h : Cone c C) : IsCompact {f ∈ C | f 1 = 1} :=
  (isCompact_univ_pi fun U => isCompact_Icc (a := 0) (b := c U)).of_isClosed_subset
    (h.closed.inter (isClosed_eq (continuous_apply 1) continuous_const)) (by
      intro f hf U _
      simpa [hf.2] using h.w236842 f hf.1 U)

lemma Cone.v036057 (h : Cone c C) (R : Set (ℝ × M × ℝ × M)) :
    Cone c {f ∈ C | ∀ r ∈ R, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} := by
  have hc : ∀ (r : ℝ × M × ℝ × M) U,
      IsClosed {f : M → ℝ | r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} :=
    fun r U => isClosed_le (by fun_prop) (by fun_prop)
  refine ⟨?_, fun f hf g hg => ⟨h.add f hf.1 g hg.1, fun r hr U => ?_⟩,
    fun f hf a ha => ⟨h.smul f hf.1 a ha, fun r hr U => ?_⟩,
    fun f hf S => ⟨h.tr f hf.1 S, fun r hr U => ?_⟩,
    fun f hf => h.comm f hf.1, fun f hf => h.one f hf.1, fun f hf => h.w236842 f hf.1⟩
  · convert h.closed.inter (isClosed_biInter fun r (_ : r ∈ R) => isClosed_iInter (hc r))
      using 1
    ext f; simp
  · simp only [Pi.add_apply]; linarith [hf.2 r hr U, hg.2 r hr U]
  · simp only [Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hf.2 r hr U) ha]
  · dsimp only; rw [h.comm f hf.1 S, h.comm f hf.1 S]; exact hf.2 r hr (S * U)

lemma Cone.v078602 (h : Cone c C) (p : ℕ → M → ℝ) (hp : ∀ n, p n ∈ C) (N : ℕ) :
    ∑ n ∈ range N, p n ∈ C := by
  induction N with
  | zero => simpa using h.smul _ (hp 0) 0 le_rfl
  | succ N ih => exact sum_range_succ p N ▸ h.add _ ih _ (hp N)

lemma Cone.v054060 (h : Cone c C) (R : Set (ℝ × M × ℝ × M)) (e : ℝ × M × ℝ × M → ℝ)
    (H : ∀ ε > 0, ∃ f ∈ C, 0 < f 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 + ε * e r * f 1) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 := by
  choose p w357838 hp1 w718960 using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  let q : ℕ → M → ℝ := fun n => (p n 1)⁻¹ • p n
  have w469301 : ∀ n, q n ∈ {f ∈ C | f 1 = 1} := fun n =>
    ⟨h.smul _ (w357838 n) _ (inv_nonneg.2 (hp1 n).le), by simp [q, (hp1 n).ne']⟩
  obtain ⟨g, ⟨w822889, hg1⟩, hg⟩ := h.v600148.ultrafilter_le_nhds ((Ultrafilter.of atTop).map q)
    (le_principal_iff.2 (mem_map.2 (univ_mem' w469301)))
  refine ⟨g, w822889, hg1, fun r hr => ?_⟩
  have hε := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left (Ultrafilter.of_le atTop)
  have hb := ((((continuous_apply r.2.2.2).tendsto g).comp hg).const_mul r.2.2.1).add
    (hε.mul_const (e r))
  rw [zero_mul, add_zero] at hb
  refine le_of_tendsto_of_tendsto' ((((continuous_apply r.2.1).tendsto g).comp hg).const_mul r.1)
    hb fun n => ?_
  have := mul_le_mul_of_nonneg_left (w718960 n r hr) (inv_nonneg.2 (hp1 n).le)
  simp only [q, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination this + (1 / ((n : ℝ) + 1) * e r) * inv_mul_cancel₀ (hp1 n).ne'

lemma Cone.w768470 (h : Cone c C) (S : M) {l : ℝ} (hl : 0 < l) {f} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ((∀ U, l * g U ≤ g (S * U)) ∨ ∀ U, g (S * U) ≤ l * g U) := by
  let p : ℕ → M → ℝ := fun n => n.rec f fun _ q => l⁻¹ • fun U => q (S * U)
  have hp0 : p 0 = f := rfl
  have w357838 : ∀ n, p n ∈ C := fun n => by
    induction n with
    | zero => exact hf
    | succ n ih => exact h.smul _ (h.tr _ ih S) _ (inv_nonneg.2 hl.le)
  have hrec : ∀ n U, p n (S * U) = l * p (n + 1) U := fun n U =>
    (mul_inv_cancel_left₀ hl.ne' _).symm
  have hf' : ∀ U, 0 ≤ f U ∧ f U ≤ c U := fun U => by simpa [h1] using h.w236842 f hf U
  have lc : ∀ U, 0 ≤ l * c U := fun U => mul_nonneg hl.le ((hf' U).1.trans (hf' U).2)
  have p0 := fun n U => (h.w236842 _ (w357838 n) U).1
  have w274198 : ∀ N U, (∑ n ∈ range N, p n) (S * U)
      = l * (∑ n ∈ range N, p n) U + l * p N U - l * f U := by
    intro N U
    have := sum_range_succ' (fun n => p n U) N
    simp only [sum_range_succ, hp0] at this
    simp only [Finset.sum_apply, hrec, ← mul_sum]
    linear_combination (-l) * this
  have hB1 : ∀ N, 1 ≤ (∑ n ∈ range (N + 1), p n) 1 := fun N => by
    rw [Finset.sum_apply, sum_range_succ', hp0, h1]
    linarith [sum_nonneg fun n (_ : n ∈ range N) => p0 (n + 1) 1]
  by_cases hs : ∀ η > 0, ∃ N, p (N + 1) 1 < η
  · refine (h.v054060 (Set.range fun U => (1, S * U, l, U)) (fun r => l * c r.2.2.2)
      fun ε hε => ?_).imp fun g ⟨hg, hg1, hR⟩ =>
        ⟨hg, hg1, Or.inr fun U => by simpa using hR _ (Set.mem_range_self U)⟩
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨_, h.v078602 p w357838 (N + 1), zero_lt_one.trans_le (hB1 N), ?_⟩
    rintro _ ⟨U, rfl⟩
    dsimp only
    linarith [w274198 (N + 1) U, mul_nonneg hl.le (hf' U).1,
      mul_le_mul_of_nonneg_left (h.w236842 _ (w357838 (N + 1)) U).2 hl.le,
      mul_le_mul_of_nonneg_left hN.le (lc U),
      mul_le_mul_of_nonneg_left (hB1 N) (mul_nonneg hε.le (lc U))]
  · push_neg at hs
    obtain ⟨η, hη, w101105⟩ := hs
    refine (h.v054060 (Set.range fun U => (l, U, 1, S * U)) (fun r => l * c r.2.1)
      fun ε hε => ?_).imp fun g ⟨hg, hg1, hR⟩ =>
        ⟨hg, hg1, Or.inl fun U => by simpa using hR _ (Set.mem_range_self U)⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ε * η))
    refine ⟨_, h.v078602 p w357838 (N + 1), zero_lt_one.trans_le (hB1 N), ?_⟩
    rintro _ ⟨U, rfl⟩
    dsimp only
    have hBN : (N : ℝ) * η ≤ (∑ n ∈ range (N + 1), p n) 1 := by
      rw [Finset.sum_apply, sum_range_succ']
      have := sum_le_sum fun n (_ : n ∈ range N) => w101105 n
      simp only [sum_const, card_range, nsmul_eq_mul] at this
      linarith [p0 0 1]
    have e1 : 1 ≤ ε * (∑ n ∈ range (N + 1), p n) 1 := by
      linarith [(div_le_iff₀ (mul_pos hε hη)).1 hN, mul_le_mul_of_nonneg_left hBN hε.le]
    linarith [w274198 (N + 1) U, mul_nonneg hl.le (p0 (N + 1) U),
      mul_le_mul_of_nonneg_left (hf' U).2 hl.le, mul_le_mul_of_nonneg_left e1 (lc U)]

theorem Cone.v490912 (h : Cone c C) {f} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ∀ S U, g (S * U) = g S * g U := by
  classical
  have one' : ∀ {D}, Cone c D → ∀ g ∈ D, ∀ U, g (1 * U) = g U :=
    fun hD g hg U => (hD.one _ (hD.tr g hg 1) U).symm.trans <| (hD.comm g hg 1 U 1).trans <|
      (hD.one _ (hD.tr g hg U) 1).trans (hD.one g hg U)
  let k : ℝ × M × ℝ × M → Set (M → ℝ) := fun r =>
    ⋂ U, {g | r.1 * g (r.2.1 * U) ≤ r.2.2.1 * g (r.2.2.2 * U)}
  let t : M × {l : ℝ // 0 < l} → Set (M → ℝ) := fun i =>
    k (i.2, 1, 1, i.1) ∪ k (1, i.1, i.2, 1)
  have fin : ∀ (s : Finset _) D, Cone c D →
      ∀ f ∈ D, f 1 = 1 → ({f ∈ D | f 1 = 1} ∩ ⋂ i ∈ s, t i).Nonempty := by
    intro s
    refine Finset.induction_on s (fun D _ f hf h1 => ⟨f, ⟨hf, h1⟩, by simp⟩) ?_
    intro i s _ ih D hD f hf h1
    obtain ⟨g₀, hg₀, w888823, hA⟩ := hD.w768470 i.1 i.2.2 hf h1
    have hA : g₀ ∈ t i := by simpa [t, k, one' hD g₀ hg₀] using hA
    obtain ⟨r, hr, hk⟩ : ∃ r, g₀ ∈ k r ∧ k r ⊆ t i :=
      hA.elim (⟨_, ·, Set.subset_union_left⟩) (⟨_, ·, Set.subset_union_right⟩)
    obtain ⟨g, ⟨⟨w003901, w783857⟩, hg1⟩, hgs⟩ := ih _ (hD.v036057 {r}) g₀ ⟨hg₀, by simpa [k] using hr⟩ w888823
    exact ⟨g, ⟨w003901, hg1⟩, Set.mem_iInter₂.2 fun j hj => (mem_insert.1 hj).elim
      (fun e => e ▸ hk (by simpa [k] using w783857)) (Set.mem_iInter₂.1 hgs j)⟩
  obtain ⟨g, ⟨w822889, hg1⟩, hgt⟩ := h.v600148.inter_iInter_nonempty t
    (fun i => (isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop)).union
      (isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop)))
    fun s => fin s C h f hf h1
  refine ⟨g, w822889, hg1, fun S U => ?_⟩
  have w586492 := fun V => (h.w236842 g w822889 V).1
  have A : ∀ l > 0, (l * g U ≤ g (S * U) ∧ l ≤ g S) ∨ (g (S * U) ≤ l * g U ∧ g S ≤ l) :=
    fun l hl => by
      have := Set.mem_iInter.1 hgt (S, ⟨l, hl⟩)
      simp [t, k, one' h g w822889] at this
      have := this.imp (fun h' => And.intro (h' U) (h' 1)) fun h' => And.intro (h' U) (h' 1)
      simpa [hg1, h.one g w822889 S] using this
  have w422028 : 0 < g U + 1 := by linarith [w586492 U]
  refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε => ?_ <;>
    obtain ⟨δ, w522544, w456419⟩ : ∃ δ > 0, δ * (g U + 1) = ε :=
      ⟨ε / (g U + 1), div_pos hε w422028, div_mul_cancel₀ _ w422028.ne'⟩
  · rcases A (g S + δ) (by linarith [w586492 S]) with ⟨-, h2⟩ | ⟨h2, -⟩
    · linarith
    · nlinarith [w586492 U]
  · by_cases hl : 0 < g S - δ
    · rcases A _ hl with ⟨h2, -⟩ | ⟨-, h2⟩
      · nlinarith [w586492 U]
      · linarith
    · nlinarith [w586492 U, w586492 (S * U), mul_le_mul_of_nonneg_right (not_lt.1 hl) (w586492 U)]

end w552359
