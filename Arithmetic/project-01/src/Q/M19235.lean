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

lemma Cone.v600148 (h : Cone c C) : IsCompact {f ∈ C | f 1 = 1} := by
  refine (isCompact_univ_pi fun U => isCompact_Icc (a := (0:ℝ)) (b := c U)).of_isClosed_subset
    (h.closed.inter (isClosed_eq (continuous_apply 1) continuous_const)) ?_
  rintro f ⟨hf, h1⟩ U -
  have := h.w236842 f hf U
  rwa [h1, mul_one] at this

lemma Cone.v036057 (h : Cone c C) (R : Set (ℝ × M × ℝ × M)) :
    Cone c {f ∈ C | ∀ r ∈ R, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} where
  closed := h.closed.inter <| by
    show IsClosed {f : M → ℝ | ∀ r ∈ R, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun U =>
      isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨h.add f hf.1 g hg.1, fun r hr U => by
    have := hf.2 r hr U; have := hg.2 r hr U; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨h.smul f hf.1 a ha, fun r hr U => by
    have := mul_le_mul_of_nonneg_left (hf.2 r hr U) ha
    simp only [Pi.smul_apply, smul_eq_mul]; linarith⟩
  tr f hf S := ⟨h.tr f hf.1 S, fun r hr U => by
    show _ * f _ ≤ _ * f _
    rw [h.comm f hf.1 S, h.comm f hf.1 S]; exact hf.2 r hr _⟩
  comm f hf := h.comm f hf.1
  one f hf := h.one f hf.1
  w236842 f hf := h.w236842 f hf.1

lemma Cone.v078602 (h : Cone c C) (p : ℕ → M → ℝ) (hp : ∀ n, p n ∈ C) (N : ℕ) :
    ∑ n ∈ range N, p n ∈ C := by
  induction N with
  | zero => simpa using h.smul _ (hp 0) 0 le_rfl
  | succ N ih => rw [sum_range_succ]; exact h.add _ ih _ (hp N)

lemma Cone.v054060 (h : Cone c C) (R : Set (ℝ × M × ℝ × M)) (e : ℝ × M × ℝ × M → ℝ)
    (H : ∀ ε > 0, ∃ f ∈ C, 0 < f 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 + ε * e r * f 1) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 := by
  choose p hp h1 hR using fun n : ℕ => H (1 / ((n:ℝ) + 1)) (by positivity)
  let q : ℕ → M → ℝ := fun n => (p n 1)⁻¹ • p n
  have hq : ∀ n, q n ∈ {f ∈ C | f 1 = 1} := fun n =>
    ⟨h.smul _ (hp n) _ (inv_pos.2 (h1 n)).le, by simp [q, (h1 n).ne']⟩
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨f, hf, hl⟩ := h.v600148.ultrafilter_le_nhds (F.map q)
    (by simp only [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
        exact univ_mem' hq)
  refine ⟨f, hf.1, hf.2, fun r hr => ?_⟩
  have ht : ∀ U, Tendsto (fun n => q n U) F (𝓝 (f U)) := fun U =>
    ((continuous_apply U).tendsto f).comp hl
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) F (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have := le_of_tendsto_of_tendsto' ((ht r.2.1).const_mul r.1)
    (((ht r.2.2.2).const_mul r.2.2.1).add (h0.mul_const (e r))) fun n => by
      have := mul_le_mul_of_nonneg_left (hR n r hr) (inv_pos.2 (h1 n)).le
      have e1 : (p n 1)⁻¹ * p n 1 = 1 := inv_mul_cancel₀ (h1 n).ne'
      simp only [q, Pi.smul_apply, smul_eq_mul]
      linear_combination this + (1 / ((n:ℝ) + 1) * e r) * e1
  simpa using this

lemma Cone.w768470 (h : Cone c C) (S : M) {l : ℝ} (hl : 0 < l) {f} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ((∀ U, l * g U ≤ g (S * U)) ∨ ∀ U, g (S * U) ≤ l * g U) := by
  let p : ℕ → M → ℝ := fun n => n.rec f fun _ g => l⁻¹ • fun U => g (S * U)
  have hp : ∀ n, p n ∈ C := fun n => by
    induction n with
    | zero => exact hf
    | succ n ih => exact h.smul _ (h.tr _ ih S) _ (inv_pos.2 hl).le
  have key : ∀ N U, (∑ n ∈ range N, p n) (S * U) =
      l * (∑ n ∈ range N, p n) U + l * p N U - l * f U := fun N U => by
    induction N with
    | zero => simp [p]
    | succ N ih =>
      have : l * p (N + 1) U = p N (S * U) := by simp [p, hl.ne']
      simp only [sum_range_succ, Pi.add_apply, ih]; linarith
  have hB : ∀ N, 1 ≤ (∑ n ∈ range (N + 1), p n) 1 := fun N => by
    rw [sum_range_succ', Pi.add_apply]
    have := (h.w236842 _ (h.v078602 _ (fun n => hp (n + 1)) N) 1).1
    have e : p 0 1 = 1 := h1
    linarith
  have hc : ∀ U, 0 ≤ c U := fun U => by have := h.w236842 f hf U; rw [h1] at this; linarith
  by_cases hb : ∀ ε > 0, ∃ N, p (N + 1) 1 ≤ ε
  · obtain ⟨g, hg, g1, hR⟩ := h.v054060 {r | ∃ U, r = (1, S * U, l, U)} (fun r => l * c r.2.2.2)
      fun ε hε => by
        obtain ⟨N, hN⟩ := hb ε hε
        refine ⟨_, h.v078602 p hp (N + 1), by linarith [hB N], ?_⟩
        rintro _ ⟨U, rfl⟩
        simp only [key, one_mul]
        have a1 := mul_le_mul_of_nonneg_left ((h.w236842 _ (hp (N + 1)) U).2.trans
          (mul_le_mul_of_nonneg_left hN (hc U))) hl.le
        have a2 := mul_nonneg hl.le (h.w236842 f hf U).1
        have a3 := mul_le_mul_of_nonneg_left (hB N) (mul_nonneg hε.le (mul_nonneg hl.le (hc U)))
        linarith
    exact ⟨g, hg, g1, Or.inr fun U => by simpa using hR _ ⟨U, rfl⟩⟩
  · push Not at hb
    obtain ⟨η, hη, hb⟩ := hb
    have hB' : ∀ N : ℕ, N * η ≤ (∑ n ∈ range (N + 1), p n) 1 := fun N => by
      induction N with
      | zero => simpa using zero_le_one.trans (hB 0)
      | succ N ih => rw [sum_range_succ, Pi.add_apply]; push_cast; linarith [hb N]
    obtain ⟨g, hg, g1, hR⟩ := h.v054060 {r | ∃ U, r = (l, U, 1, S * U)} (fun r => l * c r.2.1)
      fun ε hε => by
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ε * η))
        rw [div_le_iff₀ (by positivity)] at hN
        refine ⟨_, h.v078602 p hp (N + 1), by linarith [hB N], ?_⟩
        rintro _ ⟨U, rfl⟩
        simp only [key, one_mul]
        have a1 := mul_nonneg hl.le (h.w236842 _ (hp (N + 1)) U).1
        have a2 := mul_le_mul_of_nonneg_left (h.w236842 f hf U).2 hl.le
        have a3 := mul_le_mul_of_nonneg_left (hB' N) (mul_nonneg hε.le (mul_nonneg hl.le (hc U)))
        have w560602 := mul_le_mul_of_nonneg_left hN (mul_nonneg hl.le (hc U))
        rw [h1] at a2
        linarith
    exact ⟨g, hg, g1, Or.inl fun U => by simpa using hR _ ⟨U, rfl⟩⟩

theorem Cone.v490912 (h : Cone c C) {f} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ∀ S U, g (S * U) = g S * g U := by
  classical
  have one' : ∀ {C}, Cone c C → ∀ g ∈ C, ∀ U, g (1 * U) = g U := fun h g hg U => by
    have := h.one _ (h.tr g hg 1) U
    rw [← this, h.comm g hg, h.one _ (h.tr g hg U) 1, h.one g hg]
  let t : M × Set.Ioi (0:ℝ) → Set (M → ℝ) := fun i =>
    {g | ∀ U, i.2 * g U ≤ g (i.1 * U)} ∪ {g | ∀ U, g (i.1 * U) ≤ i.2 * g U}
  have fin : ∀ (u : Finset (M × Set.Ioi (0:ℝ))) (C), Cone c C → ∀ f ∈ C, f 1 = 1 →
      ∃ g ∈ C, g 1 = 1 ∧ ∀ i ∈ u, g ∈ t i := fun u => by
    induction u using Finset.induction_on with
    | empty => exact fun C _ f hf h1 => ⟨f, hf, h1, by simp⟩
    | insert i u _ ih =>
      intro C h f hf h1
      obtain ⟨g, hg, g1, H | H⟩ := h.w768470 i.1 i.2.2 hf h1
      · obtain ⟨g', hg', w457809, H'⟩ := ih _ (h.v036057 {(i.2.1, 1, 1, i.1)}) g
          ⟨hg, by simpa [one' h g hg] using H⟩ g1
        exact ⟨g', hg'.1, w457809, forall_mem_insert _ _ _ |>.2 ⟨Or.inl fun U => by
          simpa [one' h g' hg'.1] using hg'.2 _ rfl U, H'⟩⟩
      · obtain ⟨g', hg', w457809, H'⟩ := ih _ (h.v036057 {(1, i.1, i.2.1, 1)}) g
          ⟨hg, by simpa [one' h g hg] using H⟩ g1
        exact ⟨g', hg'.1, w457809, forall_mem_insert _ _ _ |>.2 ⟨Or.inr fun U => by
          simpa [one' h g' hg'.1] using hg'.2 _ rfl U, H'⟩⟩
  obtain ⟨g, ⟨hg, g1⟩, H⟩ := h.v600148.inter_iInter_nonempty t
    (fun i => by
      simp only [t, Set.ofPred_forall]
      exact (isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop)).union
        (isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop)))
    fun u => by
      obtain ⟨g, hg, g1, H⟩ := fin u C h f hf h1
      exact ⟨g, ⟨hg, g1⟩, by simpa using H⟩
  rw [Set.mem_iInter] at H
  refine ⟨g, hg, g1, fun S U => ?_⟩
  have hS := (h.w236842 g hg S).1
  have hU := (h.w236842 g hg U).1
  have hSU := (h.w236842 g hg (S * U)).1
  have aux : ∀ ε > 0, ε / (g U + 1) * g U ≤ ε := fun ε hε => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · have hp : 0 < ε / (g U + 1) := by positivity
    rcases H (S, ⟨g S + ε / (g U + 1), by simp only [Set.mem_Ioi]; positivity⟩) with H | H
    · have := H 1
      simp only [g1, h.one g hg] at this; linarith
    · have := H U
      simp only at this; linarith [aux ε hε]
  · have hp : 0 < ε / (g U + 1) := by positivity
    by_cases hh : 0 < g S - ε / (g U + 1)
    · rcases H (S, ⟨g S - ε / (g U + 1), hh⟩) with H | H
      · have := H U
        simp only at this; linarith [aux ε hε]
      · have := H 1
        simp only [g1, h.one g hg] at this; linarith
    · have := mul_le_mul_of_nonneg_right (not_lt.1 hh) hU
      linarith [aux ε hε]

end w552359
