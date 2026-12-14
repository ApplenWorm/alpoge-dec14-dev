module

public import P.M74339

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w919496
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w912438

structure w767388 (x : w775528 Λ M) (f : ℕ) (𝔟 : w657597 M) (ε : ℝ) : Prop where
  fin : 𝔟.w015542
  w305471 : v560712 x (w775528.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.v201174 / Λ.Q f ≤ x.v201174.toReal + ε

theorem w767388.mono {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} {ε ε' : ℝ} (h : w767388 x f 𝔟 ε) (le : ε ≤ ε') : w767388 x f 𝔟 ε' :=
  ⟨h.fin, h.w305471.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem w767388.pull {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w767388 x f 𝔟 ε) : w767388 x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.w101167 Λ).2.1.2 h.fin
  w305471 := by rw [w775528.w927745 f h.fin]; exact h.w305471
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [w143928.Q, pow_succ']
    rw [(𝔟.w101167 Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem w691821 {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, w767388 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, w305471, dg⟩ := w775528.w409602 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, w305471.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (w775528.w898529 x (w775528.gen Λ f₀ 𝔟 w305471.1) ε).2 w305471.2

omit [Infinite K] in
theorem w858455 (f : ℕ) (S : M.Sub Unit) (h) : (w775528.gen Λ f (w657597.const S) h).1 = fun _ => S :=
  funext fun _ => w657597.w166962 S _

theorem w855094 (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : w767388 (w775528.w220534 Λ S) f (w657597.const S) ε where
  fin := (w657597.w079396 S).1
  w305471 := by rwa [show w775528.gen Λ f (w657597.const S) _ = w775528.w220534 Λ S from Subtype.ext (w858455 f S _), w445792]
  dg := by rw [(w657597.w079396 S).2, w775528.w537502]; simpa using hε

theorem w016118 {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.w015542),
    v560712 x (w775528.gen Λ f 𝔡 h) ≤ η → x.v201174.toReal - ε ≤ 𝔡.v201174 / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : w657597 M), 0 ≤ 𝔡.v201174 / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.w609642 (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.v201174.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.v201174.toReal - ε) < x.v201174 := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h w305471 => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (w775528.w898529 x (w775528.gen Λ f 𝔡 h) η).1 w305471⟩)

theorem v230108 {x y : w775528 Λ M} (le : y ≤ x) (hx : x.v201174 ≠ ∞) (hy : y.v201174 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, w767388 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, w767388 y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := w016118 hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (w691821 hy hδ).mono fun f ⟨𝔟, w028456⟩ 𝔠 w014629 => ?_⟩
  have both := w452387 y (w775528.gen Λ f 𝔟 w028456.fin) x (w775528.gen Λ f 𝔠 w014629.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← w775528.w044243, ← w775528.w537346] at both
  have w575121 := w028456.w305471
  have w380272 := w014629.w305471
  refine ⟨𝔟.v467638 𝔠, fun _ => inf_le_right, w028456.fin.v467638 w014629.fin, ?_, ?_⟩
  · linarith [w678893 x (w775528.gen Λ f (𝔟.v769418 𝔠) (w028456.fin.v769418 w014629.fin))]
  · have join := env f _ (w028456.fin.v769418 w014629.fin)
      (by linarith [w678893 y (w775528.gen Λ f (𝔟.v467638 𝔠) (w028456.fin.v467638 w014629.fin))])
    have sub := div_le_div_of_nonneg_right (w657597.drop w028456.fin w014629.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [w028456.dg, w014629.dg]

theorem w697214 (s : Finset (w775528 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (w775528 Λ M))) (hs : ∀ x ∈ s, x.v201174 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : w775528 Λ M → w657597 M, MonotoneOn F s ∧ ∀ x ∈ s, w767388 x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : w775528 Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => w657597.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.v201174 ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have w294019 : IsChain (· ≤ ·) (s : Set (w775528 Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (w088851 h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : w775528 Λ M, x.v201174 ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : w775528 Λ M → w657597 M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, w767388 x f (F x) δ) → ∃ 𝔠, w767388 x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨w775528.w220534 Λ ⊤, by simp [w775528.w537502], le_top.trans w775528.w070763.ge,
          fun f δ F hδ _ _ => ⟨_, w855094 f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := v230108 le hx (hs y (by simp)) hε
    filter_upwards [ext, ih w294019 hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, w014629, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, w228851, w028456⟩ := ext 𝔠 w014629
    have w570199 : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [w570199 b hb', Function.update_self]; exact w228851.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [w570199 a ha', w570199 b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [w570199 a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem w859788 (𝔟 : w657597 M) : 𝔟 ≤ w657597.const ⊤ := fun e => le_top.trans (w657597.w951173 e).ge
omit [Infinite K] in
theorem w995346 (𝔟 : w657597 M) : w657597.const ⊥ ≤ 𝔟 := fun e => (w657597.w068711 e).le.trans bot_le

theorem w094008 (s : Finset (w775528 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (w775528 Λ M)))
    (hs : ∀ x ∈ s, x.v201174 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : w775528 Λ M → w657597 M, MonotoneOn F s ∧
      (∀ x ∈ s, w767388 x f (F x) ε) ∧ F ⊤ = w657597.const ⊤ ∧ F ⊥ = w657597.const ⊥ := by
  classical
  filter_upwards [w697214 s chain hs hε] with f ⟨F, mono, good⟩
  let G : w775528 Λ M → w657597 M := fun x => if x = ⊤ ∨ x = ⊥ then w657597.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = w657597.const ⊤ := by simp [G, w775528.w040380]
  have bot : G ⊥ = w657597.const ⊥ := by simp [G, w775528.w402748]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact w859788 _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact w995346 _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← w775528.w070763]; exact w855094 f ⊤ hε.le
      · rw [bot, ← w775528.w985357]; exact w855094 f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end w912438
end w904492
end w357961
