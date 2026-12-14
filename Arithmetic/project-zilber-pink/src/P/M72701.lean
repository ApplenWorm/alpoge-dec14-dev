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

theorem w767388.mono {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} {ε ε' : ℝ} (h : w767388 x f 𝔟 ε) (le : ε ≤ ε') :
    w767388 x f 𝔟 ε' :=
  ⟨h.fin, h.w305471.trans le, by linarith [h.dg]⟩

theorem w767388.pull {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w767388 x f 𝔟 ε) :
    w767388 x (f + 1) (𝔟.pull Λ) ε := by
  refine ⟨(𝔟.w101167 Λ).2.1.2 h.fin, by rw [w775528.w927745]; exact h.w305471, le_of_eq_of_le ?_ h.dg⟩
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  rw [(𝔟.w101167 Λ).2.2, show ((Λ.Q (f + 1) : ℝ≥0) : ℝ) =
      Λ.q * Λ.Q f by simp [w143928.Q, pow_succ, mul_comm],
    mul_div_mul_left _ _ hq.ne']

private theorem w963854 {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} (h : 𝔟.w015542) {ε : ℝ} :
    v560712 x (w775528.gen Λ f 𝔟 h) ≤ ε ↔ w623087 Λ x.1 f 𝔟 ε :=
  (w775528.w898529 _ _ ε).trans ⟨fun H => ⟨h, H⟩, fun H => H.2⟩

theorem w691821 {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, w767388 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, hn, hd⟩ := w775528.w409602 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  induction f, hf using Nat.le_induction with
  | base => exact ⟨𝔟, hn.1, (w963854 hn.1).2 hn, hd⟩
  | succ f _ ih => obtain ⟨𝔠, h⟩ := ih; exact ⟨_, h.pull⟩

omit [Infinite K] in
theorem w858455 (f : ℕ) (S : M.Sub Unit) (h) : (w775528.gen Λ f (w657597.const S) h).1 = fun _ => S :=
  funext fun _ => w657597.w166962 S _

theorem w855094 (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    w767388 (w775528.w220534 Λ S) f (w657597.const S) ε := by
  refine ⟨(w657597.w079396 S).1, ?_, ?_⟩
  · rw [show w775528.gen Λ f _ _ = w775528.w220534 Λ S from w775528.ext fun s => congrFun (w858455 f S _) s, w445792]
    exact hε
  · rw [(w657597.w079396 S).2, zero_div]
    exact add_nonneg ENNReal.toReal_nonneg hε

theorem w016118 {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.w015542),
    v560712 x (w775528.gen Λ f 𝔡 h) ≤ η → x.v201174.toReal - ε ≤ 𝔡.v201174 / Λ.Q f := by
  by_cases h0 : x.v201174.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h0.trans (div_nonneg 𝔡.w609642 (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.v201174.toReal - ε) < x.v201174 := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  simp only [w775528.v201174, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  refine ⟨η, hη, fun f 𝔡 h hd => ?_⟩
  have := lt.trans_le (iInf_le_of_le f (iInf_le_of_le 𝔡 (iInf_le _ ((w963854 h).1 hd))))
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

private theorem w145433 {L : Type*} [Lattice L] [w919496 L] (a b c d : L) : v560712 (a ⊓ b) (c ⊓ d) ≤
    v560712 a c + v560712 b d := by
  have h := w899867 b d c
  rw [inf_comm b c, inf_comm d c] at h
  exact (w654087 _ (c ⊓ b) _).trans (add_le_add (w899867 a c b) h)

private theorem w153683 {L : Type*} [Lattice L] [w919496 L] (a b c d : L) : v560712 (a ⊔ b) (c ⊔ d) ≤
    v560712 a c + v560712 b d := by
  have h := w886451 b d c
  rw [sup_comm b c, sup_comm d c] at h
  exact (w654087 _ (c ⊔ b) _).trans (add_le_add (w886451 a c b) h)

theorem v230108 {x y : w775528 Λ M} (le : y ≤ x) (hx : x.v201174 ≠ ∞) (hy : y.v201174 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, w767388 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, w767388 y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := w016118 hx (ε := ε / 3) (by positivity)
  have h1 := min_le_left η (ε / 3)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (w691821 hy hδ).mono fun f ⟨w732310, h₀⟩ 𝔠
      hc => ⟨w732310.v467638 𝔠, w657597.v186788.2 fun e => inf_le_right,
    h₀.fin.v467638 hc.fin, ?_, ?_⟩⟩
  · have h := w145433 y x (w775528.gen Λ f w732310 h₀.fin) (w775528.gen Λ f 𝔠 hc.fin)
    rw [inf_eq_left.2 le, ← w775528.w044243 f h₀.fin hc.fin] at h
    linarith [h₀.w305471, hc.w305471]
  have join : v560712 x (w775528.gen Λ f (w732310.v769418 𝔠) (h₀.fin.v769418 hc.fin)) ≤ η := by
    have h := w153683 y x (w775528.gen Λ f w732310 h₀.fin) (w775528.gen Λ f 𝔠 hc.fin)
    rw [sup_eq_right.2 le, ← w775528.w537346 f h₀.fin hc.fin] at h
    linarith [h₀.w305471, hc.w305471]
  have w726233 := w657597.drop h₀.fin hc.fin ∅
  rw [Finset.sum_empty, add_zero] at w726233
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.w955518 f
  have key : (w732310.v467638 𝔠).v201174 / Λ.Q f ≤ w732310.v201174 / Λ.Q f + 𝔠.v201174 / Λ.Q f - (w732310.v769418 𝔠).v201174 / Λ.Q f := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  linarith [hx' f _ _ join, h₀.dg, hc.dg]

private theorem v413367 (s : Finset (w775528 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (w775528 Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z := by
  obtain ⟨m, hm, w159613⟩ := s.exists_min_image w775528.v857391 hs
  exact ⟨m, hm, fun z hz => (chain.total hm hz).elim id fun h => h.eq_or_lt.elim
      (fun e => e.symm.le)
    fun lt => absurd (w775528.w755407 lt) (not_lt.2 (w159613 z hz))⟩

theorem w697214 (s : Finset (w775528 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (w775528 Λ M)))
    (hs : ∀ x ∈ s, x.v201174 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : w775528 Λ M → w657597 M, MonotoneOn F s ∧
        ∀ x ∈ s, w767388 x f (F x) ε := by
  classical
  induction s using Finset.strongInduction generalizing ε with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | w713276
  · exact .of_forall
      fun _ => ⟨fun _ => w657597.const ⊥, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨y, hy, w630770⟩ := v413367 s chain w713276
  have tsub : s.erase y ⊂ s := Finset.erase_ssubset hy
  have w232476 : IsChain (· ≤ ·) ((s.erase y : Finset _) : Set (w775528 Λ M)) :=
    chain.mono (Finset.coe_subset.2 (Finset.erase_subset y s))
  have ht : ∀ x ∈ s.erase y, x.v201174 ≠ ∞ := fun x hx => hs x (Finset.mem_of_mem_erase hx)
  rcases (s.erase y).eq_empty_or_nonempty with w654577 | w185802
  · refine (w691821 (hs y hy) hε).mono fun f
      ⟨𝔟, w028456⟩ => ⟨fun _ => 𝔟, fun _ _ _ _ _ => le_rfl, fun x hx => ?_⟩
    obtain rfl : x = y := by_contra fun e => by simpa [w654577] using Finset.mem_erase.2 ⟨e, hx⟩
    exact w028456
  obtain ⟨m, hm, w120653⟩ := v413367 _ w232476 w185802
  obtain ⟨δ, hδ, ext⟩ := v230108 (w630770 m (Finset.mem_of_mem_erase hm)) (ht m hm) (hs y hy) hε
  refine ((ih _ tsub w232476 ht (lt_min hε hδ)).and ext).mono fun f ⟨⟨F, Fmono, w590683⟩, E⟩ => ?_
  obtain ⟨𝔟, w821183, w028456⟩ := E (F m) ((w590683 m hm).mono (min_le_right _ _))
  refine ⟨fun z => if z = y then 𝔟 else F z, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · by_cases ay : a = y <;> by_cases hby : b = y <;> simp only [ay, hby, ite_true, ite_false]
    · exact le_rfl
    · exact w821183.trans
        (Fmono hm (Finset.mem_erase.2 ⟨hby, hb⟩) (w120653 b (Finset.mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (w630770 a ha)) ay
    · exact Fmono (Finset.mem_erase.2 ⟨ay, ha⟩) (Finset.mem_erase.2 ⟨hby, hb⟩) hab
  · by_cases e : x = y
    · simp only [e, ite_true]; exact w028456
    · simp only [e, ite_false]; exact (w590683 x (Finset.mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)

omit [Infinite K] in
theorem w859788 (𝔟 : w657597 M) : 𝔟 ≤ w657597.const ⊤ :=
  w657597.v186788.2 fun e => by rw [w657597.w951173]; exact le_top
omit [Infinite K] in
theorem w995346 (𝔟 : w657597 M) : w657597.const ⊥ ≤ 𝔟 :=
  w657597.v186788.2 fun e => by rw [w657597.w068711]; exact bot_le

theorem w094008 (s : Finset (w775528 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (w775528 Λ M)))
    (hs : ∀ x ∈ s, x.v201174 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : w775528 Λ M →
        w657597 M, MonotoneOn F s ∧
      (∀ x ∈ s, w767388 x f (F x) ε) ∧ F ⊤ = w657597.const ⊤ ∧ F ⊥ = w657597.const ⊥ := by
  classical
  have tb : (⊤ : w775528 Λ M) = ⊥ → w657597.const (⊤ : M.Sub Unit) = w657597.const ⊥ :=
      fun e => congrArg w657597.const (by
    rw [← w775528.w040380 (Λ := Λ) OnePoint.infty, e, w775528.w402748])
  refine (w697214 s chain hs hε).mono fun f ⟨F, Fmono, w590683⟩ =>
    ⟨fun z => if z = ⊤ then w657597.const ⊤ else if z =
        ⊥ then w657597.const ⊥ else F z, fun a ha b hb hab => ?_,
      fun x hx => ?_, by simp, ?_⟩
  ·
    dsimp only
    split_ifs <;> first | exact w859788 _ | exact w995346 _ | exact Fmono ha hb hab |
        simp_all
  · dsimp only
    split_ifs with w541791 w698452
    · rw [w541791, ← w775528.w070763]; exact w855094 f ⊤ hε.le
    · rw [w698452, ← w775528.w985357]; exact w855094 f ⊥ hε.le
    · exact w590683 x hx
  · by_cases h : (⊥ : w775528 Λ M) = ⊤
    · simp only [h, ite_true]; exact tb h.symm
    · simp only [h, ite_false, ite_true]

end w912438
end w904492
end w357961
