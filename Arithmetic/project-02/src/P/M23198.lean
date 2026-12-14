import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w006554

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def v640107 (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (hV : w165908 b V) :
    ValuationSubring F where
  carrier := {f | ∃ c : Ω, c ≠ 0 ∧ algebraMap Ω F c * f ∈ V}
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have e : algebraMap Ω F (c * c') * (f * g) =
        (algebraMap Ω F c * f) * (algebraMap Ω F c' * g) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hf hg
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    have key : ∀ (f g : F) (c c' : Ω), c ≠ 0 → c' ≠ 0 → b c ≤ b c' →
        algebraMap Ω F c * f ∈ V → algebraMap Ω F c' * g ∈ V →
          algebraMap Ω F c * (f + g) ∈ V := by
      intro f g c c' hc hc' hle hf hg
      have hq : algebraMap Ω F (c / c') ∈ V := hV _ (by
        rw [map_div₀]
        exact div_le_one_of_le₀ hle (by positivity))
      have e : algebraMap Ω F (c / c') * algebraMap Ω F c' = algebraMap Ω F c := by
        rw [← map_mul, div_mul_cancel₀ c hc']
      have hg' : algebraMap Ω F c * g ∈ V := by
        rw [← e, mul_assoc]
        exact mul_mem hq hg
      rw [mul_add]
      exact add_mem hf hg'
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    rcases le_total (b c) (b c') with hle | hle
    · exact ⟨c, hc, key f g c c' hc hc' hle hf hg⟩
    · refine ⟨c', hc', ?_⟩
      rw [add_comm]
      exact key g f c' c hc' hc hle hg hf
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro f ⟨c, hc, hf⟩
    exact ⟨c, hc, by rw [mul_neg]; exact neg_mem hf⟩
  mem_or_inv_mem' := by
    intro f
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨1, one_ne_zero, by simpa using h⟩
    · exact Or.inr ⟨1, one_ne_zero, by simpa using h⟩

def w373349 {S : w753444 L} (M : w289150 Ω F S) (i : S.ι) (b : Valuation Ω ℝ≥0)
    (hM : w398337 b M.tow815563) (V : ValuationSubring F) (hle : ∀ f ∈ V, M.v i f ≤ 1) :
    ValuationSubring (S.K i) where
  carrier := M.red i '' (V : Set F)
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_mem hf hg, hM.w574632 i f g (hle f hf) (hle g hg)⟩
  one_mem' := ⟨1, V.one_mem, hM.w668737 i⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_mem hf hg, hM.w315292 i f g (hle f hf) (hle g hg)⟩
  zero_mem' := ⟨0, V.zero_mem, hM.w239868 i⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, neg_mem hf, hM.w241795 (hle f hf)⟩
  mem_or_inv_mem' := by
    intro y
    obtain ⟨f, hf1, rfl⟩ := hM.w429765 i y
    by_cases h0 : M.red i f = 0
    · exact Or.inl ⟨0, V.zero_mem, by rw [hM.w239868 i, h0]⟩
    have w573381 : M.v i f = 1 := (hM.w978195 hf1).2 h0
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨f, h, rfl⟩
    · exact Or.inr ⟨f⁻¹, h, hM.w675989 w573381⟩

variable [w030724 Ω F] {t : Ω}

theorem w622756 (k : w032377) (h : v696127 L t) (X : Frame Ω F) {b : w267866 L t} {S : w753444 L}
    {M : w289150 Ω F S} (hM : w690427 b.1 M) {V : ValuationSubring F} (hV : w165908 b.1 V)
    (x : w877358 Ω F) (hx : ∀ g, x.v494659 1 g → g ∈ V) : ∀ a ∈ M.v129527 (M.sp x), a ∈ V := by
  intro a ha
  have hx0 : x.v494659 0 a := ha.1 x (M.w827493 x)
  have h1 := x.w424189 k.w482450 hx0
  have w573381 := ((k.v034729 h X hM).value (M.sp x) a ha).2 x (M.w827493 x)
  have hb : b.1 (x.val a) ≤ 1 := (k.v830802 h b).w105734 w573381
  have e : a = (a - algebraMap Ω F (x.val a)) + algebraMap Ω F (x.val a) := by ring
  rw [e]
  exact add_mem (hx _ h1) (hV _ hb)

theorem w034179 (k : w032377) (h : v696127 L t) (X : Frame Ω F) {b : w267866 L t} {S : w753444 L}
    {M : w289150 Ω F S} (hM : w690427 b.1 M) {V : ValuationSubring F} (hV : w165908 b.1 V) (i : S.ι)
    (hle : ∀ f ∈ V, M.v i f ≤ 1) (hlt : ∀ f, M.v i f < 1 → f ∈ V) :
    ∃ β, ∀ a ∈ M.v129527 β, a ∈ V := by
  have w509353 := hM.tow398337
  have key : ∀ a, M.v i a ≤ 1 → M.red i a ∈ w373349 M i b.1 w509353 V hle → a ∈ V := by
    rintro a ha ⟨f, hf, w741467⟩
    have hlt' : M.v i (a - f) < 1 := (w509353.w511416 ha (hle f hf)).1 w741467.symm
    have := add_mem (hlt _ hlt') hf
    simpa using this
  by_cases hT : w373349 M i b.1 w509353 V hle = ⊤
  · obtain ⟨P⟩ : Nonempty (w877358 L (S.K i)) := by
      have := k.w482450.w807625 L (S.K i)
      exact inferInstance
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    rw [hT]
    exact ValuationSubring.mem_top _
  · let P : w877358 L (S.K i) := ⟨w373349 M i b.1 w509353 V hle,
      fun c => ⟨_, hV _ ((k.v830802 h b).v159485 c), w509353.w369072 i c⟩, hT⟩
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    have h0 := ((k.v034729 h X hM).value ⟨i, P⟩ a ha).1
    exact (k.w482450.w130204 L (S.K i) P _).2 h0

end w006554

theorem w006554 : w921503 := by
  intro k hU hR _ L Ω F _ _ _ _ _ _ t h X b S M hM V hV
  by_cases w976298 : ∀ a : Ω, algebraMap Ω F a ∈ V
  · by_cases hT : V = ⊤
    · obtain ⟨i⟩ := S.pos
      obtain ⟨P⟩ : Nonempty (w877358 L (S.K i)) := by
        have := k.w482450.w807625 L (S.K i)
        exact inferInstance
      exact ⟨⟨i, P⟩, fun a _ => hT ▸ ValuationSubring.mem_top a⟩
    · let x : w877358 Ω F := ⟨V, w976298, hT⟩
      refine ⟨M.sp x, w006554.w622756 k h X hM hV x fun g hg => ?_⟩
      exact (k.w482450.w130204 Ω F x g).2 (x.w826404 (by norm_num) hg)
  have hiff : ∀ a, algebraMap Ω F a ∈ V ↔ b.1 a ≤ 1 :=
    ((hU L Ω t h F V).2 b hV).resolve_left w976298
  by_cases hW : w006554.v640107 b.1 V hV = ⊤
  · have w890153 : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V := fun f => by
      have hf : f ∈ w006554.v640107 b.1 V hV := hW ▸ ValuationSubring.mem_top f
      obtain ⟨c, hc, hcf⟩ := hf
      exact ⟨c, hc, by rwa [Algebra.smul_def]⟩
    obtain ⟨w, hw1, hw⟩ := hR L Ω F b.1 (k.v830802 h b) V hiff w890153
    obtain ⟨β, hβ⟩ := hM.centre w hw1
    rcases k.loc.inside L Ω F t h X b S M hM β w hw1 hβ with hw' | hw' | ⟨h1, h2⟩
    · rw [hw'] at hw
      exact w006554.w034179 k h X hM hV β.1 (fun f hf => (hw f).2 hf) (fun f hf => (hw f).1 hf)
    · rw [hw'] at hw
      exact w006554.w034179 k h X hM hV (S.w224517 β).1 (fun f hf => (hw f).2 hf)
        (fun f hf => (hw f).1 hf)
    · refine ⟨β, fun a ha => ?_⟩
      obtain ⟨e, he, a', ha', a'', ha'', rfl⟩ := (k.loc.split L Ω F t h X b S M hM β).2 a ha
      refine add_mem (add_mem (hV e he) ?_) ?_
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a' ha')) h1
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a'' ha'')) h2
  · have w441049 : ∀ c : Ω, algebraMap Ω F c ∈ w006554.v640107 b.1 V hV := by
      intro c
      by_cases hc : c = 0
      · rw [hc, map_zero]
        exact (w006554.v640107 b.1 V hV).zero_mem
      · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        exact V.one_mem
    let x : w877358 Ω F := ⟨w006554.v640107 b.1 V hV, w441049, hW⟩
    refine ⟨M.sp x, w006554.w622756 k h X hM hV x fun g hg => ?_⟩
    by_contra hg'
    have hg0 : g ≠ 0 := fun e => hg' (e ▸ V.zero_mem)
    have hinv : g⁻¹ ∈ V := (V.mem_or_inv_mem g).resolve_left hg'
    have hx : x.v494659 0 g⁻¹ := (k.w482450.w130204 Ω F x _).1 ⟨1, one_ne_zero, by simpa using hinv⟩
    rw [x.w428718 (inv_ne_zero hg0), x.w926864 k.w482450.w633397 hg0] at hx
    rw [x.w428718 hg0] at hg
    omega

end w439130.w893729.v084879
