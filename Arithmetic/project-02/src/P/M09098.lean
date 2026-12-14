import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w540712

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def w499190 (h : v696127 L t) (s : Finset Ω) : v752461 L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ (s : Set Ω), by
    have := h.alg
    exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩

theorem w448511 (h : v696127 L t) {s : Finset Ω} {x : Ω} (hx : x ∈ s) : x ∈ (w499190 h s).1 :=
  IntermediateField.subset_adjoin _ _ hx

theorem w912113 (h : v696127 L t) {s : Finset Ω} {N : v752461 L t} (hs : ∀ x ∈ s, x ∈ N.1) :
    (w499190 h s).1 ≤ N.1 :=
  IntermediateField.adjoin_le_iff.mpr fun x hx => hs x hx

theorem w183966 (k : w032377) (h : v696127 L t) (N : v752461 L t) (π : w267866 L t → w877358 L N.1)
    (w472461 : ∀ b (a : N.1), w553964 (b.1 a) = (π b).v121985 a * b.v791575 N) [w030724 L N.1] (b : w267866 L t)
    (x : N.1) : x ∈ (π b).R ↔ b.1 x ≤ 1 := by
  rw [k.w482450.w130204 L N.1 (π b) x]
  unfold w877358.v494659
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : (x : Ω) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hb : 0 < b.1 (x : Ω) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).mpr hx'
  have hu := ((k.w453110 h).w405995 N b).1
  have hl := w472461 b x
  unfold w553964 at hl
  simp only [hx, false_or]
  have hb' : (0 : ℝ) < (b.1 (x : Ω) : ℝ) := by exact_mod_cast hb
  constructor
  · intro ho
    have h1 : (0 : ℝ) ≤ ((π b).v121985 x : ℝ) * b.v791575 N :=
      mul_nonneg (by exact_mod_cast ho) hu.le
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := by linarith
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := (Real.log_nonpos_iff hb'.le).mp h2
    exact_mod_cast h3
  · intro hle
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := (Real.log_nonpos_iff hb'.le).mpr h3
    have h1 : (0 : ℝ) ≤ ((π b).v121985 x : ℝ) * b.v791575 N := by linarith
    have h4 : (0 : ℝ) ≤ ((π b).v121985 x : ℝ) := nonneg_of_mul_nonneg_left h1 hu
    exact_mod_cast h4

theorem w086525 {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : w877358 k F)
    (hPQ : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases hPQ
  rfl

theorem w331133 (k : w032377) (h : v696127 L t) (N : v752461 L t) (b b' : w267866 L t)
    (w917417 : ∀ x ∈ N.1, b.1 x ≤ 1 ↔ b'.1 x ≤ 1) : w267866.w694117 N b b' := by
  obtain ⟨hc, π, -, hiff, w472461, -⟩ := (k.w453110 h).w683356 N
  have := hc
  rw [← hiff]
  apply w086525
  ext x
  rw [w183966 k h N π w472461, w183966 k h N π w472461]
  exact w917417 x x.2

theorem w551985 (k : w032377) (h : v696127 L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (N : v752461 L t) (a : Ω) (ha : a ∈ N.1)
    (w611282 : algebraMap Ω K a ∉ V) : ∃ b : w267866 L t, ∀ x ∈ N.1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  obtain ⟨hc, π, hsurj, -, w472461, -⟩ := (k.w453110 h).w683356 N
  have := hc
  let R : ValuationSubring N.1 := V.comap ((algebraMap Ω K).comp (algebraMap N.1 Ω))
  have hR : ∀ x : N.1, x ∈ R ↔ algebraMap Ω K x ∈ V := fun x => Iff.rfl
  let P : w877358 L N.1 :=
    { R := R
      w329091 := fun c => by
        rw [hR]
        exact hV c
      ne_top := fun htop => w611282 (by
        have : (⟨a, ha⟩ : N.1) ∈ R := by rw [htop]; exact ValuationSubring.mem_top _
        exact (hR _).mp this) }
  obtain ⟨b, hb⟩ := hsurj P
  refine ⟨b, fun x hx => ?_⟩
  have := w183966 k h N π w472461 b ⟨x, hx⟩
  rw [hb] at this
  exact this.symm.trans (hR ⟨x, hx⟩)

end w540712

namespace w540712

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w854561 (k : w032377) (h : v696127 L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (a : Ω) (w611282 : algebraMap Ω K a ∉ V) :
    ∃ b : w267866 L t, ∀ x, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  have hD : ∀ s : Finset Ω, ∃ b : w267866 L t,
      ∀ x ∈ (w499190 h (insert a s)).1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := fun s =>
    w551985 k h V hV _ a (w448511 h (Finset.mem_insert_self a s)) w611282
  choose B hB using hD
  let f : Ω → ℝ≥0 := fun x => (B {x}).1 x
  have hf : ∀ s x, x ∈ (w499190 h (insert a s)).1 → f x = (B s).1 x := by
    intro s x hx
    have hle : (w499190 h (insert a {x})).1 ≤ (w499190 h (insert a s)).1 := by
      apply w912113
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact w448511 h (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hy]
        exact hx
    have hs := w331133 k h (w499190 h (insert a {x})) (B {x}) (B s) fun y hy =>
      (hB {x} y hy).trans (hB s y (hle hy)).symm
    exact hs x (w448511 h (by simp))
  have w660186 : ∀ s x, x ∈ s → x ∈ (w499190 h (insert a s)).1 := fun s x hx =>
    w448511 h (Finset.mem_insert_of_mem hx)
  let v : Valuation Ω ℝ≥0 :=
    { toFun := f
      map_zero' := by
        show (B {0}).1 0 = 0
        exact map_zero _
      map_one' := by
        show (B {1}).1 1 = 1
        exact map_one _
      map_mul' := fun x y => by
        have hx := w660186 {x, y} x (by simp)
        have hy := w660186 {x, y} y (by simp)
        show f (x * y) = f x * f y
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x * y) (mul_mem hx hy), map_mul]
      map_add_le_max' := fun x y => by
        have hx := w660186 {x, y} x (by simp)
        have hy := w660186 {x, y} y (by simp)
        show f (x + y) ≤ max (f x) (f y)
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x + y) (add_mem hx hy)]
        exact Valuation.map_add _ _ _ }
  have w573381 : ∀ x, v x = f x := fun _ => rfl
  have hcst : ∀ (N : v752461 L t) (c : L), algebraMap L Ω c ∈ N.1 := fun N c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩
  have ht : ∀ N : v752461 L t, t ∈ N.1 := fun N =>
    N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have w217862 : (∀ c : L, c ≠ 0 → v (algebraMap L Ω c) = 1) ∧
      (w553964 (v t) = -1 ∨ ∃ c : L, w553964 (v (t - algebraMap L Ω c)) = 1) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [w573381, hf ∅ _ (hcst _ c)]
      exact (B ∅).2.1 c hc
    · have h2 := (B ∅).2.2
      rw [w573381, hf ∅ t (ht _)]
      simp only [w573381]
      rcases h2 with h2 | ⟨c, hc⟩
      · exact Or.inl h2
      · refine Or.inr ⟨c, ?_⟩
        rw [hf ∅ _ (sub_mem (ht _) (hcst _ c))]
        exact hc
  refine ⟨⟨v, w217862⟩, fun x => ?_⟩
  show f x ≤ 1 ↔ _
  exact hB {x} x (w660186 {x} x (by simp))

end w540712

theorem w540712 : w404925 := by
  intro k L Ω _ _ _ t h K _ _ V
  refine ⟨⟨fun hV => ?_, fun ⟨b, hb⟩ c => ?_⟩, fun b hb => ?_⟩
  · by_cases w264725 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · obtain ⟨b⟩ := k.w551985 h
      exact ⟨b, fun a _ => w264725 a⟩
    · push Not at w264725
      obtain ⟨a, w611282⟩ := w264725
      obtain ⟨b, hb⟩ := w540712.w854561 k h V hV a w611282
      exact ⟨b, fun x hx => (hb x).mp hx⟩
  · show algebraMap Ω K (algebraMap L Ω c) ∈ V
    apply hb
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  · by_cases w264725 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · exact Or.inl w264725
    refine Or.inr fun c => ⟨fun hc => ?_, hb c⟩
    by_contra hbc
    push Not at hbc
    apply w264725
    intro d
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hbc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b.1 d) hbc
    have hpos : 0 < b.1 c ^ n := pow_pos (lt_trans zero_lt_one hbc) n
    have hq : b.1 (d / c ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      exact (div_le_one₀ hpos).mpr hn.le
    have hd : d = c ^ n * (d / c ^ n) := by
      field_simp
    rw [hd, map_mul, map_pow]
    exact V.mul_mem _ _ (V.pow_mem hc n) (hb _ hq)

end w439130.w893729.v084879
