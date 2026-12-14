import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w246546

variable {F E : Type} [Field F] [Field E] [Algebra F w687479] [Algebra E w687479]

def v918387 (hFE : w231743 F ≤ w231743 E) (a : F) : E := (hFE _ ⟨a, rfl⟩ : w231743 E (up a)).choose

theorem w144714 (hFE : w231743 F ≤ w231743 E) (a : F) :
    algebraMap E w687479 (v918387 hFE a) = algebraMap F w687479 a :=
  (hFE _ ⟨a, rfl⟩ : w231743 E (up a)).choose_spec

def v602423 (hFE : w231743 F ≤ w231743 E) : F →+* E where
  toFun := v918387 hFE
  map_one' := (algebraMap E w687479).injective (by rw [w144714, map_one, map_one])
  map_mul' a b := (algebraMap E w687479).injective (by
    rw [map_mul, w144714, w144714, w144714, map_mul])
  map_zero' := (algebraMap E w687479).injective (by rw [w144714, map_zero, map_zero])
  map_add' a b := (algebraMap E w687479).injective (by
    rw [map_add, w144714, w144714, w144714, map_add])

theorem w122107 (hFE : w231743 F ≤ w231743 E) (a : F) : up (v602423 hFE a) = up a := w144714 hFE a

end w246546

theorem w246546 : w748449 := by
  intro w734784 hPL w361885 w351038 w251088 N₀ g ε hε
  obtain ⟨A, hA⟩ := w361885 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, ?_⟩
  intro F K _ _ _ _ _ _ C j w859525 n P X s b V w890316 w808183 w776924 h hh
  obtain ⟨f, Z, hf, w477261, hV⟩ := w776924
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f w808183 hf w477261
  obtain ⟨E, _, _, _, hFE, w459613⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', w833267, w800715⟩ := hZ' E hFE (fun a ha => w459613 a (by simp [ha])) T
  have w974735 := hV E T (fun a ha => w459613 a (by simp [ha]))
  let _ : Algebra F E := (w246546.v602423 hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := w246546.w122107 hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := w734784 F E C
  obtain ⟨j', w772293, w346542⟩ := w251088 F K C j w859525 n P w890316 E C' p hcomp hp
  have hXE : P.v542217 E X.x := by
    intro σ hσ
    apply w808183.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (w346542 _).1 hXE
  have hvol := (w351038 E K C' j' w772293 X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have w181343 : {y | P.v542217 E y} = Set.range j' := Set.ext w346542
  rw [w181343] at w833267
  have hle := hvol g f γ γ' w833267
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at w974735 w800715
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end w439130.w893729.w303889
