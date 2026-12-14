module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open scoped NNReal

namespace w519091

section Push

variable {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0)

open Classical in
def w726489 (y : ℂ) : ℝ≥0 := if h : ∃ a, ι a = y then w h.choose else 0

theorem w306172 (a : F) : w726489 ι w (ι a) = w a := by
  unfold w726489
  split_ifs with h
  · rw [ι.injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

end Push

variable {E : Type} [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0)

structure w403736 where
  K : Subfield ℂ
  f : ℂ → ℝ≥0
  w134655 : ∀ x, j x ∈ K
  w009996 : ∀ x, f (j x) = u x
  w559472 : f 0 = 0
  w529992 : f 1 = 1
  w186820 : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y
  w686981 : ∀ x ∈ K, ∀ y ∈ K, f (x + y) ≤ max (f x) (f y)

namespace w403736

variable {j u}

instance : Preorder (w403736 j u) where
  le a b := a.K ≤ b.K ∧ ∀ x ∈ a.K, a.f x = b.f x
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 hx))⟩

def v055553 (a : w403736 j u) : Valuation a.K ℝ≥0 where
  toFun x := a.f x
  map_zero' := a.w559472
  map_one' := a.w529992
  map_mul' x y := a.w186820 x x.2 y y.2
  map_add_le_max' x y := a.w686981 x x.2 y y.2

theorem v434659 (a : w403736 j u) (x : a.K) : a.v055553 x = a.f x := rfl

variable (j u) in
def w590999 {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0) (hj : ∀ x, ∃ a, ι a = j x)
    (hw : ∀ a x, ι a = j x → w a = u x) : w403736 j u where
  K := ι.fieldRange
  f := w726489 ι w
  w134655 x := ι.mem_fieldRange.mpr (hj x)
  w009996 x := by
    obtain ⟨a, ha⟩ := hj x
    rw [← ha, w306172]
    exact hw a x ha
  w559472 := by rw [← map_zero ι, w306172, map_zero]
  w529992 := by rw [← map_one ι, w306172, map_one]
  w186820 x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_mul, w306172, w306172, w306172, map_mul]
  w686981 x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_add, w306172, w306172, w306172]
    exact w.map_add a b

section Chain

variable (c : Set (w403736 j u)) (hc : IsChain (· ≤ ·) c) (w713276 : c.Nonempty)

open Classical in
def w652894 (y : ℂ) : ℝ≥0 := if h : ∃ a ∈ c, y ∈ a.K then h.choose.f y else 0

include hc

theorem w515458 {a : w403736 j u} (ha : a ∈ c) {y : ℂ} (hy : y ∈ a.K) : w652894 c y = a.f y := by
  unfold w652894
  split_ifs with h
  swap
  · exact absurd ⟨a, ha, hy⟩ h
  obtain ⟨hb, hyb⟩ := h.choose_spec
  rcases hc.total hb ha with hba | hab
  · exact hba.2 y hyb
  · exact (hab.2 y hy).symm

theorem w682131 {a b : w403736 j u} (ha : a ∈ c) (hb : b ∈ c) {x y : ℂ} (hx : x ∈ a.K)
    (hy : y ∈ b.K) : ∃ d ∈ c, x ∈ d.K ∧ y ∈ d.K := by
  rcases hc.total ha hb with hab | hba
  · exact ⟨b, hb, hab.1 hx, hy⟩
  · exact ⟨a, ha, hx, hba.1 hy⟩

include w713276

theorem w466436 {y : ℂ} : y ∈ ⨆ a : c, a.1.K ↔ ∃ a ∈ c, y ∈ a.K := by
  have := w713276.to_subtype
  rw [Subfield.mem_iSup_of_directed]
  · exact ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  · intro a b
    rcases hc.total a.2 b.2 with hab | hba
    · exact ⟨b, hab.1, le_rfl⟩
    · exact ⟨a, le_rfl, hba.1⟩

def w713239 : w403736 j u where
  K := ⨆ a : c, a.1.K
  f := w652894 c
  w134655 x := by
    obtain ⟨a, ha⟩ := w713276
    exact (w466436 c hc ⟨a, ha⟩).mpr ⟨a, ha, a.w134655 x⟩
  w009996 x := by
    obtain ⟨a, ha⟩ := w713276
    rw [w515458 c hc ha (a.w134655 x), a.w009996]
  w559472 := by
    obtain ⟨a, ha⟩ := w713276
    rw [w515458 c hc ha a.K.zero_mem, a.w559472]
  w529992 := by
    obtain ⟨a, ha⟩ := w713276
    rw [w515458 c hc ha a.K.one_mem, a.w529992]
  w186820 x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (w466436 c hc w713276).mp hx
    obtain ⟨b, hb, hyb⟩ := (w466436 c hc w713276).mp hy
    obtain ⟨d, hd, hxd, w590547⟩ := w682131 c hc ha hb hxa hyb
    rw [w515458 c hc hd (d.K.mul_mem hxd w590547), w515458 c hc hd hxd, w515458 c hc hd w590547]
    exact d.w186820 x hxd y w590547
  w686981 x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (w466436 c hc w713276).mp hx
    obtain ⟨b, hb, hyb⟩ := (w466436 c hc w713276).mp hy
    obtain ⟨d, hd, hxd, w590547⟩ := w682131 c hc ha hb hxa hyb
    rw [w515458 c hc hd (d.K.add_mem hxd w590547), w515458 c hc hd hxd, w515458 c hc hd w590547]
    exact d.w686981 x hxd y w590547

theorem w751505 {a : w403736 j u} (ha : a ∈ c) : a ≤ w713239 c hc w713276 :=
  ⟨fun _ hy => (w466436 c hc w713276).mpr ⟨a, ha, hy⟩, fun _ hy => (w515458 c hc ha hy).symm⟩

end Chain

theorem w517748 (k : w997902) (a : w403736 j u) (z : ℂ) :
    ∃ w : Valuation (IntermediateField.adjoin a.K {z}) ℝ≥0,
      ∀ x, w (algebraMap a.K (IntermediateField.adjoin a.K {z}) x) = a.v055553 x := by
  by_cases hz : IsAlgebraic a.K z
  · have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    exact k.w677284 _ _ a.v055553
  · let t : IntermediateField.adjoin a.K {z} := ⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩
    have hind : AlgebraicIndependent a.K fun _ : Fin 1 => t :=
      algebraicIndependent_unique_type_iff.mpr fun h => hz (h.algHom (IntermediateField.adjoin a.K {z}).val)
    have htop : IntermediateField.adjoin a.K (Set.range fun _ : Fin 1 => t) = ⊤ := by
      rw [Set.range_const]
      exact (IntermediateField.lift_inj _ _).mp
        (by rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top])
    obtain ⟨w, hw⟩ := k.w661326 _ _ 1 _ a.v055553 hind htop
    refine ⟨w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · classical
      have := hw (MvPolynomial.C x)
      rw [MvPolynomial.aeval_C, MvPolynomial.support_C] at this
      simpa [hx] using this

theorem w999715 (k : w997902) (a : w403736 j u) (z : ℂ) : ∃ b, a ≤ b ∧ z ∈ b.K := by
  obtain ⟨w, hw⟩ := w517748 k a z
  let L := IntermediateField.adjoin a.K {z}
  have w428092 (y : ℂ) (hy : y ∈ a.K) : algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩) = y := rfl
  refine ⟨w590999 j u (algebraMap L ℂ) w (fun x => ⟨_, w428092 _ (a.w134655 x)⟩) fun b x hb => ?_, ⟨fun y hy =>
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨_, w428092 y hy⟩, fun y hy => ?_⟩,
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩, rfl⟩⟩
  · rw [(algebraMap L ℂ).injective (hb.trans (w428092 _ (a.w134655 x)).symm), hw, v434659, a.w009996]
  · change a.f y = w726489 (algebraMap L ℂ) w (algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩))
    rw [w306172, hw, v434659]

end w403736

end w519091

open w519091 in
theorem w780631 : w997902 → w136300 := by
  intro k E _ j u
  have : Nonempty (w403736 j u) :=
    ⟨w403736.w590999 j u j u (fun x => ⟨x, rfl⟩) fun a x h => by rw [j.injective h]⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := w403736 j u) fun c hc w713276 =>
    ⟨w403736.w713239 c hc w713276, fun _ ha => w403736.w751505 c hc w713276 ha⟩
  have w264725 (z : ℂ) : z ∈ m.K := by
    obtain ⟨b, hmb, hz⟩ := w403736.w999715 k m z
    exact (hm hmb).1 hz
  exact ⟨{ toFun := m.f
           map_zero' := m.w559472
           map_one' := m.w529992
           map_mul' := fun x y => m.w186820 x (w264725 x) y (w264725 y)
           map_add_le_max' := fun x y => m.w686981 x (w264725 x) y (w264725 y) }, m.w009996⟩

end w439130.w611278.v274497
