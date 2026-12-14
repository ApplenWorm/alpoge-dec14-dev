module
public import P.M18644
public import P.M92575
public import P.M28054
public import P.M24690
public import P.M73641
public import P.M36623

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w047857.w823370

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w844571 {w : ℕ → ℤ} {B : w943200 p m} (h : X.w756613 w B) : X.w756613 (-w) B := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : B ≤ w777565 p m {l | (-k) l = w l} := by
    refine le_trans hk (w647857 ?_)
    intro l hl
    simp only [Set.mem_setOf_eq, Pi.neg_apply, Finsupp.coe_neg] at hl ⊢
    omega
  have h2 := h.2 (-k) hk'
  unfold w248723.w631435 at h2 ⊢
  have h3 := w248723.w526364 h2
  rwa [neg_neg] at h3

def w977485 (s : Finset ℕ) : w617383 p m := ∑ l ∈ s, (v663444 l : w617383 p m)

theorem w556735 {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : (w977485 s : w617383 p m) a = 1 := by
  unfold w977485
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply, ha]

theorem w385304 (s : Finset ℕ) : (w977485 s : w617383 p m) ∈ w777565 p m (s : Set ℕ) := by
  unfold w977485
  exact Submodule.sum_mem _ fun l hl => w344370 (Finset.mem_coe.2 hl)

theorem w143654 (s : Finset ℕ) (k : ℕ →₀ ℤ) : X.w756613 k (v657442 (w977485 s : w617383 p m)) := by
  have hB : (v657442 (w977485 s : w617383 p m)).FG := Submodule.fg_span_singleton _
  have hle : v657442 (w977485 s : w617383 p m) ≤ w777565 p m (s : Set ℕ) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (w385304 s)
  induction k using Finsupp.induction_linear with
  | zero =>
    exact w248723.w756613.w475112 hB (c := 0) (le_trans hle (w647857 fun l _ => by simp))
  | add f g hf hg =>
    have h := w248723.w756613.add hf hg
    rwa [← Finsupp.coe_add] at h
  | single a c =>
    by_cases ha : a ∈ s
    · have h1 : X.w756613 (Finsupp.single a (1 : ℤ)) (v657442 (w977485 s : w617383 p m)) :=
        w248723.w756613.w806026 hB (X.w717780 (w556735 ha))
      induction c using Int.induction_on with
      | zero => simpa using w248723.w756613.w475112 hB (w := (0 : ℕ → ℤ)) (c := 0) (le_trans hle (w647857 fun l _ => by simp))
      | succ n ih =>
        have h := w248723.w756613.add ih h1
        rwa [← Finsupp.coe_add, ← Finsupp.single_add] at h
      | pred n ih =>
        have h := w248723.w756613.add ih (w844571 X h1)
        rwa [← Finsupp.coe_neg, ← Finsupp.coe_add, ← Finsupp.single_neg, ← Finsupp.single_add,
          ← sub_eq_add_neg] at h
    · refine w248723.w756613.w475112 hB (c := 0) (le_trans hle (w647857 fun l hl => ?_))
      have hla : l ≠ a := fun e => ha (e ▸ Finset.mem_coe.1 hl)
      simp [Finsupp.single_apply, Ne.symm hla]

def w128203 (v : w617383 p m) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
  Finsupp.linearCombination (ZMod (p ^ (m + 1))) fun l => Finsupp.single l (v l)

theorem w046274 (v : w617383 p m) : w128203 v (w977485 v.support) = v := by
  unfold w128203 w977485
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.sum_single v

theorem w561822 (v : w617383 p m) (w : ℕ → ℤ) : w420888 (w128203 v) w w := by
  intro l
  unfold w128203
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.single_mem_supported _ _ (show l ∈ {l' | w l' = w l} from rfl)

theorem w100151 (v : w617383 p m) (k : ℕ →₀ ℤ) : X.w631435 k (v657442 v) := by
  have h := w248723.w756613.map (w143654 X v.support k) (w561822 v k)
  rw [Submodule.map_span, Set.image_singleton, w046274] at h
  exact w248723.w756613.w555182 h

theorem w598833 (k : ℕ →₀ ℤ) (w : w617383 p m) (j : ℕ) : w509634 (X.v945348 k) p fun _ (_ : Unit) => X.ζ (v642264 w j) := by
  have h := w100151 X ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • w) k
  unfold w248723.w631435 at h
  unfold v642264
  exact h

end w920300.w047857.w823370
