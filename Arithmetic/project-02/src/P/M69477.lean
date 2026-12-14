import P.M36406

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def w053154 (φ : w267866 L t → ℝ) (r : ℝ) : Prop := v114827 φ ∧ v463997 φ = r

namespace w053154

variable (h : w476863 L t) {φ ψ : w267866 L t → ℝ} {r r' : ℝ}
include h

theorem v665726 : w053154 (fun _ : w267866 L t => 0) 0 := ⟨w702783, h.w327158.v665726⟩

theorem add (a : w053154 φ r) (a' : w053154 ψ r') : w053154 (fun b => φ b + ψ b) (r + r') :=
  ⟨h.map₂ (· + ·) _ _ (by simp) a.1 a'.1, (h.w327158.add _ _ a.1 a'.1).trans (by rw [a.2, a'.2])⟩

theorem v305283 (c : ℝ) (a : w053154 φ r) : w053154 (fun b => c * φ b) (c * r) :=
  ⟨h.map₂ (fun x _ => c * x) _ _ (by simp) a.1 a.1, (h.w327158.smul c _ a.1).trans (by rw [a.2])⟩

theorem v972620 (c : ℝ) (a : w053154 φ r) : w053154 (fun b => φ b * c) (r * c) := by
  simpa only [mul_comm] using a.v305283 h c

theorem v480196 (a : w053154 φ r) : w053154 (fun b => -φ b) (-r) := by simpa using a.v305283 h (-1)

theorem v121055 (a : w053154 φ r) (a' : w053154 ψ r') : w053154 (fun b => φ b - ψ b) (r - r') := by
  simpa only [sub_eq_add_neg] using a.add h (a'.v480196 h)

theorem v078602 {J : Type} (s : Finset J) {φ : J → w267866 L t → ℝ} {r : J → ℝ} (a : ∀ j ∈ s, w053154 (φ j) (r j)) :
    w053154 (fun b => ∑ j ∈ s, φ j b) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => simpa using v665726 h
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (a j (Finset.mem_insert_self _ _)).add h (ih fun i hi => a i (Finset.mem_insert_of_mem hi))

theorem le (a : w053154 φ r) (a' : w053154 ψ r') (hle : ∀ b, φ b ≤ ψ b) : r ≤ r' :=
  a.2 ▸ a'.2 ▸ h.w327158.mono h.both a.1 a'.1 hle

end w053154

variable {F ι : Type} [Field F] [Algebra Ω F] [w030724 Ω F] [Fintype ι] {s : ι → F}

theorem w751682 (hF : w889322) (ht : v696127 L t) (hs : s ≠ 0) (x : w877358 Ω F) :
    w053154 (fun b : w267866 L t => w553964 (v807956 s x b.1)) (-v818239 L s t x) :=
  ⟨((hF L Ω F t ht ι s hs).1 x).2.2.2.2.1, by simp [v818239]⟩

theorem w107876 (k : w032377) (hN : v469580) (ht : v696127 L t) (hs : s ≠ 0) {σ : F} (h0 : σ ≠ 0)
    (hσ : σ ∈ w169090 Ω (w574403 Ω s)) :
    w053154 (fun b : w267866 L t => w553964 (w162444 s 1 b.1 σ)) (w525959 (fun b : w267866 L t => w162444 s 1 b.1) σ) :=
  ⟨((k.w246212.degree L Ω t ht F F F).line _ _ σ (hN L Ω F t ht ι s hs 1) (by simpa using hσ) h0).1, rfl⟩

end w439130.w893729.Inter
