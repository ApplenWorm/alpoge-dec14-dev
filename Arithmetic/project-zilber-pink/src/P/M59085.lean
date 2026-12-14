module
public import P.M90746
public import P.M91076
import P.M50030
import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w569116
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

def w717961 (E₁ E₂ : w131897 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : w131897 → Fin 2 → ZMod (p ^ n) :=
  fun ω α => ![w339665 E₁ E₂ s, w734374 E₁ E₂ s] α ω

theorem w487789 (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) : w369767 (w717961 E₁ E₂ s) :=
  w644385.2 (w418397 hE s).1

theorem w015555 (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w704569 (w717961 E₁ E₂ s) (v908891 E₁ E₂) := by
  intro ω ω' h
  have h' := (w418397 (p := p) hE s).2.1 ω ω' h
  simp only [v908891, Prod.mk.injEq] at h'
  funext α
  fin_cases α
  · exact h'.1
  · exact h'.2

theorem w093467 (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    w372404 S n a c E₁ E₂ s = v896483 S n ![a, c] (w717961 E₁ E₂ s) := by
  rw [v896483, w352282.w540025]
  rfl

theorem w560091 (ha : w849085 n a) (hc : w849085 n c) : ∀ α, w849085 n (![a, c] α) := by
  intro α
  fin_cases α
  · exact ha
  · exact hc

theorem w838667 (ha : w849085 n a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w521195 (w372404 S n a c E₁ E₂ s) ∧ v050344 (v908891 E₁ E₂) (w372404 S n a c E₁ E₂ s) := by
  rw [w093467]
  exact ⟨(w339247 S (w560091 ha hc)).w252960 _ (w487789 hE s),
    (w320221 S (w560091 ha hc) (w487789 hE s)).mono (w015555 hE s)⟩

omit [W.IsDense] in
theorem w390647 {b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) : w849085 n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, w141433, az⟩ := ha
  obtain ⟨w221899, ⟨B, hB⟩, w925231, w007793⟩ := hb
  refine ⟨fun m => (am m).add (w221899 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (w141433 m μ) (w925231 m μ), fun m hm => ?_⟩
  simp [az m hm, w007793 m hm]

omit [W.IsDense] in
theorem w436510 (x : W.M.F) : w530770 x x = w225675 x ^ 2 := by
  simp [w530770]

theorem w514141 (ha : w849085 n a) (hc : w849085 n c) (ha' : w849085 n a') (hc' : w849085 n c')
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (w372404 S n a c E₁ E₂ s) (w372404 S n a' c' E₁ E₂ s) ^ 2 = w521941 p n a a' + w521941 p n c c' := by
  rw [w093467, w093467,
    w908778 S (w560091 ha hc) (w560091 ha' hc') (w487789 hE s), Fin.sum_univ_two]
  rfl

theorem w461574 (ha : w849085 n a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w225675 (w372404 S n a c E₁ E₂ s) ^ 2 = v376252 p n a a + v376252 p n c c := by
  rw [← w436510, w093467, w241033 S (w560091 ha hc) (w560091 ha hc) (w487789 hE s),
    Fin.sum_univ_two]
  rfl

theorem w487934 (ha : w849085 n a) (hc : w849085 n c) (t : ℝ≥0) (hE : w369767 (v908891 E₁ E₂))
    (s : OnePoint (ZMod p)) : w372404 S n (t • a) (t • c) E₁ E₂ s = t • w372404 S n a c E₁ E₂ s := by
  rw [w093467, w093467, ← w273869 S (w560091 ha hc) t (w487789 hE s)]
  congr 1
  funext α
  fin_cases α <;> rfl

omit [W.IsDense] in
theorem w233096 (ha : ∀ i, ∀ μ ∈ v383305 p, a i μ = a' i μ) (hc : ∀ i, ∀ μ ∈ v383305 p, c i μ = c' i μ)
    (s : OnePoint (ZMod p)) : w372404 S n a c E₁ E₂ s = w372404 S n a' c' E₁ E₂ s := by
  unfold w372404
  rw [w530472 S ha, w530472 S hc]

end w883580.Cone.w569116
