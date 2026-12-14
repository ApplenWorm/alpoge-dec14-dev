module
public import P.M95510
public import P.M33057
public import P.M25131
public import P.M49943
public import P.M00286
public import P.M08896
public import P.M51302
import P.M17797
import P.M74183
import P.M25480
import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w808030
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w988446 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) : w369767 fun o (_ : Unit) => E o := by
  have h' := w063112.w523873 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem w327160 {w : w178017 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : w131897 → ZMod ((P : ℕ) ^ n)} {V : w131897 → 𝓞 L} (h : w.w625872 P n τ E V) :
    w.w098394 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨w988446 h.1, fun _ => h.2⟩

theorem w871910 (w : w883580.w178017) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → w131897 → ZMod ((P : ℕ) ^ n)) : w.v896483 P n (fun _ : Unit => a) E = w.v439092 P n a (E ()) := by
  unfold w883580.w178017.v896483 w381257
  simp [Finset.univ_unique, w360789]

theorem w858370 (w : w883580.w178017) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : w131897 → ZMod ((P : ℕ) ^ n)) : w.v896483 P n (fun _ : Unit => a) (fun _ => E) = w.v439092 P n a E := by
  simp [w883580.w178017.v896483, w381257, w360789]

theorem w685423 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.W.M.F) :
    w.v040221 P y = w.w420401 (w.w526876 P hP) y := by
  unfold w178017.v040221
  rw [dif_pos hP]
  rfl

theorem w498029 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (g : w328301) (y : w.W.M.F) :
    w.v040221 P (g • y) = g • w.v040221 P y := by
  rw [w685423 w hP, w685423 w hP]
  exact v166225.w925127 _ _ g y

theorem w720884 {w : w178017 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : w131897 → ZMod ((P : ℕ) ^ n)} {V : w131897 → 𝓞 L} (hV : Loc V) (g : w328301)
    (h : w.w625872 P n τ E (w205776 g V)) : w.w625872 P n τ (w205776 g⁻¹ E) V := by
  refine ⟨h.1.w205776 g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ w.w293067 P n (w205776 g V o) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, w513829⟩ := hV.w205776 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : w205776 g V o = w205776 g V o' :=
      w513829 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => w205776 g⁻¹ E o ≠ w.w293067 P n (V o)) = w205776 g⁻¹ (fun o => E o ≠ w.w293067 P n (w205776 g V o)) := by
    conv_lhs => rw [← w063112.w099624 g⁻¹ V, inv_inv]
    rfl
  rw [e, w428642 g⁻¹ hA]
  exact h.2

theorem w954220 (w : w178017 L) {ω : v052466} (hω : w.w231743 ω) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, w849085 n a) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : w131897 → w778835 w.D q} (hX : w369767 X)
    {x : w.W.M.F} {e τ ε : ℝ} (h : w.w851305 ω n a β X x e τ ε) (g : w328301) :
    w.w851305 ω n a β (w205776 g X) (g • x) e τ ε := by
  have hV : Loc (w.w623945 β X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      simp only [w178017.w623945, h']⟩
  refine v052466.w953472.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have hSp : P ∈ w.w467740 := hω (Finset.mem_coe.2 hP)
  have w745764 : w.w625872 P n τ (w205776 g⁻¹ E) (w.w623945 β X) := w720884 hV g hE
  have hU : w369767 fun o (_ : Unit) => w205776 g⁻¹ E o := w988446 w745764.1
  have hm := w.v886128.w989791 P h7 (fun _ : Unit => ha P hP) g hU
  rw [w871910, w871910] at hm
  simp only [w063112.w099624] at hm
  rw [w498029 w hSp, ← hm]
  calc _ = dist (w.v040221 P x) (w.v886128.v439092 P n a (w205776 g⁻¹ E)) := _root_.dist_smul g _ _
    _ ≤ e := hQ _ w745764

end w883580.Field.v690086.w808030
