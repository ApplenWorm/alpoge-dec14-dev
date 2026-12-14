module
public import P.M44968
public import P.M01645
public import P.M10057
public import P.M52599

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466
namespace w467794

def w649386 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem w540474 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB m μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd m μ
  · simp [hz m hm']

theorem w388460 {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) :
    w849085 n (w649386 a c) := by
  obtain ⟨ham, ⟨A, hA⟩, w437290, w852336⟩ := ha
  obtain ⟨w672386, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (w672386 m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold w649386
    gcongr
    · exact hA m μ
    · exact hC m μ
  · unfold w649386
    gcongr
    · exact w437290 m μ
    · exact hcd m μ
  · funext μ
    simp [w649386, w852336 m hm, hcz m hm]

section w178017
variable (w : w178017) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem w220655 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) :
    w.v896483 P n a E = (w.core P).v133105 (Cone.v896483 (w.sys P hP) n a fun o α => E α o) := by
  unfold w178017.v896483 Cone.v896483 w178017.v439092
  simp only [dif_pos hP]
  rw [w544622]

theorem w955507 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.v896483 P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.v896483 P n ![a, c] ![E₀, E₁] := by
  rw [w220655 w hP, w220655 w hP]
  congr 1
  have hA : ∀ α, w849085 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have key := Cone.w682671 (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simpa using hca m μ) β χ hE
  convert key using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem w327572 (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : w131897 → ZMod ((P : ℕ) ^ n)) :
    w.v896483 P n ![a, c] ![F₀, F₁] = w.v896483 P n ![c, a] ![F₁, F₀] := by
  unfold w178017.v896483
  rw [w441121, w441121]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact w661912 _ _

theorem w515205 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) {F : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n)}
    (hF : w369767 fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.v896483 P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.v896483 P n ![c, a] F =
      w.v896483 P n ![w649386 a c, w649386 a c] F := by
  have hA : ∀ α, w849085 n (![a, c] α) := by
    intro α; fin_cases α
    · exact ha
    · exact hc
  have hB : ∀ α, w849085 n (![c, a] α) := by
    intro α; fin_cases α
    · exact hc
    · exact ha
  rw [w220655 w hP, w220655 w hP, w220655 w hP, ← Core.w460046, ← Core.w460046, ← Core.w046540,
    ← Cone.w273869 (w.sys P hP) hA _ hF, ← Cone.w273869 (w.sys P hP) hB _ hF]
  have e1 := Cone.w422331 (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => w540474 (hA α) _) (fun α => w540474 (hB α) _) hF
  rw [← e1]
  congr 2
  funext α i μ
  fin_cases α <;> simp [w649386] <;> ring

end w178017

theorem w461321 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → w131897 → ZMod m}
    {V : σ → w131897 → ℤ} (h : w098394 τ E V) (hV : ∀ α, Loc (V α)) (g : w328301) :
    w098394 τ (fun α => w205776 g (E α)) (fun α => w205776 g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.w205776 g
  · have hloc : Loc fun o => E α o ≠ w398963 m (V α) o :=
      ((h.1.1.comp fun x => x α).v908891 ((hV α).comp fun v => (v : ZMod m))).comp fun p => p.1 ≠ p.2
    have := w428642 g hloc
    calc v780494 (fun o => w205776 g (E α) o ≠ w398963 m (w205776 g (V α)) o) = v780494 (w205776 g fun o => E α o ≠ w398963 m (V α) o) := rfl
      _ = v780494 (fun o => E α o ≠ w398963 m (V α) o) := this
      _ ≤ τ := h.2 α

end w467794
end w883580
