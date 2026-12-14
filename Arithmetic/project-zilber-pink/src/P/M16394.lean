module
public import P.M24752
public import P.M90789
public import P.M71103
public import P.M65838
public import P.M14061

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w849085.add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) : w849085 n (a + b) := by
  unfold w849085 at *
  obtain ⟨w845128, ⟨w672824, w674354⟩, w141433, w276667⟩ := ha
  obtain ⟨w841755, ⟨w808137, w287275⟩, w085426, w965372⟩ := hb
  refine ⟨fun m => (w845128 m).add (w841755 m), ⟨w672824 + w808137, fun m μ => add_le_add (w674354 m μ) (w287275 m μ)⟩,
    fun m μ => add_le_add (w141433 m μ) (w085426 m μ), fun m hm => ?_⟩
  show a m + b m = 0
  rw [w276667 m hm, w965372 m hm, add_zero]

theorem w849085.smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  unfold w849085 at *
  obtain ⟨w845128, ⟨w672824, w674354⟩, w141433, w276667⟩ := ha
  refine ⟨fun m => (w845128 m).const_smul t, ⟨t * w672824, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show t * a m μ ≤ t * w672824
    exact mul_le_mul_of_nonneg_left (w674354 m μ) (by positivity)
  · show t * a (m + 1) μ ≤ t * a m μ
    exact mul_le_mul_of_nonneg_left (w141433 m μ) (by positivity)
  · show t • a m = 0
    rw [w276667 m hm, _root_.smul_zero]

private theorem w797619 (n : ℕ) : w849085 n 0 := by
  unfold w849085
  exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w782271 {n : ℕ} {ι : Type} (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, w849085 n (f i)) :
    w849085 n (l.map f).sum := by
  induction l with
  | nil => exact w797619 n
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hl i List.mem_cons_self).add (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem w081370 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (l : List ι) :
    (l.map fun _ => (0 : X)).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, w357961.w903466.w360789]

theorem Core.w055006 {K : Type} [Field K] {W : w058570 K} (c : Core W) {ι : Type} (g : ι → c.W'.M.F)
    (l : List ι) : c.v133105 ((l.map g).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.v133105 (g i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.w272226
  | cons i l ih => rw [List.map_cons, List.foldr_cons, c.w046540, ih, List.map_cons, List.foldr_cons]

theorem w957307 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, w849085 n (f i)) :
    w255659 S n (l.map f).sum E = (l.map fun i => w255659 S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.w549911 S hE
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Cone.w890105 S (hl i List.mem_cons_self)
      (w782271 f l fun j hj => hl j (List.mem_cons_of_mem _ hj)) hE,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons, List.foldr_cons]

variable (w : w178017)

theorem w178017.w143406 (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, w849085 n (a i)) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    w.v439092 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E = w381257 s fun i => c i • w.v439092 P n (a i) E := by
  have w990265 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold w178017.v439092
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    rw [w990265, w957307 (w.sys P h7) hE _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)]
    show _ = (s.toList.map _).foldr (· ⊞₂ ·) 0
    rw [Core.w055006]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Cone.w524991 (w.sys P h7) (ha i (Finset.mem_toList.1 hi)) (c i) hE, Core.w460046]
  · simp only [dif_neg h7, w357961.w903466.v171606]
    exact (w081370 s.toList).symm

theorem w178017.w586851 {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.A.M.F) (hy : ∀ i ∈ s, (y i).v463997 = 0) :
    (w381257 s fun i => c i • y i).v463997 = 0 := by
  show ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).v463997 = 0
  have key : ∀ l : List ι, (∀ i ∈ l, (y i).v463997 = 0) → ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).v463997 = 0 := by
    intro l
    induction l with
    | nil => intro _; exact w345230
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, w560912.w115079, w560912.w064075, hl i List.mem_cons_self,
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

end w883580
