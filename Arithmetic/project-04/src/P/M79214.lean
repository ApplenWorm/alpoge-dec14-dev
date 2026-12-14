import P.M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {f g : X → ℂ}

theorem w446448 {O O' : Set (v506607 n)} {σ : v506607 n → X} (h : U.w166675 O σ) (w494166 : IsOpen O') (hs : O' ⊆ O) :
    U.w166675 O' σ := ⟨w494166, h.2.1.mono hs, fun ξ hξ => h.2.2 ξ (hs hξ)⟩

theorem w195662 {O : Set (v506607 n)} {σ : v506607 n → X} (h : U.w166675 O σ) {ξ : v506607 n} (hξ : ξ ∈ O) :
    Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.2.1.continuousAt (h.1.mem_nhds hξ),
    mem_of_superset (h.1.mem_nhds hξ) fun ζ hζ => (h.2.2 ζ hζ).1⟩

theorem w811651 (hf : U.w750543 f) (h : EqOn f g U.Ω) : U.w750543 g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

theorem w244508 (c : ℂ) : U.w750543 fun _ => c := fun _ _ _ => differentiableOn_const c

theorem w276603 (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 fun x => f x + g x := fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

theorem w340370 (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 fun x => f x - g x := fun O σ hσ => (hf O σ hσ).sub (hg O σ hσ)

theorem w772980 (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 fun x => f x * g x := fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem w947094 (hf : U.w750543 f) (k : ℕ) : U.w750543 fun x => f x ^ k := fun O σ hσ => (hf O σ hσ).pow k

theorem w433509 (hf : U.w750543 f) (h : ∀ x ∈ U.Ω, f x ≠ 0) : U.w750543 fun x => (f x)⁻¹ := fun O σ hσ =>
  (hf O σ hσ).inv fun ξ hξ => h _ (hσ.2.2 ξ hξ).1

theorem w402828 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.w750543 (F i)) :
    U.w750543 fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using w244508 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      w772980 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem w884550 {S : Set (v506607 n)} {u : v506607 n → ℂ} (hu : DifferentiableOn ℂ u S) (hS : MapsTo U.p U.Ω S) :
    U.w750543 fun x => u (U.p x) := fun O σ hσ => by
  refine (hu.mono fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · exact (hσ.2.2 ξ hξ).2 ▸ hS (hσ.2.2 ξ hξ).1
  · simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

theorem w690205 (Q : MvPolynomial (Fin n) ℂ) : U.w750543 fun x => MvPolynomial.eval (U.p x) Q :=
  w884550 (w247572 Q).differentiableOn (mapsTo_univ _ _)

omit [TopologicalSpace X] in
private theorem w168891 {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + w142498 (U.p x)) ^ m) (k : ℕ) {e : ℕ}
    (he : m + k * U.Δ.totalDegree ≤ e) : ∃ C' > (0 : ℝ), ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖ ≤ C' * (1 + w142498 (U.p x)) ^ e := by
  obtain ⟨K, hK, hb⟩ := w111741 U.Δ
  refine ⟨K ^ k * max C 1, by positivity, fun x hx => ?_⟩
  have h1 := w140862 (U.p x)
  have h0 := w754003 (U.p x)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (K * (1 + w142498 (U.p x)) ^ U.Δ.totalDegree) ^ k * (max C 1 * (1 + w142498 (U.p x)) ^ m) := by
        refine mul_le_mul (by gcongr; exact hb _) ((h x hx).trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_max_left _ _
    _ = K ^ k * max C 1 * (1 + w142498 (U.p x)) ^ (m + k * U.Δ.totalDegree) := by ring
    _ ≤ K ^ k * max C 1 * (1 + w142498 (U.p x)) ^ e := by gcongr

theorem w978597 (hf : U.w750543 f) {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + w142498 (U.p x)) ^ m) : U.w418478 f := by
  obtain ⟨C', -, h'⟩ := w168891 h m (e := (a + m) * (U.Δ.totalDegree + 1)) (by nlinarith [Nat.zero_le a])
  exact ⟨hf, a + m, C', h'⟩

theorem w822464 (hf : U.w418478 f) : ∀ᶠ a : ℕ in atTop, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, h⟩ := hf
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact w168891 h k (by nlinarith [Nat.zero_le k])

theorem w628308 {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.w418478 (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖F i x‖ ≤ C * (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨a, ha⟩ := (eventually_all.2 fun i => w822464 (h i)).exists
  choose C hC hb using ha
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨a, max B 1, by positivity, fun i x hx => (hb i x hx).trans ?_⟩
  have h0 := w754003 (U.p x)
  gcongr
  exact (hB (mem_range_self i)).trans (le_max_left _ _)

theorem w087933 (hf : U.w418478 f) (h : EqOn f g U.Ω) : U.w418478 g := by
  obtain ⟨hh, a, C, hb⟩ := hf
  exact ⟨w811651 hh h, a, C, fun x hx => h hx ▸ hb x hx⟩

theorem w113339 (Q : MvPolynomial (Fin n) ℂ) : U.w418478 fun x => MvPolynomial.eval (U.p x) Q := by
  obtain ⟨C, -, hb⟩ := w111741 Q
  exact w978597 (w690205 Q) (a := 0) (m := Q.totalDegree) (C := C) fun x _ => by simpa using hb (U.p x)

theorem w268897 (c : ℂ) : U.w418478 fun _ => c :=
  w978597 (w244508 c) (a := 0) (m := 0) (C := ‖c‖) fun x _ => by simp

theorem w211944 (hf : U.w418478 f) (hg : U.w418478 g) : U.w418478 fun x => f x + g x := by
  obtain ⟨a, ⟨C, -, h⟩, C', -, h'⟩ := ((w822464 hf).and (w822464 hg)).exists
  refine ⟨w276603 hf.1 hg.1, a, C + C', fun x hx => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h x hx) (h' x hx))
  rw [← mul_add]
  gcongr
  exact norm_add_le _ _

theorem w234660 (hf : U.w418478 f) (hg : U.w418478 g) : U.w418478 fun x => f x * g x := by
  obtain ⟨hf, a, C, h⟩ := hf
  obtain ⟨hg, b, C', h'⟩ := hg
  refine ⟨w772980 hf hg, a + b, C * C', fun x hx => ?_⟩
  have := mul_le_mul (h x hx) (h' x hx) (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans (h x hx))
  rw [norm_mul, pow_add, add_mul, pow_add]
  linarith

theorem w695366 (hf : U.w418478 f) (hg : U.w418478 g) : U.w418478 fun x => f x - g x :=
  w087933 (w211944 hf (w234660 (w268897 (-1)) hg)) fun x _ => by ring

theorem w852067 (hf : U.w418478 f) (k : ℕ) : U.w418478 fun x => f x ^ k := by
  induction k with
  | zero => simpa using w268897 1
  | succ k ih => simpa [pow_succ] using w234660 ih hf

theorem w573108 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.w418478 (F i)) :
    U.w418478 fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using w268897 0
  | cons i s hi ih =>
    simpa [Finset.sum_cons] using
      w211944 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem w159708 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.w418478 (F i)) :
    U.w418478 fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using w268897 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      w234660 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem w865337 (h : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) :
    U.w418478 fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹ :=
  w978597 (w433509 (w690205 U.Δ) h) (a := 1) (m := 0) (C := 1) fun x hx => by
    simp [mul_inv_cancel₀ (norm_ne_zero_iff.2 (h x hx))]

end w439130.w705092.v776857
