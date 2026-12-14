module

public import P.M70871
public import P.M43166
public import P.M52681
public import P.M63187

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w728443.smul {w : w178017 L} {ω : v052466} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : w728443 w ω y x e δ) {c : ℝ≥0} (hc : 1 ≤ c) :
    w728443 w ω (c • y) (fun P => c • x P) (c * e) (c * δ) := by
  obtain ⟨g, hg0, w112245, hm⟩ := h
  have hm' := hm
  unfold v052466.w953472 at hm'
  have hδ : 0 ≤ δ := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hm'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left w112245 hc0
  · refine v052466.w953472.mono ω hm (by nlinarith) fun P _ hP => ?_
    show dist (w.v040221 P (c • y)) (c • x P) ≤ c * g P + c * δ
    rw [w.w048352 P c y, w903466.v039638]
    have := mul_le_mul_of_nonneg_left hP hc0
    linarith

theorem w728443.w608482 {w : w178017 L} {ω : v052466} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : w728443 w ω y x e δ) (hδ : 0 ≤ δ) {c : ℝ≥0} (hc : c ≤ 1) :
    w728443 w ω (c • y) (fun P => c • x P) (c * e) δ := by
  obtain ⟨g, hg0, w112245, hm⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left w112245 hc0
  · refine v052466.w953472.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.v040221 P (c • y)) (c • x P) ≤ c * g P + δ
    rw [w.w048352 P c y, w903466.v039638]
    have h1 := mul_le_mul_of_nonneg_left hP hc0
    have h2 : (c : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ hc1
    linarith

theorem w728443.move {w : w178017 L} {ω : v052466} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η : ℝ} (h : w728443 w ω y x e δ) (hη : 0 ≤ η) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) :
    w728443 w ω y x' (e + η) δ := by
  obtain ⟨g, hg0, w112245, hm⟩ := h
  refine ⟨fun P => g P + η, fun P => add_nonneg (hg0 P) hη, ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (g P + η) = ∑ P ∈ ω.S, ω.w P * g P + η := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.w654244, one_mul]
    rw [e1]
    linarith
  · refine v052466.w953472.mono ω hm le_rfl fun P hP hd => ?_
    show dist (w.v040221 P y) (x' P) ≤ g P + η + δ
    have h1 := dist_triangle (w.v040221 P y) (x P) (x' P)
    have h2 := hx P hP
    have h3 : dist (w.v040221 P y) (x P) ≤ g P + δ := hd
    linarith

theorem w728443.v815277 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : w728443 w ω y x e δ) (w760178 : w036615) (w421561 : w225675 (w760178.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (w041845 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      w728443 w ω y' (fun P => w920300.v493898.v815277 (w.A.res P) w760178 ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  exact w245795 hreg hy hR hB h w760178 w421561 w041845

theorem w728443.w270365 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 6) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : w728443 w ω y x e δ) (l : List (w036615 × ℝ≥0)) (hl : (l.length : ℝ) ≤ S)
    (w421561 : ∀ b ∈ l, w225675 (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S)
    (w222776 : B + l.length * S ^ 30 ≤ G) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + l.length * S ^ 4) (B + l.length * S ^ 30) ∧
      w728443 w ω y' (fun P => l.foldr (fun b z => w920300.v493898.v815277 (w.A.res P) b.1 b.2 z) (x P)) e
        (δ + l.length * S⁻¹ ^ 12) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  induction l with
  | nil =>
    refine ⟨y, ?_, ?_⟩
    · simpa using hy
    · simpa using h
  | cons b l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl w222776 ⊢
    have w308160 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have w938736 : (0 : ℝ) ≤ S ^ 30 := by positivity
    have e0 : ((l.length : ℝ) + 1) * S ^ 30 = l.length * S ^ 30 + S ^ 30 := by ring
    obtain ⟨w223984, hy1, hc1⟩ := ih (by linarith) (fun c hc => w421561 c (List.mem_cons_of_mem b hc)) (by linarith)
    have hR1 : R + l.length * S ^ 4 ≤ S ^ 7 := by
      have h5 := mul_le_mul_of_nonneg_right (by linarith : (l.length : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 4)
      have w574061 : S * S ^ 4 = S ^ 5 := by ring
      have w022138 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have w710631 := mul_le_mul_of_nonneg_right (by linarith [hreg.1.1] : (2 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 6)
      have w586233 : S * S ^ 6 = S ^ 7 := by ring
      linarith
    obtain ⟨y2, hy2, w009678⟩ := w245795 hreg hy1 hR1 (by linarith) hc1 b.1 (w421561 b List.mem_cons_self).1
      (w421561 b List.mem_cons_self).2
    refine ⟨y2, hy2.mono (le_of_eq (by ring)) (le_of_eq (by ring)), ?_⟩
    have w694113 : δ + ((l.length : ℝ) + 1) * S⁻¹ ^ 12 = δ + l.length * S⁻¹ ^ 12 + S⁻¹ ^ 12 := by ring
    rw [w694113]
    exact w009678

theorem w426953 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} {B e : ℝ} (h : w.w463243 ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, w.w098394 P n (v918804 S) (E P) V) →
        w728443 w ω y (fun P => w.v886128.v896483 P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, w029106, hfe, hd⟩ := h
  refine ⟨y, hy, fun E hE => ⟨f, w029106, hfe, v052466.w064037 ω fun P hP => ?_⟩⟩
  show dist (w.v040221 P y) (w.v886128.v896483 P n (a P) (E P)) ≤ f P + 0
  rw [add_zero]
  exact hd P hP (E P) (hE P hP)

private theorem w887776 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.A.M.F) :
    w.v040221 P (Ext.w396953.w236950 w.toExt y) = w.A.w420401 P y := by
  rw [w.w374367 hP]
  apply w560912.ext
  funext a
  simp only [v166225.w420401, w507421.w420401, w560912.w040377, Ext.w396953.w236950, v746865.w345391]
  rw [w.w509221, w.w027194 (w.w526876 P hP).1.P (w.w526876 P hP).2 (w.w526876 P hP).1.ι]
  rfl

theorem w384449 {w : w178017 L} {ω : v052466} (hω : w.w231743 ω) {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ} {B e : ℝ}
    (h : w.v886128.w463243 ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, w883580.w098394 (v918804 S) (E P) V) →
        w728443 w ω y (fun P => w.v886128.v896483 P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, w029106, hfe, hd⟩ := h
  refine ⟨Ext.w396953.w236950 w.toExt y, ⟨Ext.w396953.w162958 w.toExt hy.fin, ?_, ?_, ?_⟩,
    fun E hE => ⟨f, w029106, hfe, v052466.w064037 ω fun P hP => ?_⟩⟩
  · rw [← hy.mean]
    exact w560912.w274516 (w.ext Unit) (fun U => Ext.w396953.w585549 w.toExt U)
      (Ext.w396953.v963669 w.toExt) y
  · exact (w080701.w676027 (w.ext Unit) (fun U => Ext.w396953.w585549 w.toExt U)
      (Ext.w396953.v963669 w.toExt) (δ := 0)).1 hy.range
  · rw [Ext.w396953.w274700 w.toExt hy.fin]
    exact hy.ht
  · show dist (w.v040221 P (Ext.w396953.w236950 w.toExt y)) (w.v886128.v896483 P n (a P) (E P)) ≤ f P + 0
    rw [add_zero]
    convert hd P hP (E P) (hE P hP) using 2
    congr 1
    exact w887776 w (hω hP) y

end w920300.v493898
