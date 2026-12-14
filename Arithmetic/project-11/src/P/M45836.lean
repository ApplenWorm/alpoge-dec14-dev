import P.M95934

section

noncomputable section
namespace w439130.V.v801307.w715458
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module

section Integers

theorem w796135 (a : ℤ) : 0 ≤ w439130.v023688 a := Real.log_nonneg (le_max_left _ _)

theorem w291279 (a b : ℤ) : w439130.v023688 (a * b) ≤ w439130.v023688 a + w439130.v023688 b := by
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem w640513 {a : ℤ} (ha : a ≠ 0) : w439130.v023688 a = Real.log |(a : ℝ)| := by
  unfold w439130.v023688
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem w676886 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : w439130.v023688 (a * b) = w439130.v023688 a + w439130.v023688 b := by
  rw [w640513 ha, w640513 hb, w640513 (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem w956097 {a : ℤ} (ha : a ≠ 0) (m : ℕ) : w439130.v023688 (a ^ m) = m * w439130.v023688 a := by
  induction m with
  | zero => simp [w439130.v023688]
  | succ m ih =>
    rw [pow_succ, w676886 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section w474616
variable (w727006 : w403962.w487073.v801307.w291650) {F : Type} [Field F] [NumberField F]
include w727006

theorem w137327 (x y : 𝓞 F) : v896959.w168457 (x * y) ≤ v896959.w168457 x + v896959.w168457 y := ((w727006 F).2 x y).1

theorem w608365 (x y : 𝓞 F) : v896959.w168457 (x + y) ≤ max (v896959.w168457 x) (v896959.w168457 y) + 1 := ((w727006 F).2 x y).2.1

theorem w223511 (x : 𝓞 F) : v896959.w168457 (-x) = v896959.w168457 x := ((w727006 F).2 x x).2.2.1

theorem w779849 (x : 𝓞 F) : 0 ≤ v896959.w168457 x := ((w727006 F).2 x x).2.2.2.1

theorem w915451 (x y : 𝓞 F) (hy : y ≠ 0) : v896959.w168457 x ≤ v896959.w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * v896959.w168457 y :=
  ((w727006 F).2 x y).2.2.2.2.1 hy

theorem w047811 (x : 𝓞 F) : w439130.v023688 (Algebra.norm ℤ x) ≤ finrank ℚ F * v896959.w168457 x := ((w727006 F).2 x x).2.2.2.2.2.2.1

theorem w500956 (x : 𝓞 F) (hx : x ≠ 0) :
    w439130.v023688 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((w727006 F).2 x x).2.2.2.2.2.2.2.1 hx

theorem w763320 (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : v896959.w168457 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((w727006 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem w337652 (m : ℤ) : v896959.w168457 (m : 𝓞 F) = w439130.v023688 m := ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem w915336 : v896959.w168457 (1 : 𝓞 F) = 0 := by
  have := w337652 w727006 (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [w439130.v023688]

theorem w214858 : v896959.w168457 (0 : 𝓞 F) = 0 := by
  have := w337652 w727006 (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [w439130.v023688]

theorem w200685 (x : 𝓞 F) (m : ℕ) : v896959.w168457 (x ^ m) ≤ m * v896959.w168457 x := by
  induction m with
  | zero => simp [w915336 w727006]
  | succ m ih =>
    rw [pow_succ]
    have := w137327 w727006 (x ^ m) x
    push_cast
    linarith

theorem w755273 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : v896959.w168457 (∏ i ∈ s, f i) ≤ ∑ i ∈ s, v896959.w168457 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w915336 w727006]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := w137327 w727006 (f a) (∏ i ∈ s, f i)
    linarith

theorem w119883 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v896959.w168457 (f i) ≤ B) :
    v896959.w168457 (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w214858 w727006, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := w608365 w727006 (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (v896959.w168457 (f a)) (v896959.w168457 (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem w177862 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, v896959.w168457 (A b i) ≤ B) : v896959.w168457 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have w220495 : ∀ π : Equiv.Perm μ, v896959.w168457 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have w728137 : v896959.w168457 (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (w755273 w727006 _ _).trans ?_
      calc ∑ i, v896959.w168457 (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact w728137
    · rw [hs, Units.neg_smul, one_smul, w223511 w727006]; exact w728137
  have := w119883 w727006 Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => w220495 π
  simpa [Fintype.card_perm] using this

theorem w238956 {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, v896959.w168457 (f s) ≤ Y) :
    v896959.w168457 (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (w755273 w727006 _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (w200685 w727006 _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem w710942 {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ w403962.w487073.v801307.w655542 κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, v896959.w168457 (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra w713276
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp w713276
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), w214858 w727006]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end w474616

section w205629
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem w834034 (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : w300491 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (w403962.w759676.w128597 p K n (β := β) den) = (w403962.w759676.w092630 p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [w403962.w759676.w128597, map_pow]
  congr 1
  have key : ∀ W : WittVector p (w403962.w759676.w330045 K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (w403962.w759676.w330045 K n (α ⊕ β)))) (fun a => w317477 p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, w317477, ev, hn]
    exact aeval_X _ _

end w205629

end w439130.V.v801307.w715458
