module

public import P.M72789

@[expose] public section

open Finset

namespace w357961.v100803

open w043413

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def w352358 (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, w476846 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace w352358

theorem v131655 {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (w513829 : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, w476846 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : w352358 J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), w513829, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : w352358 J H S T) (w513829 : J ≤ J') (hH : H ≤ H') : w352358 J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans w513829, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem w214213 (h : w352358 J H S T) (h' : w476846 H' T U) : w352358 J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.v207317) h'.v207317)⟩⟩

theorem w125422 (h : w352358 J H S T) (h' : w356815 T U) : w352358 J H S U := by
  simpa using h.w214213 (h'.w273642 le_rfl)

theorem v121055 (h : w352358 J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    w352358 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(w356815.sub' g fun _ => rfl).w214213 (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, w352358 (J i) (H i) (S i) (T i)) : w352358 (∏ i, J i) (∏ i, H i) (w127807 S) (w127807 T) := by
  choose n R hn hS hR using h
  refine v131655 (fun t : ∀ i, Fin (n i) => w127807 fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨w476846.w127807 fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [w127807, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [w127807, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem w857491 (h : w352358 J H S T) (n : ℕ) : w352358 (J ^ n) (H ^ n) (w857491 n S) (w857491 n T) := by
  simpa [w591188] using w352358.w127807 (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem w595371 {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : w352358 J H S T) (h' : w352358 J' H' S' T') :
    w352358 (J * J') (H * H') (w595371 S S') (w595371 T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine v131655 (fun t : Fin n × Fin n' => w595371 (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.w595371 (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [w595371, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [w595371, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.v207317)

variable [Nonempty V]

theorem w725465 {A : Type} [Fintype A] [DecidableEq A] (h : v949032 S (w595371 (w472680 (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ w352358 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.w097677
  obtain ⟨R, hS, hR⟩ := h.v378646
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, v596482 ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => w271042 _
  have w119855 : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, v596482 ((q : ℚ)⁻¹ • R a), by linarith, v131655 (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => v596482 ((q : ℚ)⁻¹ • R a)) (fun _ _ => w271042 _) (mem_univ a)
    linarith [w995144 ((q : ℚ)⁻¹ • R a) x]

theorem w151806 (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ w352358 (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine w725465 ((v949032.v791575 S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : v949032 (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := v949032.v376523 (fun _ _ => 1) hT
  exact v949032.trans (v949032.sub' (fun _ x => (x, ())) fun x => by simp [w595371]) ((v949032.v419109 _).w595371 h1)

theorem v879051 (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (w513829 : (J : ℝ) ≤ Real.exp (η * m))
    (h : v949032 (w857491 m S) (w595371 (w472680 (A := Fin J) univ) (w857491 m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, w352358 (K * Real.exp (η * n)) (H ^ n) (w857491 n S) (w857491 n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := w725465 h
  obtain ⟨H₀, w004413, h₀⟩ := w151806 S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le w004413 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := w979757 l m r S
  have w512847 : w356815 (w595371 (w857491 r T) (w857491 l (w857491 m T))) (w857491 (l * m + r) T) :=
    ((w641607 _ _).1.trans ((w019502 T l m).2.w595371 (w356815.v419109 _))).trans (w571527 T _ _).2
  refine ((((h₀.w857491 r).w595371 (h₁.w857491 l)).w125422 w512847).v121055 (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg w513829 l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end w352358

end w357961.v100803
