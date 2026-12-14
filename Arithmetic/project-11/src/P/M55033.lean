module

public import P.M46767
import P.M13762
import P.M61983

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : v412880 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def w478106 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (w679261 A t x).coeff k

private theorem w379553 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    w478106 A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [w478106, w679261, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem w516475 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (w156992 (w478106 A k t) y) ≤ F.val (w156992 t y) + F.g y * Real.log (N + 1) := by
  have w463900 : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.v881741 y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.w995867 _ y fun u => hV.elim u, F.w995867 t y fun u => hV.elim u]
    simpa using w463900
  by_cases h0 : w478106 A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.v479103 _) w463900
  have hsum : w478106 A k t = ∑ j : Fin (N + 1), (w266676.w891608 j).coeff k •
      w488702 (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (w266676.v272779 j)) t := funext fun x => by
    have w795580 : (w679261 A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [w478106, w266676.w828886 _ w795580, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (w266676.w216341 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.v812981 _ y (s := F.val (w156992 t y)) (fun j _ => F.v163401 ((v949032.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (w736210 : 0 < G)
include hG w736210

private theorem w909609.w478106 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : w909609 F ℓ G y T r) :
    w909609 F ℓ G y (w478106 A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map w736210 (v174784.w478106 A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.w125678 _ (w379553 A k t)) fun t => ?_).mono w736210 (by simp)
  · simp only [w379553, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (w516475 A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem w909609.w480206 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : w871735 A e S T) (h0 : S ≠ 0)
    (h : w909609 F ℓ G y T r) : v510590 F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine w944834 (C := G) (n := D) fun n _ => w909609.w423824 w736210 ?_ h0
  have hn := (h.w857491 w736210 n).w478106 hG w736210 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.w857491 n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG w736210 in
theorem w871735.w086816 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : w871735 A e S T) (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, w871735 B e (w595371 S U) (w595371 T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, w059794.2 fun x => ?_⟩
  obtain ⟨q, hq, w190203⟩ := w059794.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [w190203, w595371]⟩
  rw [← mul_assoc, ← hq, w679261, w679261, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, w573381⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [w573381]), zero_mul]
  · simp [w595371, mul_assoc]

end w357961.v174784
