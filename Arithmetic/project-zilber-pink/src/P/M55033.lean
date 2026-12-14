module

public import P.M46767
import P.M13762
import P.M61983

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : v412880 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def w478106 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (w679261 A t x).coeff k

private theorem w379553 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    w478106 A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [w478106, w679261, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← Polynomial.map_prod, Polynomial.coeff_map, eq_intCast]

private theorem w516475 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (w156992 (w478106 A k t) y) ≤ F.val (w156992 t y) + F.g y * Real.log (N + 1) := by
  have w463900 : 0 ≤ F.g y * Real.log (N + 1) :=
    mul_nonneg (F.v881741 y) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.w995867 _ y isEmptyElim, F.w995867 t y isEmptyElim, zero_add]
    exact w463900
  by_cases h0 : w478106 A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.v479103 _) w463900
  have he : w478106 A k t =
      ∑ ρ : Fin (N + 1), (w266676.w891608 ρ).coeff k • fun x => (w679261 A t x).eval (w266676.v272779 ρ) := by
    funext x
    rw [Finset.sum_apply, w478106, w266676.w828886 (w679261 A t x) (Nat.lt_succ_of_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact Polynomial.natDegree_map_le.trans (hN x z)))) k]
    rfl
  have := F.v812981 _ y (s := F.val (w156992 t y)) (fun ρ _ => F.v163401 ((v949032.smul _ _).trans
    ⟨_, fun x => w266676.w216341 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)
  rw [he]
  exact this.trans_eq (by simp)

variable (hG : F.g y ≤ G) (w736210 : 0 < G)
include hG w736210

private theorem w909609.w478106 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (h : w909609 F ℓ G y T r) :
    w909609 F ℓ G y (w478106 A k T) (r + G * Real.log (N + 1)) := by
  simpa using w909609.map w736210 (w357961.v174784.w478106 A k) (k := 0)
    (fun J s => funext fun x => by
      simp only [w379553, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm)
    (fun m s hs => by simpa using hs.w125678 _ (w379553 A k s))
    (fun t => (w516475 A k hN t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))) _)) h

theorem w909609.w480206 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : w871735 A e S T)
    (h0 : S ≠ 0) (h : w909609 F ℓ G y T r) : v510590 F ℓ G S y ≤ r := by
  set D := ∑ v, Finset.univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree
  refine w944834 (C := G) (n := D) fun m _ => w909609.w423824 w736210 ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) => ∏ i, A v (a i) (b i)
  have hS : w357961.v174784.w478106 B (e * m) (w857491 m T) = w857491 m S := by
    funext x
    obtain ⟨q, hq, w190203⟩ := w059794.1 (hA.w857491 m) x
    rw [w357961.v174784.w478106, hq, Polynomial.coeff_X_pow_mul']
    simp [w190203]
  rw [← hS]
  refine w909609.w478106 hG w736210 B (e * m) (fun a b => ?_) (h.w857491 w736210 m)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun p => (A v p.1 p.2).natDegree)
    (Finset.mem_univ (a v i, b v i))).trans ?_
  simp

omit hG w736210 in
theorem w871735.w086816 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : w871735 A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, w871735 B e (w595371 S U) (w595371 T U) := by
  classical
  refine ⟨fun v p q => if p.2 = q.2 then A v p.1 q.1 else 0, w059794.2 fun x => ?_⟩
  obtain ⟨q, hq, w190203⟩ := w059794.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by rw [Polynomial.coeff_mul_C, w190203]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [w679261, Finset.sum_mul]
  refine (Fintype.sum_of_injective (fun z v => (z v, (x v).2))
    (fun a b h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun z hz => ?_)
    fun z => by simp [w595371, Polynomial.C_mul, mul_assoc]).symm
  obtain ⟨v, w573381⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v => (z v).1, funext fun v => Prod.ext rfl (H v)⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [w573381]), zero_mul]

end w357961.v174784
