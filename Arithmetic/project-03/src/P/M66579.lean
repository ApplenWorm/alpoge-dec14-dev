module
public import P.M79652
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

private theorem w797314 {k F : Type} [Field k] [Field F] [Algebra k F] {V : w667230 k} (P : V.v294081 F) {f : V.K}
    (hf : w078076 P.pt f) (n : ℕ) : P.v080867 (f ^ n) = P.v080867 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.v728586, map_one]
  | succ n ih => rw [pow_succ, pow_succ, P.w289981 ((w461946 P.pt).pow_mem hf n) hf, ih]

private theorem v678537 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero =>
    have h := (hL F).1 w 1 1
    have h1 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
    have h2 := h.1
    rw [one_mul] at h2
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h1 (h2.symm.trans (mul_one _).symm)
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

private theorem w812091 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {x : F} (hx : x ≠ 0) :
    0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h.symm)

private theorem w417013 (hL : w110534) {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (w : w877358 F) (N : ι → ℕ+) (i : ι) : w.bound (N i) ≤ w.bound (∏ j, N j) := by
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

theorem w197799 (hL : w110534) (hP : w558349) {k : Type} [Field k] [NumberField k]
    {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s) (A : V.v211053) (a : Fin (q + 1) → V.K)
    (ha : ∀ i, A.w660656 (𝒜.U i) (a i)) (m : ℕ) (σ₀ : V.K) (hσ : A.w884518 m σ₀) (N : ℕ+) :
    ∃ N'' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (c : w877358 F → Fin (q + 1)),
      (∀ w, P.pt ∈ (𝒜.U (c w)).1) → P.pt ∉ A.v843634 → w784698 P.pt σ₀ →
      (∀ (w : w877358 F) j, w.norm (P.v080867 (𝒜.t (c w) j)) ≤ w.bound N) →
        (fun w : w877358 F ↦ -Real.log (w.norm (P.v080867 (a (c w))))).support.Finite ∧
          -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (a (c w)))) := by
  classical
  have hmem : ∀ i, σ₀ * a i ^ m ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    (𝒜.w817967 i _).1 fun x hx => by
      have he := A.w707000 x
      have h : σ₀ * a i ^ m = σ₀ * A.eqn x ^ m * (a i / A.eqn x) ^ m := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m he)]
      rw [h]
      exact (w461946 x).mul_mem (hσ x) ((w461946 x).pow_mem (ha i x hx).2.1 m)
  choose N' hN' using fun i => hP k V (Fin s) (𝒜.t i) _ (hmem i) N
  refine ⟨∏ i, N' i, fun F _ _ _ P c hc hA w775050 ht => ?_⟩
  have hunit : ∀ w, w784698 P.pt (a (c w)) := fun w => by
    have h2 : w784698 P.pt (A.eqn P.pt) := by
      by_contra h
      exact hA h
    have h3 := (ha (c w) P.pt (hc w)).mul h2
    rwa [div_mul_cancel₀ _ (A.w707000 _)] at h3
  have hx0 : P.v080867 σ₀ ≠ 0 := P.w603097.2 w775050
  have key : ∀ w : w877358 F, Real.log (w.norm (P.v080867 σ₀)) - Real.log (w.bound (∏ i, N' i)) ≤
      m * -Real.log (w.norm (P.v080867 (a (c w)))) := fun w => by
    have hreg : ∀ j, w078076 P.pt (𝒜.t (c w) j) := fun j =>
      (𝒜.w817967 (c w) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hc w)
    obtain ⟨-, hle⟩ := hN' (c w) F P w hreg (ht w)
    rw [P.w289981 w775050.2.1 ((w461946 P.pt).pow_mem (hunit w).2.1 m), w797314 P (hunit w).2.1,
      ((hL F).1 w _ _).1, v678537 hL] at hle
    have hx := w812091 hL w hx0
    have hy := w812091 hL w (P.w603097.2 (hunit w))
    have h := Real.log_le_log (by positivity) (hle.trans (w417013 hL w N' (c w)))
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h
    rw [mul_neg]
    linarith
  have w347990 : ∀ i, {w : w877358 F | P.v080867 (a i) ≠ 0 ∧ w.norm (P.v080867 (a i)) ≠ 1}.Finite := fun i => by
    by_cases h : P.v080867 (a i) = 0
    · exact Set.finite_empty.subset fun w hw => hw.1 h
    · exact ((hL F).2.2.1 _ h).1.subset fun w hw => hw.2
  have hfin : (fun w : w877358 F ↦ -Real.log (w.norm (P.v080867 (a (c w))))).support.Finite := by
    refine (Set.finite_iUnion w347990).subset fun w hw => Set.mem_iUnion.2 ⟨c w, ?_⟩
    refine ⟨P.w603097.2 (hunit w), fun h1 => hw ?_⟩
    simp [h1]
  have h1 : (fun w : w877358 F ↦ Real.log (w.norm (P.v080867 σ₀))).support.Finite :=
    ((hL F).2.2.1 _ hx0).1.subset fun w hw h => hw (by simp [h])
  have w595136 : (((∏ i, N' i : ℕ+) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (PNat.ne_zero _)
  have h2 : (fun w : w877358 F ↦ Real.log (w.bound (∏ i, N' i))).support.Finite :=
    ((hL F).2.2.1 _ w595136).1.subset fun w hw h => hw (by simp only [w877358.bound, h, inv_one, max_self, Real.log_one])
  have hsum := finsum_le_finsum ((h1.union h2).subset (Function.support_sub _ _))
    (hfin.subset (Function.support_mul_subset_right _ _)) key
  rw [finsum_sub_distrib h1 h2, ((hL F).2.2.1 _ hx0).2, (hL F).2.2.2.1, ← mul_finsum] at hsum
  exact ⟨hfin, by linarith⟩

end w439130.v875870.w066109
