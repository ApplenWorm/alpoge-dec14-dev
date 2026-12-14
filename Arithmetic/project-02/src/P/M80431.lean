module
public import P.M20018
public import P.M26443

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 MvPolynomial

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

private theorem w417468 {α : Type} {m : ℕ} (μ : α →₀ ℕ) (hμ : Finsupp.weight 1 μ = m) :
    ∃ τ : Fin m → α, ∀ (L : Type) [CommMonoid L] (f : α → L), ∏ i, f (τ i) = μ.prod fun a n => f a ^ n := by
  classical
  obtain ⟨l, w109504⟩ : ∃ l, l = μ.toMultiset.toList := ⟨_, rfl⟩
  have hl : l.length = m := by
    rw [w109504, Multiset.length_toList, Finsupp.card_toMultiset, ← hμ, Finsupp.weight_apply]
    exact Finsupp.sum_congr fun _ _ => by simp
  subst hl
  refine ⟨fun i => l[i.1], fun L _ f => ?_⟩
  rw [Fin.prod_univ_fun_getElem, w109504, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp [Finsupp.prod, Finsupp.count_toMultiset]

private theorem w793572 {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m r : Type} [Fintype m]
    [Fintype r] (A : Matrix m r F) (g : r → F) (b : m → V) :
    ∑ l, g l • ∑ j, A j l • b j = ∑ j, (A.mulVec g) j • b j := by
  simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

private theorem w085321 {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m : Type} [Fintype m]
    {b : m → V} (hb : LinearIndependent F b) {u v : m → F} (h : ∑ j, u j • b j = ∑ j, v j • b j) : u = v := by
  have := Fintype.linearIndependent_iff.mp hb (u - v) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem w638511 {α : Type} [Finite α] {m : ℕ} (e : ∀ o, α → K o) (M : Ω → ℕ)
    (b : ∀ o, Fin (M o) → K o) (T : ∀ o, (Fin m → α) → Fin (M o) → F o) (hT : ∀ o τ j, ht (T o τ j) ≤ H o)
    (w706548 : ∀ o τ, ∏ i, e o (τ i) = ∑ j, T o τ j • b o j) (P : MvPolynomial α (w314732 F H))
    (hP : P.IsHomogeneous m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o, ∃ y : Fin (M o) → F o, (∀ j, ht (y j) ≤ C * max 1 (H o)) ∧
      aeval (e o) (P.map (w314732.v080867 o)) = ∑ j, y j • b o j := by
  classical
  obtain ⟨C, w819175, hC⟩ := w314732.w049398 P
  choose τ hτ using fun μ : P.support => w417468 μ.1 (hP (mem_support_iff.mp μ.2))
  set S := P.support.attach
  refine ⟨Real.log S.card + S.card * (C + 1), by positivity, fun o =>
    ⟨fun j => ∑ μ ∈ S, (P.coeff μ.1).1 o * T o (τ μ) j, fun j => ?_, ?_⟩⟩
  · have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    refine (w718574 _ _).trans ?_
    have hs : ∑ μ ∈ S, ht ((P.coeff μ.1).1 o * T o (τ μ) j) ≤ ∑ μ ∈ S, (C + 1) * max 1 (H o) :=
      Finset.sum_le_sum fun μ _ => (w748277 _ _).trans <| by
        have h1 : ht ((P.coeff μ.1).1 o) ≤ C * max 1 (H o) := by simpa [MvPolynomial.coeff_map] using hC μ.1 o
        linarith [hT o (τ μ) j, le_max_right 1 (H o)]
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hl := Real.log_natCast_nonneg S.card
    nlinarith
  · conv_lhs => rw [P.as_sum, ← Finset.sum_attach]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, w314732.w297772,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← hτ μ, w706548, ← Algebra.smul_def, Finset.smul_sum]
    simp only [smul_smul]

theorem w314732.w745916 {α ι : Type} [Finite α] [Fintype ι] {m : ℕ} (e : ∀ o, α → K o)
    (he : ∀ o, w839453 (F o) m (e o) (H o)) (Φ : ι → MvPolynomial α (w314732 F H))
    (Ψ : MvPolynomial α (w314732 F H)) (hΦ : ∀ i, (Φ i).IsHomogeneous m) (hΨ : Ψ.IsHomogeneous m)
    (h : ∀ o, aeval (e o) (Ψ.map (w314732.v080867 o)) ∈
      Submodule.span (F o) (Set.range fun i => aeval (e o) ((Φ i).map (w314732.v080867 o)))) :
    ∃ c : ι → w314732 F H, ∀ o, aeval (e o) (Ψ.map (w314732.v080867 o)) =
      ∑ i, (c i).1 o • aeval (e o) ((Φ i).map (w314732.v080867 o)) := by
  classical
  have w681963 : ∀ o, ∃ (M : ℕ) (b : Fin M → K o), LinearIndependent (F o) b ∧ ∀ τ : Fin m → α,
      ∃ T : Fin M → F o, (∀ j, ht (T j) ≤ H o) ∧ ∏ i, e o (τ i) = ∑ j, T j • b j := he
  choose M b hb hT using w681963
  choose T w438916 w971312 using hT
  obtain ⟨w327502, w910149, hψ⟩ := w638511 e M b T w438916 w971312 Ψ hΨ
  choose w504440 w994389 w333448 using hψ
  choose w618107 w573403 w140745 using fun i => w638511 e M b T w438916 w971312 (Φ i) (hΦ i)
  choose w860459 hyΦ w076390 using w140745
  choose w230289 w854885 w050874 using fun k : ℕ => w709872 (Fin k)
  set D := ∑ k ∈ Finset.range (Fintype.card ι + 1), w230289 k
  set w708367 := w327502 + ∑ i, w618107 i
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => w854885 k
  have w807650 : 0 ≤ w708367 := add_nonneg w910149 (Finset.sum_nonneg fun i _ => w573403 i)
  have w050337 : ∀ o, ∃ c : ι → F o, (∀ i, ht (c i) ≤ D * (w708367 * max 1 (H o) + 1)) ∧
      aeval (e o) (Ψ.map (w314732.v080867 o)) =
        ∑ i, c i • aeval (e o) ((Φ i).map (w314732.v080867 o)) := by
    intro o
    set φ : ι → K o := fun i => aeval (e o) ((Φ i).map (w314732.v080867 o))
    obtain ⟨κ, a, ha, w477261, hli⟩ : ∃ (κ : Type) (a : κ → ι), Function.Injective a ∧
        Submodule.span (F o) (Set.range (φ ∘ a)) = Submodule.span (F o) (Set.range φ) ∧
        LinearIndependent (F o) (φ ∘ a) := exists_linearIndependent' (F o) φ
    have : Finite κ := Finite.of_injective a ha
    set k := Nat.card κ
    set w977435 := Finite.equivFin κ
    set a' : Fin k → ι := a ∘ w977435.symm
    have ha' : Function.Injective a' := ha.comp w977435.symm.injective
    have w382661 : LinearIndependent (F o) (φ ∘ a') := hli.comp _ w977435.symm.injective
    have w487726 : Submodule.span (F o) (Set.range (φ ∘ a')) = Submodule.span (F o) (Set.range φ) := by
      rw [← w477261]
      exact congrArg _ (w977435.symm.surjective.range_comp (φ ∘ a))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).mp (by rw [w487726]; exact h o)
    set A : Matrix (Fin (M o)) (Fin k) (F o) := Matrix.of fun j l => w860459 (a' l) o j
    have hφA : ∀ l, φ (a' l) = ∑ j, A j l • b o j := fun l => w076390 (a' l) o
    have hA : LinearIndependent (F o) A.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have w817546 : A.mulVec g = 0 := by
        funext j
        have := congrFun hg j
        simpa [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm] using this
      refine Fintype.linearIndependent_iff.mp w382661 g ?_
      simp only [Function.comp_apply, hφA]
      rw [w793572 A g (b o), w817546]
      simp
    have w057948 : A.mulVec d = w504440 o := w085321 (hb o) (by
      rw [← w793572, ← w333448 o, ← hd]
      simp only [Function.comp_apply, hφA])
    have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    have hB0 : 0 ≤ w708367 * max 1 (H o) := mul_nonneg w807650 (by linarith)
    have w010422 : ∀ j l, ht (A j l) ≤ w708367 * max 1 (H o) := fun j l => (hyΦ (a' l) o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le w910149
        (Finset.single_le_sum (fun i _ => w573403 i) (Finset.mem_univ _))) (by linarith))
    have w593853 : ∀ j, ht (w504440 o j) ≤ w708367 * max 1 (H o) := fun j => (w994389 o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => w573403 i)) (by linarith))
    have w484462 := w050874 k (F o) (Fin (M o)) A (w504440 o) d _ hB0 hA w010422 w593853 w057948
    have hk : k ≤ Fintype.card ι := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective a ha
    have w352744 : w230289 k ≤ D :=
      Finset.single_le_sum (fun k _ => w854885 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    refine ⟨Function.extend a' d 0, fun i => ?_, ?_⟩
    · by_cases hi : ∃ l, a' l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [ha'.extend_apply]
        exact (w484462 l).trans (mul_le_mul_of_nonneg_right w352744 (by linarith))
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, w158926]
        exact mul_nonneg hD0 (by linarith)
    · rw [← hd]
      refine Fintype.sum_of_injective a' ha' _ _ (fun i hi => ?_) fun l => ?_
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]
      · rw [ha'.extend_apply]
        rfl
  choose c hc w215363 using w050337
  refine ⟨fun i => ⟨fun o => c o i, w314732.v674953.mpr ⟨D * (w708367 + 1), fun o => (hc o i).trans ?_⟩⟩, w215363⟩
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) hD0, mul_nonneg hD0 w807650]

end w439130.w250134
