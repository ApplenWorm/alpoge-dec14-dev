module
public import P.M78351

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912.w323727
open MvPolynomial

variable {G : ℕ → ℕ}

theorem w914967 (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem w424165 (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  nlinarith [w914967 hG b]

theorem w759716 (hG : w767388 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (w424165 hG _)

theorem w383997 (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact w759716 hG k _

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  let ⟨H, w152520, w954584, hH⟩ := hx
  ⟨H, w152520, w586498 h w954584, hH⟩

theorem w592472 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : w854558 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, w152520, -, hH⟩ := hx
  refine not_not.mp fun h => w152520 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

theorem w325191 {ι K : Type} [Field K] [CharZero K] {y : ι → K} {x : K}
    (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x) :
    ¬ AlgebraicIndependent ℚ (fun o : Option ι => o.elim x y) := fun h =>
  (AlgebraicIndependent.option_iff.mp h).2 hx

theorem w612647 {τ γ K : Type} [Field K] [CharZero K] (y : τ → K) (c : γ → K) :
    ∃ Y₂ J : Set K, Y₂ ⊆ Set.range y ∧ J ⊆ Set.range c ∪ Y₂ ∧
      AlgebraicIndependent (gen c) (Subtype.val : Y₂ → K) ∧
      AlgebraicIndependent ℚ (Subtype.val : J → K) ∧
      ∀ x : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x →
        IsAlgebraic (Algebra.adjoin ℚ J) x := by
  obtain ⟨Y₂, w049951⟩ := (AlgebraicIndependent.matroid (gen c) K).exists_isBasis (Set.range y)
  obtain ⟨J, w513829⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c ∪ Y₂)
  have w780335 := AlgebraicIndependent.matroid_isBasis_iff.mp w049951
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp w513829
  refine ⟨Y₂, J, w780335.2.1, hJ'.2.1, w780335.1, hJ'.1, fun x hx =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (R := ℚ) (S := K) (t := J) ?_ hx⟩
  rintro _ ⟨⟨i, rfl⟩, -⟩
  rw [AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis w513829]
  have h1 : IsAlgebraic (IntermediateField.adjoin (gen c) Y₂) (y i) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (w780335.2.2 _ ⟨i, rfl⟩)
  have h2 : IsAlgebraic ((IntermediateField.adjoin (gen c) Y₂).restrictScalars ℚ) (y i) := h1
  rw [IntermediateField.adjoin_adjoin_left] at h2
  exact IntermediateField.isAlgebraic_adjoin_iff.mp h2

theorem w416535 {K : Type} [Field K] [CharZero K] {L F : IntermediateField ℚ K}
    (h : L ≤ F) {s : Set K} {x : K} (hx : x ∈ Submodule.span L s) : x ∈ Submodule.span F s := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : F) hx

theorem w259308 (hG : w767388 G) (w890316 : v801307 G) (w050874 : w199437 G)
    (E : w198150) {g e : ℕ} {γ ι B Y : Type} [Fintype ι] (c : γ → E.K)
    (hc : ∀ i, w854558 g E.y (c i)) (w112245 : g ≤ e) (hι : Fintype.card ι ≤ e) (y₂ : Y → E.K)
    (hy₂ : AlgebraicIndependent (gen c) y₂) (R : Option ι → B → MvPolynomial (Y ⊕ γ) ℤ)
    (hR : ∀ k b, v992012 e (R k b)) (a : ι → E.K) (ha : ∀ j, a j ∈ gen c)
    (w050337 : ∀ b, aeval (Sum.elim y₂ c) (R none b) =
      ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b)) :
    ∃ a' : ι → E.K, (∀ j, a' j ∈ gen c ∧ w854558 (G (G e)) E.y (a' j)) ∧
      ∀ b, aeval (Sum.elim y₂ c) (R none b) =
        ∑ j, a' j * aeval (Sum.elim y₂ c) (R (some j) b) := by
  classical
  let w809109 : γ → gen c := fun i => ⟨c i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial γ ℤ →+* gen c := aeval (R := ℤ) w809109
  let f : MvPolynomial (Y ⊕ γ) ℤ → (Y →₀ ℕ) → E.K := fun P m =>
    (ψ ((sumAlgEquiv ℤ Y γ P).coeff m) : E.K)
  have hf : ∀ P m, f P m = aeval c ((sumAlgEquiv ℤ Y γ P).coeff m) := fun P m => by
    change algebraMap (gen c) E.K (aeval w809109 _) = _
    rw [← aeval_algebraMap_apply]
    rfl
  have w000881 : ∀ P, aeval y₂ (map ψ (sumAlgEquiv ℤ Y γ P)) = aeval (Sum.elim y₂ c) P := fun P => by
    rw [w630738]
    rfl
  have key : ∀ a : ι → E.K, (∀ j, a j ∈ gen c) → ∀ b,
      (aeval (Sum.elim y₂ c) (R none b) = ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) ↔
        ∀ m, f (R none b) m = ∑ j, a j * f (R (some j) b) m) := by
    intro a ha b
    let w967804 : ι → gen c := fun j => ⟨a j, ha j⟩
    let Φ := map ψ (sumAlgEquiv ℤ Y γ (R none b)) -
      ∑ j, C (w967804 j) * map ψ (sumAlgEquiv ℤ Y γ (R (some j) b))
    have h1 : aeval y₂ Φ = aeval (Sum.elim y₂ c) (R none b) -
        ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) := by
      simp [Φ, w000881, w967804]
    have h2 : ∀ m, ((Φ.coeff m : gen c) : E.K) =
        f (R none b) m - ∑ j, a j * f (R (some j) b) m := by
      intro m
      simp [Φ, f, w967804, coeff_map]
    rw [← sub_eq_zero, ← h1]
    constructor
    · intro h m
      have hΦ : Φ = 0 := hy₂ (by rw [h, map_zero])
      rw [← sub_eq_zero, ← h2, hΦ]
      simp
    · intro h
      have hΦ : Φ = 0 := by
        ext m
        have := h2 m
        rw [h m, sub_self] at this
        exact_mod_cast this
      rw [hΦ, map_zero]
  have hentry : ∀ k b m, f (R k b) m ∈ gen c ∧ w854558 (G e) E.y (f (R k b) m) := fun k b m =>
    ⟨SetLike.coe_mem _, (w890316 E e γ).1 c _ (fun l => w968506 w112245 (hc l))
      ⟨_, 1, w887712 (hR k b) m, w586498 (Nat.zero_le _) w002415,
        by simp, by rw [hf]; simp⟩⟩
  obtain ⟨a', ha', w417855⟩ := w050874 E (G e) (gen c) (B × (Y →₀ ℕ)) ι
    (fun p j => f (R (some j) p.1) p.2) (fun p => f (R none p.1) p.2)
    (hι.trans (w424165 hG e)) (fun p => ⟨hentry _ _ _, fun j => hentry _ _ _⟩)
    ⟨a, fun p => by rw [(key a ha p.1).mp (w050337 p.1) p.2]; simp [mul_comm]⟩
  refine ⟨a', ha', fun b => (key a' (fun j => (ha' j).1) b).mpr fun m => ?_⟩
  rw [← w417855 (b, m)]
  simp [mul_comm]

end w439130.V.w618655.v074912.w323727
