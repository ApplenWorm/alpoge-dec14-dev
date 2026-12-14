import P.M12641
import P.M17593
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
theorem w199964 {X : Type} {a : Germ w769829 X} {f : ℕ → X} (h : a = f) : ∀ᶠ n in w769829, w460362 a n = f n := h ▸ w146438 f
theorem w997124 {X : Type} [Nonempty X] {T : ℕ → Finset X} {e : ℕ} (h : ∀ᶠ n in w769829, (T n).card = e) :
    {x : Germ w769829 X | ∀ᶠ n in w769829, w460362 x n ∈ T n}.ncard = e := by
  obtain ⟨g, hg⟩ := (h.mono fun n h => show ∃ g : Fin e → X, g.Injective ∧ ∀ x, x ∈ T n ↔ ∃ i, x = g i from
    ⟨fun i => ((T n).equivFinOfCardEq h).symm i, Subtype.val_injective.comp (Equiv.injective _),
      fun x => ⟨fun m => ⟨(T n).equivFinOfCardEq h ⟨x, m⟩, by simp⟩, fun ⟨_, y⟩ => y ▸ Subtype.property _⟩⟩).choice
  have : {x : Germ w769829 X | ∀ᶠ n in w769829, w460362 x n ∈ T n} = Set.range fun i => ((fun n => g n i : ℕ → X) : Germ w769829 X) := by
    ext x
    refine (eventually_congr (hg.mono fun n a => a.2 _)).trans (Ultrafilter.eventually_exists_iff.trans
      (exists_congr fun i => ?_))
    exact ⟨fun a => ((w370679 x).symm.trans (Germ.coe_eq.2 a)).symm, fun a => w199964 a.symm⟩
  rw [this, Set.ncard_range_of_injective fun i j k => ((Germ.coe_eq.1 k).and hg).exists.elim fun n a => a.2.1 a.1]
  simp
theorem v698431 {x y : Fin 3 → Q} : (∃ c : Q, x = c • y) ↔ ∀ᶠ n in w769829, ∃ c : w687479, v821038 n x = c • v821038 n y := by
  refine ⟨fun ⟨c, e⟩ => (eventually_all.2 fun i => w256264 c (y i)).mono fun n h => ⟨w460362 c n, e ▸ funext h⟩, fun h => ?_⟩
  obtain ⟨c, h⟩ := h.choice
  refine ⟨(c : Germ w769829 w687479), funext fun i => w649216.2 ?_⟩
  filter_upwards [h, w256264 (c : Germ w769829 w687479) (y i), w146438 c] with n a b d
  exact (congrFun a i).trans (b.trans (congrArg (· * _) d)).symm
theorem w353377 {κ : Type} [Field κ] {A B : w704041 κ 2} {d : ℕ} (a : A.IsHomogeneous d) (b : B.IsHomogeneous d) : v099498 A B ∈ w669257 κ := by
  have x0 : algebraMap (w704041 κ 2) (w196953 κ) (X 0) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 0)
  have k : ∀ A : w704041 κ 2, A.IsHomogeneous d → ∃ y ∈ w669257 κ, algebraMap _ (w196953 κ) A = algebraMap (w704041 κ 2) _ (X 0) ^ d * y :=
    fun A h => ⟨aeval (fun i => v099498 (X i) (X 0)) A, Algebra.adjoin_le (S := (w669257 κ).toSubalgebra) (Set.range_subset_iff.2
      fun i => IntermediateField.subset_adjoin _ _ ⟨(i, 0), rfl⟩) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨A, rfl⟩),
      (DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom κ _ (w196953 κ))) A).trans ((congrArg (aeval · A)
        (funext fun i => (mul_div_cancel₀ _ x0).symm)).trans (E291425.w399216 h _ _))⟩
  obtain ⟨y, w223984, y2⟩ := k A a
  obtain ⟨z, w617143, w020316⟩ := k B b
  rw [v099498, y2, w020316, mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  exact div_mem w223984 w617143
theorem v384309 {κ W : Type} [Field κ] [Field W] (Θ : w704041 κ 2 →+* W) (h : ∀ A d, A.IsHomogeneous d → Θ A = 0 → A = 0) :
    ∃ θ : w196953 κ →+* RatFunc W, ∀ A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ (v099498 A B) = RatFunc.C (Θ A / Θ B) := by
  obtain ⟨g, g1, g2⟩ : ∃ g : w704041 κ 2 →+* RatFunc W, Function.Injective g ∧ ∀ A d, A.IsHomogeneous d →
      g A = RatFunc.C (Θ A) * RatFunc.X ^ d := by
    refine ⟨(algebraMap _ _).comp ((Polynomial.mapRingHom Θ).comp E291425.w572849.toRingHom), (IsFractionRing.injective _ _).comp
      ((injective_iff_map_eq_zero _).2 fun A z => ?_), fun A d a => by simp [E291425.w401423 a]⟩
    rw [← sum_homogeneousComponent A]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous _ _) (by
      simpa [E291425.w231890] using congrArg (·.coeff d) z)
  refine ⟨IsFractionRing.lift g1, fun A B d a b => ?_⟩
  rw [v099498, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, g2 A d a, g2 B d b,
    mul_div_mul_right _ _ (pow_ne_zero _ RatFunc.X_ne_zero), map_div₀]
theorem w150258 {κ : Type} [Field κ] (c : κ) : algebraMap κ (w196953 κ) c = v099498 (C c) 1 := by rw [v099498, map_one, div_one]; rfl

end w901613.w546555.U
