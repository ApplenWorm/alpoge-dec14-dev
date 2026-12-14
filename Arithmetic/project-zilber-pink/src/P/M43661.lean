import P.M27517
import P.M13361
import P.M11044
import P.M17883
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w175273.w733156
open Matrix Complex w581521 w581521.L w175273.S w175273.L w892357 Module
open w810138 (w300491 v460876 w805591 w073643)
open w228282 (v602622 w769232 toC w155687)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem v099498 {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) : finrank K (E.map f) + finrank K ↥(E ⊓ LinearMap.ker f) = finrank K E := by
  rw [← (f.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
theorem w322674 {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) (h : ∀ x ∈ E, f x = 0 → x = 0) : finrank K (E.map f) = finrank K E := by
  rw [← v099498 f E, show E ⊓ _ = ⊥ from eq_bot_iff.2 fun x k => h x k.1 k.2, finrank_bot, add_zero]
variable {n g r G : ℕ}
def w040329 (f : w295602 n ℚ →ₗ[ℚ] v460876 G ℚ) : w295602 n ℂ →ₗ[ℂ] v460876 G ℂ := Fintype.linearCombination ℂ fun i => toC (f (Pi.single i 1))
theorem w315064 (f : w295602 n ℚ →ₗ[ℚ] v460876 G ℚ) (φ : ℂ →ₗ[ℚ] ℚ) (μ : w295602 n ℂ) : (w040329 f μ).map φ = f (φ ∘ μ) := by
  rw [pi_eq_sum_univ' (φ ∘ μ), map_sum]
  ext i j
  simp [w040329, Fintype.linearCombination_apply, Matrix.sum_apply, toC, w228282.w129794.v228444]
theorem w157962 (φ : ℂ →ₗ[ℚ] ℚ) (x : w295602 n ℚ) : φ ∘ v508012 ℂ x = φ 1 • x := funext fun i => by
  simpa [v508012, mul_comm] using φ.map_smul (x i) 1
theorem w317487 (f : w295602 n ℚ →ₗ[ℚ] v460876 G ℚ) (x : w295602 n ℚ) : w040329 f (v508012 ℂ x) = w246276 ℂ (f x) := w577332 fun φ => by
  rw [w315064, w157962, map_smul, ← w000817, one_smul]
theorem w516847 (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : v460876 g ℂ) (v : w228282.w772616 g r ℂ) (S : w228282.w599178 r ℂ) :
    (v602622 c a v S).map φ = v602622 (φ c) (a.map φ) (v.map φ) (S.map φ) := by
  have : (vᵀ * J (Fin g) ℂ).map φ = (v.map φ)ᵀ * J (Fin g) ℚ := by
    rw [show J (Fin g) ℂ = w246276 ℂ (J (Fin g) ℚ) from Matrix.ext fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp [J, w246276, one_apply, apply_ite], w565251]; rfl
  rw [v602622, v602622, ← this]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (w228282.w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w228282.w694113 g r).surjective j <;>
    simp [w228282.w683382, one_apply, apply_ite φ]
theorem w121806 {U : w508236 n} {V : Submodule ℂ (w295602 n ℂ)} (h : ∀ u ∈ U, v508012 ℂ u ∈ V) : v015092 U ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem w320738 {U : w508236 n} {u} (h : u ∈ U) : v508012 ℂ u ∈ v015092 U := Submodule.subset_span ⟨u, h, rfl⟩
theorem w550136 {x y : w295602 n ℂ} (h : I • x = I • y) : x = y := smul_right_injective _ I_ne_zero h
def E (M : w427199 n ℂ) : Submodule ℂ (w295602 n ℂ) := LinearMap.ker (M + 1).mulVecLin
theorem v997628 {M : w427199 n ℂ} {x} : x ∈ E M ↔ M *ᵥ x = -x := by simp [E, add_eq_zero_iff_eq_neg]
def Q (M : w427199 n ℂ) (x : w295602 n ℂ) : w295602 n ℂ := (2 : ℂ)⁻¹ • (M *ᵥ M *ᵥ x - M *ᵥ x)
def ev (f : w295602 n ℚ →ₗ[ℚ] v460876 G ℚ) (T : w300491 G) : w295602 n ℂ →ₗ[ℂ] w300491 G where
  toFun x := w805591 T * w040329 f x * w073643 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem w688498 (f : w295602 n ℚ →ₗ[ℚ] v460876 G ℚ) (T : w300491 G) (x : w295602 n ℚ) : ev f T (v508012 ℂ x) = w805591 T * toC (f x) * w073643 T :=
  congrArg (fun A : v460876 G ℂ => w805591 T * A * w073643 T) (w317487 f x)
theorem w632412 {T : w300491 (g + r)} (d : (w228282.w676138 T).det ≠ 0) : w228282.w779923 T * w228282.w779923 T = -1 := by
  have : (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg]
  rw [w228282.w779923, mul_assoc, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← mul_assoc (fromBlocks _ _ _ _), this, neg_mul,
    one_mul, mul_neg, mul_nonsing_inv _ d.isUnit]
theorem w766155 {T : w300491 (g + r)} (d : (w228282.w676138 T).det ≠ 0) {A : v460876 (g + r) ℂ} (h : w228282.w779923 T * A = A * w228282.w779923 T - (2 * I) • A)
    (e : w805591 T * A * w073643 T = 0) : A = 0 := by
  obtain ⟨h1, h2⟩ := (w228282.w129794.w662334 T _).1 ((w228282.w129794.w211088 d _).2 rfl)
  have a : A * w073643 T = w073643 T * (A * w073643 T).toRows₂ := by
    rw [Matrix.mul_assoc, ← fromRows_toRows (A * w073643 T), w805591, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at e
    conv_rhs => rw [w073643, fromRows_mul, Matrix.one_mul, ← w073643, ← e, fromRows_toRows]
  have b : w228282.w779923 T * (A * w073643 T) = I • (A * w073643 T) := by rw [a, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, sub_eq_self, Matrix.smul_mul,
    smul_eq_zero_iff_right (by simp)] at b
  have c : w228282.w779923 T * (A * w228282.w129794.w536022 T) = (-3 * I) • (A * w228282.w129794.w536022 T) := by
    rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.smul_mul, ← sub_smul]; congr 1; ring
  have c' := congrArg (· * (A * w228282.w129794.w536022 T)) (w632412 d)
  simp only [Matrix.mul_assoc, Matrix.mul_smul, c, smul_smul, Matrix.neg_mul, Matrix.one_mul] at c'
  rw [← neg_one_smul ℂ (A * w228282.w129794.w536022 T), ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (by
    rw [show -3 * I * (-3 * I) - -1 = -8 by linear_combination 9 * I_mul_I]; simp)] at c'
  rw [← mul_nonsing_inv_cancel_right _ A d.isUnit, w228282.w129794.w487661, mul_fromCols, b, c', fromCols_zero, zero_mul]

variable {D : w194980 n} {μ₀ μ ν : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲) {P : Matrix (Fin B.w878712.n) (Fin n) ℚ} {U : w508236 n}
theorem w341922 (x y : w295602 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.w059037 x).2.1, mulVec_mulVec]
theorem w820195 {k : ℕ} {x : w295602 n ℚ} (h : x ∈ S.G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  have o : ∀ j, ∀ u ∈ S.G D ℚ j, (e.α *ᵥ x) ⬝ᵥ w825663 B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := fun j u t => by
    have := w519622 (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ x) (e.α *ᵥ u)
    rw [← w341922, ← w341922, show ad D.L ℚ D.w *ᵥ x = _ from h, show ad D.L ℚ D.w *ᵥ u = _ from t, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_vecMul_eq_zero (w084195 B.D.mem) (funext fun i => ?_)
  obtain ⟨u, t⟩ := (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (finrank_fin_fun ℚ).symm)).ge (Submodule.mem_top (x := Pi.single i 1))
  have : (e.α *ᵥ x) ⬝ᵥ w825663 B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := by
    rw [← v989340 (D := D) u]; simp only [mulVec_add, dotProduct_add, o _ _ (v674970 u), o _ _ (v881710 u), o _ _ (w066881 u), add_zero]
  rwa [show e.α *ᵥ u = _ from t, dotProduct_mulVec, dotProduct_single, mul_one] at this
theorem w697249 {x : w295602 n ℂ} (h : w040329 e.ρ x = 0) (k : w246276 ℂ e.α *ᵥ x = 0) : x = 0 := w967535 fun φ => e.inj.2.1 _
  (by rw [← w315064, h, Matrix.map_zero _ φ.map_zero]) (by rw [← w783970, k]; exact funext fun _ => φ.map_zero)
theorem w110904 (x y : w295602 n ℂ) : w040329 e.ρ (ad D.L ℂ x *ᵥ y) = w040329 e.ρ x * w040329 e.ρ y - w040329 e.ρ y * w040329 e.ρ x :=
  w121806 (U := ⊤) (V := LinearMap.eqLocus (w040329 e.ρ ∘ₗ (ad D.L ℂ x).mulVecLin)
    ((LinearMap.mulLeft ℂ (w040329 e.ρ x) - LinearMap.mulRight ℂ (w040329 e.ρ x)) ∘ₗ w040329 e.ρ)) (fun u _ => w577332 fun φ => by
      show (w040329 e.ρ (ad D.L ℂ x *ᵥ _)).map φ = (_ * w040329 e.ρ _ - w040329 e.ρ _ * _).map φ
      rw [w317487, Matrix.map_sub _ φ.map_sub, w565251, w222755, w315064, w315064, ← (e.w059037 _).2.2, ← S.w194913]
      exact congrArg _ (funext fun i => w759810 φ _ u)) (w101330.2 fun _ => trivial)
theorem w836961 (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) {A} : A ∈ (e.w573261 U).1 ↔ ∃ x ∈ U, e.ρ x = A :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    exact ⟨_, s x a y b, (e.w059037 x).2.2 y⟩⟩)).2 (fun _ k => k) h, fun h => LieSubalgebra.subset_lieSpan h⟩
variable (P) in
def H : Matrix (Fin B.E.n) (Fin n) ℚ := of fun i => Sum.elim P e.α (B.e.symm i)
theorem w982429 {R : Type} [Field R] (x : w295602 n R) : w246276 R (H e P) *ᵥ x = w234091.v780494 B.e (w246276 R P *ᵥ x) (w246276 R e.α *ᵥ x) := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp only [w234091.v780494, H, w246276, mulVec, dotProduct, map_apply, of_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.row] <;> rfl
theorem w005883 {R : Type} {x x' : w295602 B.w878712.n R} {y y' : w295602 B.D.n R} : w234091.v780494 B.e x y = w234091.v780494 B.e x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨funext fun i => by simpa [w234091.v780494] using congrFun h (B.e (.inl i)), funext fun i => by
    simpa [w234091.v780494] using congrFun h (B.e (.inr i))⟩, fun h => by rw [h.1, h.2]⟩
theorem w408703 {R : Type} [Field R] {x : w295602 n R} : w246276 R (H e P) *ᵥ x = 0 ↔ w246276 R P *ᵥ x = 0 ∧ w246276 R e.α *ᵥ x = 0 := by
  rw [w982429, ← w005883, show w234091.v780494 B.e (0 : w295602 _ R) 0 = 0 from funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [w234091.v780494]]
theorem w945494 {z : B.P r} : v337716 (B.v687841 z) = I • w246276 ℂ (H e P) *ᵥ ν ↔ v337716 (B.π (w228282.v918804 z.1)) = I • w246276 ℂ P *ᵥ ν ∧ v337716 z.2 = I • w246276 ℂ e.α *ᵥ ν := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_smul, w982429, ← w005883, show v337716 (B.v687841 z) = w234091.v780494 B.e (v337716 (B.π (w228282.v918804 z.1))) (v337716 z.2) from
    funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [w234091.v780494, v687841, v337716]]
variable (a : w481439)
include a
theorem w048372 : ∃ P : Matrix (Fin B.w878712.n) (Fin n) ℚ, ∀ x, B.ρ (P *ᵥ x) = w769232 (e.ρ x) := by
  choose c h using fun i => (B.w979631.2.1 _).1 (w730766 a (e.w059037 (Pi.single i 1)).1)
  refine ⟨(of c)ᵀ, fun x => ?_⟩
  rw [pi_eq_sum_univ' x]
  ext i j
  simp [mulVec_sum, mulVec_smul, Matrix.sum_apply, show ∀ k, (of c).row k = c k from fun _ => rfl, h, w769232]
theorem w100141 (m : μ ∈ v232593 D μ₀ U) : ∃ w ∈ U, e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = v602622 (-1) 0 v S := by
  obtain ⟨k, w456038, w475049⟩ := (e.pt μ _).1 ⟨m.1, rfl⟩
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ ((2 * I) • μ), w101330.1 ((v015092 U).smul_mem _ m.2) φ, ?_, ?_⟩
  · rw [← w783970, mulVec_smul, mul_smul, show I • w246276 ℂ e.α *ᵥ μ = _ from w456038.symm]
    exact funext fun i => by simp [φ, v337716]
  · rw [← w315064, map_smul, show (2 * I) • w040329 e.ρ μ = _ from w475049.symm, (a.l.w751528 g r _ k.1).2.2.1, w516847]
    refine ⟨_, _, congrFun₂ (congrArg₂ v602622 ?_ (Matrix.ext fun i j => by simp [φ, w228282.v708981])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem split (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ v232593 D μ₀ U) {d} (h : d ∈ U) (k : w769232 (e.ρ d) = 0) :
    ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  obtain ⟨w, w247127, w187560, v₀, S₀, w850106⟩ := w100141 e a m
  obtain ⟨c, b, v, S, -, -, q⟩ := (w294847 a).1 (e.w059037 d).1
  obtain rfl : b = 0 := (w913491 a c b v S).symm.trans (q ▸ k)
  have M := (a.l.w057649 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = v602622 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = v602622 0 0 (v + t • v) (S + t • (w228282.w601501 v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (s w w247127 x u)), by simp only [mulVec_add, mulVec_smul, w341922, w187560, w611040]; simp, by
      rw [map_add, map_smul, (e.w059037 w).2.2, q, w850106, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [w810138.w238469]) (by simp [w810138.w238469]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, w838305, w862646⟩ := st (-1) _ (add_mem h (U.smul_mem c w247127)) (v + c • v₀) (S + c • S₀) (by
    rw [map_add, map_smul, q, w850106, (M _ _ _ _ _ _ _ _ _).1]; simp)
  obtain ⟨y, w223984, y2, w501625⟩ := st (-2⁻¹) x x1 _ _ w862646
  refine ⟨y, w223984, w501625.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    rw [y2, w838305, mulVec_add, mulVec_smul, w187560, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show w228282.w601501 v₀ 0 = 0 by simp [w228282.w601501], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
variable (p : ∀ x, B.ρ (P *ᵥ x) = w769232 (e.ρ x))
include p
theorem w406139 (x : w295602 n ℚ) : H e P * ad D.L ℚ x = ad B.E.L ℚ (H e P *ᵥ x) * H e P := w231635 fun y => by
  have h := w982429 (R := ℚ) e (P := P)
  simp only [w108989] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, h, h, B.w938532.1, w341922, show P *ᵥ ad D.L ℚ x *ᵥ y = ad B.w878712.L ℚ (P *ᵥ x) *ᵥ P *ᵥ y from
    B.w979631.1 (by rw [B.w979631.2.2.2.1, p, p, p, (e.w059037 x).2.2]; exact w287354 a (e.w059037 x).1 (e.w059037 y).1)]
  simp [w234091.w283160, w234091.v780494, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_assoc]
theorem w812348 (x y : w295602 n ℂ) : w246276 ℂ (H e P) *ᵥ ad D.L ℂ x *ᵥ y = ad B.E.L ℂ (w246276 ℂ (H e P) *ᵥ x) *ᵥ w246276 ℂ (H e P) *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (w577332 fun φ => by rw [w222755, w565251, S.w194913, S.w194913, w783970, w406139 e a p])
omit a in
theorem w762706 : (e.w573261 U).2 = U.map (H e P).mulVecLin := le_antisymm (Submodule.span_le.2 fun _ ⟨x, u, _, h, k⟩ =>
  ⟨x, u, (w982429 e x).trans (by rw [k, B.w979631.1 (h.trans (p x).symm)]; rfl)⟩) fun _ ⟨x, u, h⟩ =>
    Submodule.subset_span ⟨x, u, _, p x, h.symm.trans (w982429 e x)⟩
theorem v288430 {T : w300491 (g + r)} (k : T ∈ w228282.w982834 g r) (h : w228282.w779923 T = (2 * I) • w040329 e.ρ ν) : v337716 (B.π (w228282.v918804 T)) = I • w246276 ℂ P *ᵥ ν := by
  have := congrArg w769232 h
  rw [(a.l.w751528 g r _ k).2.2.1, ((a.l.w057649 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1, B.w979631.2.2.2.2.2 (w228282.v918804 T) k.2, ← map_smul,
    show w769232 (w040329 e.ρ _) = w040329 B.ρ (w246276 ℂ P *ᵥ ((2 * I) • ν)) from w577332 fun φ => by rw [w315064, w783970, p, ← w315064]; rfl,
    show w228282.v708981 _ = w040329 B.ρ ((2 : ℂ) • v337716 (B.π (w228282.v918804 T))) from Matrix.ext fun i j => by
      simp [w228282.v708981, w040329, Fintype.linearCombination_apply, Matrix.sum_apply, v337716, w810138.toR, toC, Finset.mul_sum, mul_assoc], ← sub_eq_zero, ← map_sub] at this
  have := w967535 fun φ => B.w979631.1 ((w315064 B.ρ φ _).symm.trans (by rw [this, Matrix.map_zero _ φ.map_zero, map_zero]))
  rwa [mulVec_smul, mul_smul, ← smul_sub, smul_eq_zero_iff_right two_ne_zero, sub_eq_zero] at this
theorem w313175 (m : μ ∈ v202846 D μ₀) : e.σ μ ∈ B.X r ∧ w228282.w779923 (e.σ μ).1 = (2 * I) • w040329 e.ρ μ ∧ v337716 (B.v687841 (e.σ μ)) = I • w246276 ℂ (H e P) *ᵥ μ :=
  let ⟨k, w456038, w475049⟩ := (e.pt μ _).1 ⟨m, rfl⟩; ⟨k, w475049, (w945494 e).2 ⟨v288430 e a p k.1 w475049, w456038⟩⟩
theorem v620471 {l : B.L r} (m : μ ∈ v202846 D μ₀) : w668408 l (e.σ μ) ↔ (∀ A ∈ l.1, w155687 A) ∧ B.E.Sub l.2 ∧
    μ ∈ v015092 (l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin) := by
  obtain ⟨k, w456038, w475049⟩ := w313175 e a p m
  have h1 : w228282.w779923 (e.σ μ).1 ∈ w228282.v015092 l.1 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, e.ρ (φ ∘ μ) ∈ l.1 := by
    rw [w456038, Submodule.smul_mem_iff _ (by simp)]
    exact (w228282.w129794.w094216 (U := l.1.toSubmodule)).trans (forall_congr' fun φ => by rw [w315064]; rfl)
  have h2 : B.v687841 (e.σ μ) ∈ w398963 l.2 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, H e P *ᵥ (φ ∘ μ) ∈ l.2 := by
    simp only [← LT.A.w021289, w475049, Submodule.smul_mem_iff _ I_ne_zero, w101330, w783970]
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, w101330.2 fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨k.1, h.1, h1.2 fun φ =>
    (w101330.1 h.2.2 φ).1⟩, (B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.mapsTo k.1.2, k.2⟩, h.2.1, h2.2 fun φ => (w101330.1 h.2.2 φ).2⟩⟩
theorem w282723 (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ v232593 D μ₀ U) : w668408 (e.w573261 U) (e.σ μ) :=
  (v620471 e a p m.1).2 ⟨fun A h => let ⟨x, _, k⟩ := (w836961 e s).1 h; k ▸ (e.w059037 x).1, by
    rw [w762706 e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, w406139 e a p]⟩,
  w101330.2 fun φ => have u := w101330.1 m.2 φ; ⟨(w836961 e s).2 ⟨_, u, rfl⟩, (w762706 e p).ge ⟨_, u, rfl⟩⟩⟩
omit a p in
theorem w210872 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : v015092 (U.map A.mulVecLin) ≤ (v015092 U).map (w246276 ℂ A).mulVecLin :=
  w121806 (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, w320738 u, w358567 A x⟩)
theorem lift (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ v232593 D μ₀ U) {z} (h : w668408 (e.w573261 U) z) :
    z ∈ e.σ '' v232593 D μ₀ U := by
  obtain ⟨x, x1, w838305⟩ := (Submodule.span_le (p := (v015092 U).map (w040329 e.ρ))).2 (by
    rintro _ ⟨A, k, rfl⟩
    obtain ⟨x, u, rfl⟩ := (w836961 e s).1 k
    exact ⟨_, w320738 u, w317487 _ x⟩) ((w228282.v015092 _).smul_mem (2 * I)⁻¹ h.1.2.2)
  obtain ⟨y, w223984, y2⟩ := w210872 _ (w762706 e p ▸ (v015092 _).smul_mem I⁻¹ (LT.A.w021289.2 h.2.2.2))
  rw [eq_inv_smul_iff₀ (by simp), eq_comm] at w838305 y2
  replace y2 := (w945494 e).1 y2
  obtain ⟨k, ⟨w456038, w475049⟩, w303567⟩ := w121806 (U := U ⊓ LinearMap.ker P.mulVecLin) (V := ((v015092 U ⊓ LinearMap.ker (w040329 e.ρ)).map (w246276 ℂ e.α).mulVecLin).comap
    (w246276 ℂ e.α).mulVecLin) (fun d u => let ⟨d', b, c, q⟩ := split e a s m u.1 (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
      ⟨_, ⟨w320738 b, (w317487 _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (w358567 _ d').trans (q ▸ (w358567 _ d).symm)⟩)
    (w101330.2 fun φ => ⟨w101330.1 (sub_mem x1 w223984) φ, (w783970 φ P _).symm.trans (by
      rw [mulVec_sub, smul_right_injective _ I_ne_zero ((v288430 e a p h.1.1 w838305).symm.trans y2.1), sub_self]
      exact funext fun _ => φ.map_zero)⟩)
  have := (e.pt (x - k) z).2 ⟨⟨h.1.1, ((B.w938532.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = w246276 ℂ e.α *ᵥ _ by
    rw [mulVec_sub, show w246276 ℂ e.α *ᵥ k = w246276 ℂ e.α *ᵥ _ from w303567, mulVec_sub, sub_sub_cancel])),
    w838305.trans (congrArg _ (show _ = w040329 e.ρ _ by rw [map_sub, show w040329 e.ρ k = 0 from w475049, sub_zero]))⟩
  exact ⟨_, ⟨this.1, sub_mem x1 w456038⟩, this.2.symm⟩
variable (m : μ ∈ v202846 D μ₀)
include m
theorem v154339 (x) : (2 * I) • w040329 e.ρ (ad D.L ℂ μ *ᵥ x) = w228282.w779923 (e.σ μ).1 * w040329 e.ρ x - w040329 e.ρ x * w228282.w779923 (e.σ μ).1 := by
  rw [w110904, (w313175 e a p m).2.1, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem v273172 (x) : ad B.E.L ℂ (v337716 (B.v687841 (e.σ μ))) *ᵥ w246276 ℂ (H e P) *ᵥ x = I • w246276 ℂ (H e P) *ᵥ ad D.L ℂ μ *ᵥ x := by
  rw [w812348 e a p, (w313175 e a p m).2.2, w758509, smul_mulVec]
theorem top : w668408 (e.w573261 ⊤) (e.σ μ) := w282723 e a p (fun _ _ _ _ => trivial) ⟨m, w101330.2 fun _ => trivial⟩
theorem v409239 : (w228282.w676138 (e.σ μ).1).det ≠ 0 := (a.l.w751528 g r _ (w313175 e a p m).1.1).1
theorem w087246 (x) : Q (ad D.L ℂ μ) x ∈ E (ad D.L ℂ μ) := v997628.2 (by
  suffices ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x by rw [Q, mulVec_smul, mulVec_sub, ← smul_neg, neg_sub, this]
  refine sub_eq_zero.1 (w697249 e ?_ ((w408703 e (P := P)).1 ?_).2)
  · have := w632412 (v409239 e a p m)
    rw [(w313175 e a p m).2.1, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
      ← eq_inv_smul_iff₀ (by simp)] at this
    simp only [map_sub, w110904, mul_sub, sub_mul, ← mul_assoc, this]
    simp only [mul_assoc, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · have := congrArg (· *ᵥ w246276 ℂ (H e P) *ᵥ x) (w178239 (connectedComponentIn_subset _ _ (top e a p m).2.1))
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, v273172 e a p m, mulVec_smul] at this
    rw [smul_smul, I_mul_I, neg_one_smul, neg_inj] at this
    rw [mulVec_sub, w550136 this, sub_self])
theorem w105579 (x) : B.E.pm (B.v687841 (e.σ μ)) *ᵥ w246276 ℂ (H e P) *ᵥ x = w246276 ℂ (H e P) *ᵥ Q (ad D.L ℂ μ) x := by
  simp only [Q, w063846.pm, w063846.w046811, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, v273172 e a p m, mulVec_smul, mulVec_sub, smul_smul, I_mul_I]
  module
theorem w358612 (x) : ev e.ρ (e.σ μ).1 (ad D.L ℂ μ *ᵥ x) = -ev e.ρ (e.σ μ).1 x := (smul_right_inj (show 2 * I ≠ 0 by simp)).1 (by
  have d := v409239 e a p m
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, v154339 e a p m, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, w228282.w129794.w619254 d, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (w228282.w779923 _), ((w228282.w129794.w662334 _ _).1 ((w228282.w129794.w211088 d _).2 rfl)).1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module)
theorem v357555 : B.E.slice (e.w573261 ⊤).2 (B.v687841 (e.σ μ)) = (E (ad D.L ℂ μ)).map (w246276 ℂ (H e P)).mulVecLin := by
  rw [w762706 e p]
  refine le_antisymm (fun y h => ?_) ?_
  · obtain ⟨x, -, rfl⟩ := w210872 _ h.1
    obtain ⟨u, t⟩ := h.2
    refine ⟨_, w087246 e a p m x, (w105579 e a p m x).symm.trans ?_⟩
    simp only [mulVecLin_apply] at t ⊢
    rw [← t, mulVec_mulVec, w628068 (connectedComponentIn_subset _ _ (top e a p m).2.1)]
  · rintro _ ⟨x, h, rfl⟩
    refine ⟨w101330.2 fun φ => ⟨_, trivial, (w783970 φ _ x).symm⟩, _, (w105579 e a p m x).trans (congrArg (w246276 ℂ (H e P) *ᵥ ·) ?_)⟩
    simp only [Q, v997628.1 h, mulVec_neg]; module
theorem e2 : w228282.w457948 ((e.w573261 ⊤).1 ⊓ o153732 g r) (e.σ μ).1 =
    finrank ℂ ((E (ad D.L ℂ μ) ⊓ LinearMap.ker (w246276 ℂ (H e P)).mulVecLin).map (ev e.ρ (e.σ μ).1)) := by
  have s : ∀ x ∈ (⊤ : w508236 n), ∀ y ∈ (⊤ : w508236 n), ad D.L ℚ x *ᵥ y ∈ (⊤ : w508236 n) := fun _ _ _ _ => trivial
  refine congrArg (fun W : Submodule ℂ _ => finrank ℂ W) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x h =>
    w121806 (U := LinearMap.ker (H e P).mulVecLin) (fun u t => ?_) (w101330.2 fun φ => (w783970 φ _ x).symm.trans ?_)))
  · rintro _ ⟨A, ⟨u, v⟩, rfl⟩
    obtain ⟨x, -, rfl⟩ := (w836961 e s).1 u
    have v := ((w141864 a).1 v).2
    obtain ⟨y, -, w223984, y2⟩ := split e a s ⟨m, w101330.2 fun _ => trivial⟩ trivial v
    have t : H e P *ᵥ (x - y) = 0 := (w408703 e (R := ℚ)).2 ⟨B.w979631.1 (by rw [w108989, p, map_sub, w223984, sub_zero, v, map_zero]), by
      rw [w108989, mulVec_sub, y2, sub_self]⟩
    refine ⟨_, ⟨w087246 e a p m (v508012 ℂ (x - y)), (w105579 e a p m _).symm.trans (by rw [w358567, t]; simp [← Pi.zero_def])⟩, ?_⟩
    rw [Q, map_smul, map_sub, w358612 e a p m, w358612 e a p m, w688498, map_sub, w223984, sub_zero]
    beta_reduce
    module
  · exact Submodule.subset_span ⟨e.ρ u, ⟨(w836961 e s).2 ⟨u, trivial, rfl⟩, (w141864 a).2 ⟨(e.w059037 u).1, by
      rw [← p, show P *ᵥ u = 0 from ((w408703 e (R := ℚ)).1 t).1, map_zero]⟩⟩, (w688498 _ _ u).symm⟩
  · rw [show w246276 ℂ (H e P) *ᵥ x = 0 from h.2]; exact funext fun _ => φ.map_zero
theorem dim (w924829 : F.w311857) : w457948 (e.w573261 ⊤) (e.σ μ) = n - (ad D.L ℂ μ + 1).rank := by
  have u : (e.w573261 ⊤).2 ≤ Submodule.span ℚ {b | ∃ A ∈ (e.w573261 ⊤).1, w769232 A = B.ρ fun i => b (B.e (.inl i))} := by
    rw [w762706 e p]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.subset_span ⟨_, (w836961 e (U := ⊤) fun _ _ _ _ => trivial).2 ⟨x, trivial, rfl⟩, (p x).symm.trans (congrArg _ (funext fun i => by
      rw [mulVecLin_apply, show H e P *ᵥ x = _ from w982429 (R := ℚ) e x]; simp [w234091.v780494, w108989]))⟩
  have v := w322674 (ev e.ρ (e.σ μ).1) (E (ad D.L ℂ μ) ⊓ LinearMap.ker (w246276 ℂ (H e P)).mulVecLin) fun x h z => w697249 e (w766155 (v409239 e a p m) (by
    have := v154339 e a p m x
    rw [v997628.1 h.1, map_neg, smul_neg] at this
    rw [sub_eq_add_neg, this, add_sub_cancel]) z) ((w408703 e).1 h.2).2
  have w := (ad D.L ℂ μ + 1).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun ℂ)
  rw [w457948, inf_eq_left.2 u, ← (w924829 _ _ _ (w115923 (top e a p m).2)).2.2.2.2.2.2.1, v357555 e a p m, ← o153732, e2 e a p m, v, add_comm, v099498]
  exact eq_tsub_of_add_eq ((add_comm _ _).trans w)
omit p e m
theorem w979008 (x : w037870) (l1 : w436873) : w390190 := by
  intro n D μ₀ m g r B 𝔲 e
  obtain ⟨P, p⟩ := w048372 e a
  have M := a.l.w057649 g r
  have u0 : ∀ y ∈ D.u, e.α *ᵥ y = 0 := fun y h => w820195 e (k := 1) (D.low h)
  refine ⟨dim e a p (mem_connectedComponentIn m) x.w924829, ?_, fun U s μ h => ⟨w282723 e a p s h, fun k A u => ?_, Set.ext fun z =>
    ((((l1 g r B).2 _ _).1 (w282723 e a p s h)).2 z).trans ⟨lift e a p s h, fun ⟨ν, b, c⟩ => c ▸ w282723 e a p s b⟩⟩, fun l μ h k u => ?_⟩
  · have z : v602622 0 0 0 0 = (0 : v460876 (g + r) ℚ) := by simpa using (M.1 ℚ 0 0 (-1) 0 0 0 0 0 0).1.symm
    let f : w228282.w599178 r ℚ →ₗ[ℚ] v460876 (g + r) ℚ :=
      { toFun := v602622 0 0 0
        map_add' := fun S S' => by simpa using (M.1 ℚ         0 0 1 0 0 0 0 S S').1.symm
        map_smul' := fun t S => by simpa [z] using (M.1       ℚ 0 0 t 0 0 0 0 0 S).1.symm }
    rw [← w322674 f 𝔲 fun S _ q => ((M.1 ℚ 0 0 0 0 0 0 0      S 0).2.1.1 (q.trans z.symm)).2.2.2, ← w322674 e.ρ D.u fun y h q => e.inj.2.1 y q (u0 y h),
      show 𝔲.map f = D.u.map e.ρ from Submodule.ext fun       A => by
        simpa only [Submodule.mem_map, eq_comm, f, LinearMap.coe_mk, AddHom.coe_mk] using (M.2.2.1 𝔲 A).symm.trans (e.w419095.2 A)]
  · obtain ⟨y, b, rfl⟩ := (e.w419095.2 A).1 u
    exact (w836961 e s).2 ⟨y, k b, rfl⟩
  have t := (v620471 e a p h).1 k
  refine ⟨l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin, fun y b z c => ⟨show e.ρ _ ∈ l.1 from (e.w059037 y).2.2 z ▸ l.1.lie_mem b.1 c.1,
    show H e P *ᵥ _ ∈ l.2 by rw [mulVec_mulVec, w406139 e a p, ← mulVec_mulVec]; exact t.2.1 _ b.2 _ c.2⟩, fun y b => ?_,
    Set.ext fun ν => and_congr_right fun c => .symm (((((l1 g r B).2 _ _).1 k).2 _).trans ((v620471 e a p c).trans
      ⟨fun q => q.2.2, fun q => ⟨t.1, t.2.1, q⟩⟩))⟩
  have c := (e.w419095.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, q⟩ := (M.2.2.1 𝔲 _).1 c
  exact ⟨u c, show H e P *ᵥ y ∈ l.2 from ((w408703 e (R := ℚ)).2 ⟨B.w979631.1 (by rw [w108989, p, q, w913491 a, map_zero]), u0 y b⟩).symm ▸ zero_mem _⟩

end w175273.w733156
