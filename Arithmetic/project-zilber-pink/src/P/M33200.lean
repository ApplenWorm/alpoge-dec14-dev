import P.M30047
import P.M43661
import P.M21989
import P.M24192

set_option autoImplicit false
noncomputable section
namespace w175273.w171972
open Matrix Complex w581521 w581521.L w175273.S w175273.L w175273.w733156 w892357 w228282.LT.w605654
open w234091.w544874 (w426023 w416178 w621325 w626122 w584070 w910076 w150287)
open w810138 (w300491 v460876)
open w228282 (v602622 w769232 w155687 w496204 w228578)
open w228282.w753698 (w682522 w097241 w410701 w177391 w015647 w592851)
open Sum (inl inr)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w836718 {M S : Type} [SetLike S M] {s : S} {x y : M} (h : x = y) (m : y ∈ s) : x ∈ s := h ▸ m
theorem w731518 {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ w228282.w534672 ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  let ε := Fintype.equivFin ι
  have k : ∀ {R : Type} (x : ι → R), (x ∘ ε.symm) ∘ ε = x := fun x => funext fun i => congrArg x (ε.symm_apply_apply i)
  have := w395428 (U := U.comap (LinearMap.funLeft ℚ ℚ ε)) (y := y ∘ ε.symm)
  refine ⟨fun h φ => w836718 (k (φ ∘ y)).symm (this.1 ?_ φ), fun h => w836718 (k y).symm ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε.symm))).2 ?_ h
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε.symm, (w836718 (s := U) (k x) u :), rfl⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε))).2 ?_
      (this.2 fun φ => (w836718 (k (φ ∘ y)) (h φ) :))
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε, u, rfl⟩

variable {n g r : ℕ} {D : w194980 n} {μ₀ μ ν : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
  {P : Matrix (Fin B.w878712.n) (Fin n) ℚ} {E₂ : w063846} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n}
def w987681 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] v460876 ((g + g) + (r + r)) ℚ where
  toFun x := w496204 (e.ρ (x ∘ inl)) (e.ρ (x ∘ inr))
  map_add' x y := by rw [w682522, ← map_add, ← map_add]; rfl
  map_smul' c x := by rw [w410701, ← map_smul, ← map_smul]; rfl
variable (P e₂) in
def w432737 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] w295602 E₂.n ℚ where
  toFun x := w426023 e₂ (H e P *ᵥ x ∘ inl) (H e P *ᵥ x ∘ inr)
  map_add' x y := by rw [w416178, ← mulVec_add, ← mulVec_add]; rfl
  map_smul' c x := by rw [w621325, ← mulVec_smul, ← mulVec_smul]; rfl
variable (D) in
abbrev w583709 (x y : Fin n ⊕ Fin n → ℚ) : Fin n ⊕ Fin n → ℚ :=
  Sum.elim (ad D.L ℚ (x ∘ inl) *ᵥ y ∘ inl) (ad D.L ℚ (x ∘ inr) *ᵥ y ∘ inr)
theorem w612451 (x y : Fin n ⊕ Fin n → ℚ) : w987681 e (w583709 D x y) = ⁅w987681 e x, w987681 e y⁆ :=
  (congrArg₂ w496204 ((e.w059037 _).2.2 _) ((e.w059037 _).2.2 _)).trans (by rw [← w097241, ← w600590, ← w600590]; rfl)

variable (a : w481439)
include a
theorem w602153 : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ v202846 D μ₀, e.α *ᵥ (φ ∘ μ) = 0 ∧ ∃ v S, e.ρ (φ ∘ μ) = v602622 (-1) 0 v S := by
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ₗ LinearMap.mulLeft ℚ (2 * I), fun μ m => show e.α *ᵥ (φ ∘ ((2 * I) • μ)) = 0 ∧ ∃ v S, e.ρ (φ ∘ ((2 * I) • μ)) = _ from ?_⟩
  obtain ⟨k, w456038, w475049⟩ := (e.pt μ _).1 ⟨m, rfl⟩
  constructor
  · rw [← w783970, mulVec_smul, mul_smul, show I • w246276 ℂ e.α *ᵥ μ = _ from w456038.symm]
    exact funext fun i => by simp [φ, v337716]
  · rw [← w315064, map_smul, show (2 * I) • w040329 e.ρ μ = _ from w475049.symm, (a.l.w751528 g r _ k.1).2.2.1, w516847]
    refine ⟨_, _, congrFun₂ (congrArg₂ v602622 ?_ (Matrix.ext fun i j => by simp [φ, w228282.v708981])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem w883369 {w d x y z : w295602 n ℚ} {c : ℚ} (w187560 : e.α *ᵥ w = 0) (w850106 : ∃ v S, e.ρ w = v602622 (-1) 0 v S) (q : ∃ v S, e.ρ d = v602622 c 0 v S)
    (hx : x = d + c • w) (hy : y = x + (-1 : ℚ) • ad D.L ℚ w *ᵥ x) (hz : z = y + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ y) :
    e.ρ z = 0 ∧ e.α *ᵥ z = e.α *ᵥ d := by
  obtain ⟨v₀, S₀, w850106⟩ := w850106
  obtain ⟨v, S, q⟩ := q
  have M := (a.l.w057649 g r).1 ℚ
  have st : ∀ (t : ℚ) x v S, e.ρ x = v602622 0 0 v S →
      e.ρ (x + t • ad D.L ℚ w *ᵥ x) = v602622 0 0 (v + t • v) (S + t • (w228282.w601501 v₀ v + (2 : ℚ) • S)) := fun t x v S q => by
    rw [map_add, map_smul, (e.w059037 w).2.2, q, w850106, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [w810138.w238469]) (by simp [w810138.w238469]),
      (M _ _ _ _ _ _ _ _ _).1]; simp
  have := st (-2⁻¹) y _ _ (hy ▸ st (-1) x (v + c • v₀) (S + c • S₀) (by
    rw [hx, map_add, map_smul, q, w850106, (M _ _ _ _ _ _ _ _ _).1]; simp))
  refine ⟨hz ▸ this.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    simp only [hz, hy, hx, mulVec_add e.α, mulVec_smul e.α, w341922, w187560, w611040, zero_mulVec, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show w228282.w601501 v₀ 0 = 0 by simp [w228282.w601501], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
omit e in
theorem w382147 (w419095 : w228282.w642562.w886607 𝔲) {T : w300491 (g + r)} (h : T ∈ w228282.w982834 g r) {A} (u : A ∈ w228282.v482476 g 𝔲) :
    ∃ Z ∈ w228282.v460018 (w228282.v482476 g 𝔲) T, ∃ φ : ℂ →ₗ[ℚ] ℚ, (w228282.w779923 Z - w228282.w779923 T).map φ = A := by
  have M := a.l.w057649 g r
  obtain ⟨S, s, rfl⟩ := (M.2.2.1 𝔲 A).1 u
  obtain ⟨w617143, w020316, w209388, w574720, -⟩ := (a.l.w176739 g r).2.1 _ h.2 (w228282.w340883 T) (w228282.w833695 T + w246276 ℂ S)
    (((a.l.w176739 g r).1 T h).2.1.add ((w419095 S s).map _))
  generalize w228282.v749107 _ _ _ = Z at w617143 w020316 w209388 w574720
  replace w020316 : w228282.v918804 Z = w228282.v918804 T := w020316
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, (w228282.w779923 Z - w228282.w779923 T).map φ = v602622 0 0 0 (φ (2 * I) • S) := fun φ => by
    rw [(a.l.w751528 g r _ w617143).2.2.1, (a.l.w751528 g r _ h).2.2.1, w020316, w209388, w574720, sub_eq_add_neg (v602622 _ _ _ _), ← neg_one_smul ℂ (v602622 _ _ _ _),
      (M.1 ℂ _ _ _ _ _ _ _ _ _).1, w516847, ← w000817]
    simp only [neg_mul, one_mul, neg_smul, one_smul, add_neg_cancel, map_zero, Matrix.map_zero _ φ.map_zero]
    congr 2
    module
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one ℚ (show (2 * I : ℂ) ≠ 0 by simp)
  exact ⟨Z, ⟨w617143, w228282.w753698.w101330.2 fun φ => (M.2.2.1 𝔲 _).2 ⟨_, 𝔲.smul_mem _ s, k φ⟩⟩, φ, by rw [k, f, one_smul]⟩
omit e in
theorem w301269 {T T' Z Z' : w300491 (g + r)} (h : w228578 T T' ∈ w228282.w982834 _ _) (h' : w228578 Z Z' ∈ w228282.w982834 _ _) (φ : ℂ →ₗ[ℚ] ℚ) :
    (w228282.w779923 (w228578 Z Z') - w228282.w779923 (w228578 T T')).map φ = w496204 ((w228282.w779923 Z - w228282.w779923 T).map φ) ((w228282.w779923 Z' - w228282.w779923 T').map φ) := by
  rw [w787954 a.l.w751528 _ _ h, w787954 a.l.w751528 _ _ h', w097241, w360105 _ φ.map_zero]

variable (p : ∀ x, B.ρ (P *ᵥ x) = w769232 (e.ρ x))
include p
theorem v569708 {x y t w : w295602 n ℚ} {c : ℚ} (w187560 : e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = v602622 (-1) 0 v S) (h : e.ρ x = e.ρ t)
    (k : H e P *ᵥ y = H e P *ᵥ t) (l : ∀ j, e.ρ (x - y) *ᵥ w228282.low ℚ g j = c • w228282.low ℚ g j) {x₁ x₂ x₃} (h₁ : x₁ = x - y + -c • w)
    (h₂ : x₂ = x₁ + (-1 : ℚ) • ad D.L ℚ w *ᵥ x₁) (h₃ : x₃ = x₂ + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ x₂) : t = x - x₃ := by
  obtain ⟨w456038, w475049⟩ := (w408703 e (R := ℚ) (x := y - t)).1 ((mulVec_sub _ _ _).trans (sub_eq_zero.2 k))
  rw [w108989, mulVec_sub, sub_eq_zero] at w456038 w475049
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.w057649 g r).2.1 ℚ _ (-c)).1 ⟨(e.w059037 (x - y)).1.1, by simpa only [neg_neg] using l⟩
  obtain rfl : b = 0 := (w913491 a (-c) b v S).symm.trans (by rw [← q, ← p, mulVec_sub, w456038, map_sub, p, p, h, sub_self])
  obtain ⟨s1, s2⟩ := w883369 e a w187560.1 w187560.2 ⟨v, S, q⟩ h₁ h₂ h₃
  exact sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, map_sub, s1, h, sub_zero, sub_self])
    (by rw [mulVec_sub, mulVec_sub, s2, mulVec_sub, w475049, sub_sub_cancel, sub_self]))
variable (q : w234091.w028215 (E := E₂) e₂)
include q
theorem w216452 (x y : Fin n ⊕ Fin n → ℚ) : w432737 e P e₂ (w583709 D x y) = ad E₂.L ℚ (w432737 e P e₂ x) *ᵥ w432737 e P e₂ y :=
  have h : ∀ x y, H e P *ᵥ ad D.L ℚ x *ᵥ y = ad B.E.L ℚ (H e P *ᵥ x) *ᵥ H e P *ᵥ y := fun x y => by
    rw [mulVec_mulVec, w406139 e a p, mulVec_mulVec]
  (congrArg₂ (w426023 e₂) (h _ _) (h _ _)).trans ((congrArg (· *ᵥ _) (q.1 ℚ _ _)).trans (w150287 _ _ (_, _))).symm
theorem v224196 {𝔥} {G : w508236 E₂.n} (m : μ ∈ v202846 D μ₀) (m' : ν ∈ v202846 D μ₀) : v033979 B B e₂ 𝔥 G (e.σ μ) (e.σ ν) ↔ (∀ A ∈ 𝔥, w155687 A) ∧
    E₂.Sub G ∧ ∀ φ : ℂ →ₗ[ℚ] ℚ, w987681 e (φ ∘ Sum.elim μ ν) ∈ 𝔥 ∧ w432737 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
  obtain ⟨k, w456038, w475049⟩ := w313175 e a p m
  obtain ⟨l, l1, w079641⟩ := w313175 e a p m'
  have b := ((a.l.w055765 g r g r).1 _ _).1.2 ⟨k.1, l.1⟩
  have h1 : w228282.w779923 (w228578 (e.σ μ).1 (e.σ ν).1) ∈ w228282.v015092 𝔥 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, w987681 e (φ ∘ Sum.elim μ ν) ∈ 𝔥 := by
    rw [w787954 a.l.w751528 _ _ b, w456038, l1, ← w410701, Submodule.smul_mem_iff _ (by simp)]
    exact w228282.w753698.w101330.trans (forall_congr' fun φ => by rw [w360105 _ φ.map_zero, w315064, w315064]; rfl)
  have h2 : w234091.v780494 e₂ (B.v687841 (e.σ μ)) (B.v687841 (e.σ ν)) ∈ w398963 G ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, w432737 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
    rw [← LT.A.w021289, show v337716 (w234091.v780494 e₂ _ _) = w426023 e₂ (v337716 _) (v337716 _) from w626122 _ _ ofReal, w475049, w079641, ← w621325,
      Submodule.smul_mem_iff _ I_ne_zero, w101330]
    exact forall_congr' fun φ => by rw [show φ ∘ w426023 e₂ _ _ = w426023 e₂ (φ ∘ _) (φ ∘ _) from w626122 _ _ φ, w783970, w783970]; rfl
  have x : ∀ z ∈ B.X r, B.v687841 z ∈ B.E.X := fun z k => (B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨b, h.1, h1.2 fun φ => (h.2.2 φ).1⟩,
    (q.2.1 _ _).2 ⟨x _ k, x _ l⟩, h.2.1, h2.2 fun φ => (h.2.2 φ).2⟩⟩

theorem v122109 {G} (m : μ ∈ v202846 D μ₀) (t : w253276 D G) (ne : (v892529 D μ₀ μ G).Nonempty) :
    ∃ 𝔥 G₂, v795985 𝔲 𝔥 ∧ {z | v033979 B B e₂ 𝔥 G₂ (e.σ μ) z} = e.σ '' v892529 D μ₀ μ G := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 (g + g) (r + r)).2.1
  have M := (a.l.w055765 g r g r).1
  let 𝔨 : w810138.Lie ((g + g) + (r + r)) := { G.map (w987681 e) with
    lie_mem' := by
      rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
      exact ⟨_, t.1 x u y v, w612451 e x y⟩ }
  have pa : ∀ A ∈ 𝔨 ⊓ 𝔭, w155687 A := fun A u => (p1 A).1 u.2
  have pp : ∀ ν ∈ v202846 D μ₀, ∀ φ : ℂ →ₗ[ℚ] ℚ, w987681 e (φ ∘ Sum.elim μ ν) ∈ 𝔭 := fun ν m' φ => by
    have k := (w313175 e a p m).1
    have l := (w313175 e a p m').1
    exact (((v224196 e a p q (G := ⊤) m m').1 ⟨(p2 _ ((M _ _).1.2 ⟨k.1, l.1⟩)).1, (q.2.1 _ _).2
      ⟨(B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.mapsTo k.1.2, k.2⟩, (B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.mapsTo l.1.2, l.2⟩⟩,
      fun _ _ _ _ => trivial, w889875⟩).2.2 φ).1
  refine ⟨𝔨 ⊓ 𝔭, (G ⊓ 𝔭.toSubmodule.comap (w987681 e)).map (w432737 e P e₂), fun T T' h Z u Z' u' => ?_, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
  · have b := (M _ _).1.2 ⟨u.1, u'.1⟩
    refine ⟨b, pa, (Submodule.sub_mem_iff_left _ h.2.2).1 (w228282.w753698.w101330.2 fun φ =>
      ⟨?_, w228282.w753698.w101330.1 (sub_mem (p2 _ b).1.2.2 (p2 _ h.1).1.2.2) φ⟩)⟩
    obtain ⟨s, c, d⟩ := (e.w419095.2 _).1 (w228282.w753698.w101330.1 u.2 φ)
    obtain ⟨s', c', d'⟩ := (e.w419095.2 _).1 (w228282.w753698.w101330.1 u'.2 φ)
    refine ⟨_, add_mem (t.2 s c).1 (t.2 s' c').2, ?_⟩
    rw [w301269 a h.1 b, d, d']
    exact congrArg₂ w496204 (congrArg _ (add_zero s)) (congrArg _ (zero_add s'))
  · have s : ∀ x ∈ (⊤ : w508236 n), ∀ y ∈ (⊤ : w508236 n), ad D.L ℚ x *ᵥ y ∈ (⊤ : w508236 n) := fun _ _ _ _ => trivial
    have m' : μ ∈ v232593 D μ₀ ⊤ := ⟨m, w101330.2 fun _ => trivial⟩
    have o := w282723 e a p s m'
    obtain ⟨ν, ⟨v, -⟩, rfl⟩ := lift e a p s m' (z := z) ⟨⟨((M _ _).1.1 h.1.1).2, o.1.2.1, w228282.w753698.w101330.2 fun φ => by
      obtain ⟨x, -, k⟩ := (w228282.w753698.w101330.1 h.1.2.2 φ).1
      rw [w787954 a.l.w751528 _ _ h.1.1, w360105 _ φ.map_zero] at k
      exact (w836961 e s).2 ⟨_, trivial, (w592851 k).2⟩⟩, ((q.2.1 _ _).1 h.2.1).2, o.2.2.1, w990276.2 fun φ => by
      obtain ⟨x, -, k⟩ := w990276.1 h.2.2.2 φ
      exact (w762706 e p).ge ⟨_, trivial, ((w584070 ..).1 (k.trans (w626122 _ _ φ))).2⟩⟩
    refine ⟨ν, ⟨v, w731518.2 fun φ => ?_⟩, rfl⟩
    obtain ⟨⟨⟨x, x1, w838305⟩, w862646⟩, y, ⟨w223984, w501625⟩, y2⟩ := ((v224196 e a p q m v).1 h).2.2 φ
    obtain ⟨ψ, k⟩ := w602153 e a
    obtain ⟨μ₁, b, c⟩ := ne
    have w := w731518.1 c ψ
    obtain ⟨-, d, l⟩ := (p1 (w987681 e (x - y))).1 (by rw [map_sub, w838305]; exact sub_mem w862646 w501625)
    have g1 := add_mem (sub_mem x1 w223984) (G.smul_mem (-d) w)
    have g2 := add_mem g1 (G.smul_mem (-1) (t.1 _ w _ g1))
    refine w836718 (funext fun i => ?_) (sub_mem x1 (add_mem g2 (G.smul_mem (-2⁻¹) (t.1 _ w _ g2))))
    rcases i with i | i
    · exact congrFun (v569708 e a p (k μ m) (w592851 w838305).1 ((w584070 ..).1 y2).1 ((w015647 d).1 l).1 rfl rfl rfl) i
    · exact congrFun (v569708 e a p (k μ₁ b) (w592851 w838305).2 ((w584070 ..).1 y2).2 ((w015647 d).1 l).2 rfl rfl rfl) i
  · rintro ⟨ν, ⟨v, c⟩, rfl⟩
    refine (v224196 e a p q m v).2 ⟨pa, ?_, fun φ => ⟨⟨⟨_, w731518.1 c φ, rfl⟩, pp ν v φ⟩, _, ⟨w731518.1 c φ, pp ν v φ⟩, rfl⟩⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, u', rfl⟩
    exact ⟨_, ⟨t.1 x u.1 y u'.1, (w836718 (w612451 e x y) (𝔭.lie_mem u.2 u'.2) :)⟩, w216452 e a p q x y⟩

theorem v037707 {𝔥} {G₂ : w508236 E₂.n} (s : v795985 𝔲 𝔥) (m : μ ∈ v202846 D μ₀) (m' : ν ∈ v202846 D μ₀) (h : v033979 B B e₂ 𝔥 G₂ (e.σ μ) (e.σ ν)) :
    ∃ G, w253276 D G ∧ v892529 D μ₀ μ G = {μ' ∈ v202846 D μ₀ | v033979 B B e₂ 𝔥 G₂ (e.σ μ) (e.σ μ')} := by
  refine ⟨𝔥.toSubmodule.comap (w987681 e) ⊓ G₂.comap (w432737 e P e₂), ⟨fun x u y v => ⟨(w836718 (w612451 e x y) (𝔥.lie_mem u.1 v.1) :),
    (w836718 (w216452 e a p q x y) (h.2.2.1 _ u.2 _ v.2) :)⟩, fun y b => ?_⟩, Set.ext fun μ' => and_congr_right fun c =>
      w731518.trans ((v224196 e a p q m c).trans ⟨fun k => k.2.2, fun k => ⟨h.1.2.1, h.2.2.1, k⟩⟩).symm⟩
  have c := (e.w419095.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, z⟩ := ((a.l.w057649 g r).2.2.1 𝔲 _).1 c
  have h0 : H e P *ᵥ y = 0 := (w408703 e (R := ℚ)).2 ⟨B.w979631.1 (by rw [w108989, p, z, w913491 a, map_zero]), w820195 e (k := 1) (D.low b)⟩
  have k := (w313175 e a p m).1.1
  have l := (w313175 e a p m').1.1
  have o : ∀ T ∈ w228282.w982834 g r, T ∈ w228282.v460018 (w228282.v482476 g 𝔲) T := fun T u => ⟨u, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨Z, w617143, φ, w020316⟩ := w382147 a e.w419095.1 k c
  obtain ⟨Z', w906651, φ', w030476⟩ := w382147 a e.w419095.1 l c
  have s1 := s _ _ h.1 _ w617143 _ (o _ l)
  have s2 := s _ _ h.1 _ (o _ k) _ w906651
  have t1 := w228282.w753698.w101330.1 (sub_mem s1.2.2 h.1.2.2) φ
  have t2 := w228282.w753698.w101330.1 (sub_mem s2.2.2 h.1.2.2) φ'
  rw [w301269 a h.1.1 s1.1, w020316, sub_self, Matrix.map_zero _ φ.map_zero, ← e.ρ.map_zero] at t1
  rw [w301269 a h.1.1 s2.1, w030476, sub_self, Matrix.map_zero _ φ'.map_zero, ← e.ρ.map_zero] at t2
  exact ⟨⟨t1, (w836718 ((congrArg₂ (w426023 e₂) h0 (mulVec_zero (H e P))).trans w910076) G₂.zero_mem :)⟩,
    t2, (w836718 ((congrArg₂ (w426023 e₂) (mulVec_zero (H e P)) h0).trans w910076) G₂.zero_mem :)⟩

omit e p q in
theorem w256056 : w008634 := fun _ _ _ _ _ _ _ _ e _ m _ _ q =>
  let ⟨_, p⟩ := w048372 e a
  ⟨fun _ => v122109 e a p q m, fun _ _ s _ => v037707 e a p q s m⟩

end w175273.w171972
