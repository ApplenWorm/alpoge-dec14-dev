import Statements.ZilberPinkConjecture
import P.M76228
import P.M26472

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace w430746

variable {n : ℕ}

def toL (L : ZilberPinkConjecture.PureShimura.LieLattice n) : w581521.w148367 n := ⟨L.c, L.alt, L.jac⟩
def w657865 (L : w581521.w148367 n) : ZilberPinkConjecture.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem w635754 (L : w581521.w148367 n) : toL (w657865 L) = L := rfl
theorem w237673 (L : ZilberPinkConjecture.PureShimura.LieLattice n) : w657865 (toL L) = L := rfl

def toD (D : ZilberPinkConjecture.MixedShimura.Datum n) : w175273.w194980 n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def w167603 (D : w175273.w194980 n) : ZilberPinkConjecture.MixedShimura.Datum n := ⟨w657865 D.L, D.w, D.u, D.deg, D.w481399, D.low⟩
theorem w451233 (D : w175273.w194980 n) : toD (w167603 D) = D := rfl
theorem w717742 (D : ZilberPinkConjecture.MixedShimura.Datum n) : w167603 (toD D) = D := rfl

section pure
variable (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem w715738 : ZilberPinkConjecture.PureShimura.periodPoints L = w581521.w715738 (toL L) := rfl
theorem dom : ZilberPinkConjecture.PureShimura.hermitianDomain L J₀ = w581521.v202846 (toL L) J₀ := rfl
theorem w293545 : ZilberPinkConjecture.PureShimura.complexDimension L J₀ = w581521.w293545 (toL L) J₀ := rfl
theorem w187683 : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ = w581521.v724242 (toL L) J₀ Γ := rfl
theorem w156835 : ZilberPinkConjecture.PureShimura.Special L J₀ Γ = w581521.w733592 (toL L) J₀ Γ := rfl
theorem w437653 : ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ = w581521.w232148 (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkConjecture.PureShimura.Closed L J₀ Γ = w581521.v556251 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Closed w581521.v556251
  rewrite [w437653 L J₀ Γ]
  exact rfl

theorem w285165 : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ = w581521.w989219 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Subvariety w581521.w989219
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkConjecture.PureShimura.chains L J₀ Γ = w581521.v043199 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.chains w581521.v043199
  rewrite [w285165 L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ = w581521.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.krullDimension w581521.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkConjecture.PureShimura.defect L J₀ Γ = w581521.w316019 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.defect w581521.w316019
  rewrite [w156835 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem w830741 : ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ = w581521.w061664 (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.PureShimura.Optimal w581521.w061664
  rewrite [w285165 L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem w781885 : ZilberPinkConjecture.PureShimura.Atypical L J₀ Γ = w581521.w018698 (toL L) J₀ Γ := by
  funext S V W
  unfold ZilberPinkConjecture.PureShimura.Atypical w581521.w018698
  rewrite [w156835 L J₀ Γ, w285165 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem w776877 : ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ = w581521.w912452 (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.AtypFinite w581521.w912452
  rewrite [w156835 L J₀ Γ, w285165 L J₀ Γ, w781885 L J₀ Γ]
  exact rfl

theorem sound : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ = w581521.v006856 (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.WellDefined w581521.v006856
  rewrite [w156835 L J₀ Γ, w285165 L J₀ Γ, chains L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkConjecture.PureShimuraBounds.Comp L J₀ Γ = w399838.v005280 (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.PureShimuraBounds.Comp w399838.v005280
  rewrite [w285165 L J₀ Γ]
  exact rfl

theorem cut : ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight L J₀ Γ = w399838.v468098 (toL L) J₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight w399838.v468098
  rewrite [w437653 L J₀ Γ]
  exact rfl

theorem w613026 : ZilberPinkConjecture.PureShimuraBounds.OptimalBound L J₀ Γ = w399838.w931419 (toL L) J₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.PureShimuraBounds.OptimalBound w399838.w931419
  rewrite [closed L J₀ Γ, cut L J₀ Γ, w830741 L J₀ Γ, comp L J₀ Γ]
  exact rfl

theorem w010256 :
    (ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ ∧
      (∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V → {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ) =
    (w581521.v006856 (toL L) J₀ Γ ∧
      (∀ V, w581521.w989219 (toL L) J₀ Γ V → {W | w581521.w061664 (toL L) J₀ Γ V W}.Finite) ∧
        w581521.w912452 (toL L) J₀ Γ) := by
  rewrite [sound L J₀ Γ, w285165 L J₀ Γ, w830741 L J₀ Γ, w776877 L J₀ Γ]
  exact rfl

end pure

theorem w684945 : @ZilberPinkConjecture.OptimalSubvarieties.Closed = @w228282.v556251 := rfl
theorem w126920 : @ZilberPinkConjecture.OptimalSubvarieties.Subvariety = @w228282.w989219 := rfl
theorem w898878 : @ZilberPinkConjecture.OptimalSubvarieties.Optimal = @w228282.w061664 := rfl
theorem w756850 : @ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds = @w228282.w924622 := rfl

section w982834
variable (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem w917348 : ZilberPinkConjecture.MixedShimura.periodPoints D = w175273.w715738 (toD D) := rfl
theorem w114480 : ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ = w175273.v202846 (toD D) μ₀ := rfl
theorem w219968 : ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ = w175273.w293545 (toD D) μ₀ := rfl
theorem w920547 : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ = w175273.v724242 (toD D) μ₀ Γ := rfl
theorem w904126 : ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ = w175273.w733592 (toD D) μ₀ Γ := rfl
theorem w290329 : ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ = w175273.w232148 (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem w575016 : ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ = w175273.w382262 (toD D) μ₀ Γ := by
  unfold ZilberPinkConjecture.MixedShimura.forms w175273.w382262
  rewrite [w290329 D μ₀ Γ]
  exact rfl

theorem w803141 : ZilberPinkConjecture.MixedShimuraBounds.formsLe D μ₀ Γ = w837530.w281062 (toD D) μ₀ Γ := by
  funext δ
  unfold ZilberPinkConjecture.MixedShimuraBounds.formsLe w837530.w281062
  rewrite [w290329 D μ₀ Γ]
  exact rfl

theorem w743910 : ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight D μ₀ Γ = w837530.v468098 (toD D) μ₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight w837530.v468098
  rewrite [w803141 D μ₀ Γ]
  exact rfl

theorem w410380 : ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ₀ Γ = w837530.w348806 (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin w837530.w348806
  rewrite [w575016 D μ₀ Γ]
  exact rfl

theorem w807385 : ZilberPinkConjecture.MixedShimuraBounds.Comp D μ₀ Γ = w837530.v005280 (toD D) μ₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.MixedShimuraBounds.Comp w837530.v005280
  rewrite [w575016 D μ₀ Γ]
  exact rfl

theorem w404899 : ZilberPinkConjecture.MixedShimuraBounds.OptimalBound D μ₀ Γ = w837530.w931419 (toD D) μ₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalBound w837530.w931419
  rewrite [w575016 D μ₀ Γ, w743910 D μ₀ Γ, w410380 D μ₀ Γ, w807385 D μ₀ Γ]
  exact rfl

theorem w771023 :
    ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀) (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ)
      (ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) =
    w228282.w924622 (w175273.v202846 (toD D) μ₀) (w175273.w382262 (toD D) μ₀ Γ) (w175273.w733592 (toD D) μ₀ Γ) (w175273.Eqv (toD D) Γ)
      (w175273.w293545 (toD D) μ₀ - Module.finrank ℚ (toD D).u) := by
  rewrite [w575016 D μ₀ Γ, w904126 D μ₀ Γ, w114480 D μ₀, w219968 D μ₀, w756850]
  exact rfl

end w982834

theorem w206022 : ZilberPinkConjecture.PureShimura.ZilberPink ↔ w581521.w789668 :=
  ⟨fun h n L J₀ Γ a b => (w010256 (w657865 L) J₀ Γ).mp (h n (w657865 L) J₀ Γ a b),
   fun h n L J₀ Γ a b => (w010256 L J₀ Γ).mpr (h n (toL L) J₀ Γ a b)⟩

theorem w507337 : ZilberPinkConjecture.MixedShimura.ZilberPink ↔ w175273.w789668 :=
  ⟨fun h n D μ₀ Γ a b => (w771023 (w167603 D) μ₀ Γ).mp (h n (w167603 D) μ₀ Γ a b),
   fun h n D μ₀ Γ a b => (w771023 D μ₀ Γ).mpr (h n (toD D) μ₀ Γ a b)⟩

theorem w065631 : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound ↔ w399838.w237394 :=
  ⟨fun h n L J₀ Γ s a b c => (congrFun (w613026 (w657865 L) J₀ Γ) _).mp (h n (w657865 L) J₀ Γ s a b c),
   fun h n L J₀ Γ s a b c => (congrFun (w613026 L J₀ Γ) _).mpr (h n (toL L) J₀ Γ s a b c)⟩

theorem w293219 : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound ↔ w837530.w237394 :=
  ⟨fun h n D μ₀ Γ s a b c => (congrFun (w404899 (w167603 D) μ₀ Γ) _).mp (h n (w167603 D) μ₀ Γ s a b c),
   fun h n D μ₀ Γ s a b c => (congrFun (w404899 D μ₀ Γ) _).mpr (h n (toD D) μ₀ Γ s a b c)⟩

theorem iff : ZilberPinkConjecture.Statement ↔ w581521.w789668 ∧ w175273.w789668 ∧ w399838.w237394 ∧ w837530.w237394 :=
  and_congr w206022 (and_congr w507337 (and_congr w065631 w293219))

end w430746
