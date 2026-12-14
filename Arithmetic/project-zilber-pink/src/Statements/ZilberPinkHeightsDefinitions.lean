import Statements.ZilberPinkHeights
import P.M42314
import P.M08830

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace w894081

variable {n : ℕ}

def toL (L : ZilberPinkHeights.PureShimura.LieLattice n) : w581521.w148367 n := ⟨L.c, L.alt, L.jac⟩
def w657865 (L : w581521.w148367 n) : ZilberPinkHeights.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem w635754 (L : w581521.w148367 n) : toL (w657865 L) = L := rfl
theorem w237673 (L : ZilberPinkHeights.PureShimura.LieLattice n) : w657865 (toL L) = L := rfl

def toD (D : ZilberPinkHeights.MixedShimura.Datum n) : w175273.w194980 n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def w167603 (D : w175273.w194980 n) : ZilberPinkHeights.MixedShimura.Datum n := ⟨w657865 D.L, D.w, D.u, D.deg, D.w481399, D.low⟩
theorem w451233 (D : w175273.w194980 n) : toD (w167603 D) = D := rfl
theorem w717742 (D : ZilberPinkHeights.MixedShimura.Datum n) : w167603 (toD D) = D := rfl

section pure
variable (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem w715738 : ZilberPinkHeights.PureShimura.periodPoints L = w581521.w715738 (toL L) := rfl
theorem dom : ZilberPinkHeights.PureShimura.hermitianDomain L J₀ = w581521.v202846 (toL L) J₀ := rfl
theorem w293545 : ZilberPinkHeights.PureShimura.complexDimension L J₀ = w581521.w293545 (toL L) J₀ := rfl
theorem w156835 : ZilberPinkHeights.PureShimura.Special L J₀ Γ = w581521.w733592 (toL L) J₀ Γ := rfl
theorem w437653 : ZilberPinkHeights.PureShimura.IsForm L J₀ Γ = w581521.w232148 (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkHeights.PureShimura.Closed L J₀ Γ = w581521.v556251 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Closed w581521.v556251
  rewrite [w437653 L J₀ Γ]
  exact rfl

theorem w285165 : ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ = w581521.w989219 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Subvariety w581521.w989219
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkHeights.PureShimura.chains L J₀ Γ = w581521.v043199 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.chains w581521.v043199
  rewrite [w285165 L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ = w581521.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.krullDimension w581521.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkHeights.PureShimura.defect L J₀ Γ = w581521.w316019 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.defect w581521.w316019
  rewrite [w156835 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem w830741 : ZilberPinkHeights.PureShimura.Optimal L J₀ Γ = w581521.w061664 (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.PureShimura.Optimal w581521.w061664
  rewrite [w285165 L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkHeights.PureShimuraBounds.Comp L J₀ Γ = w399838.v005280 (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkHeights.PureShimuraBounds.Comp w399838.v005280
  rewrite [w285165 L J₀ Γ]
  exact rfl

theorem w499190 : ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ = w399838.w499190 (toL L) J₀ := rfl
theorem index : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ = w399838.v185394 (toL L) J₀ Γ := rfl
theorem small : ZilberPinkHeights.PureShimuraBounds.Small L = w399838.v721114 (toL L) := rfl
theorem w873203 : ZilberPinkHeights.PureShimuraBounds.ComplexityAtMost L J₀ Γ = w399838.w571007 (toL L) J₀ Γ := rfl
theorem fg : ZilberPinkHeights.PureShimuraBounds.FinitelyGeneratedOfDegree = w399838.v715206 := rfl
theorem w927159 : ZilberPinkHeights.PureShimuraBounds.ackermannBound = w399838.w927159 := rfl

theorem w731930 (k x : ℕ) : ZilberPinkHeights.PureShimuraBounds.iteratedTower k x = w399838.w731930 k x := by
  induction k with
  | zero => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, w399838.w731930]
  | succ k ih => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, w399838.w731930, ih]

theorem om : ZilberPinkHeights.PureShimuraBounds.towerBound = w399838.w131897 := by
  funext a b c d
  unfold ZilberPinkHeights.PureShimuraBounds.towerBound w399838.w131897
  exact w731930 _ _

variable {r : ℕ} (θ : Fin r → ZilberPinkHeights.PureShimura.FrameMatrix L J₀ → ℂ)

theorem cone : ZilberPinkHeights.PureShimuraBounds.cone L J₀ θ = w399838.v439092 (toL L) J₀ θ := rfl
theorem w003557 : ZilberPinkHeights.PureShimuraBounds.CutOutOverField L J₀ θ = w399838.w651722 (toL L) J₀ θ := rfl
theorem w866252 : ZilberPinkHeights.PureShimuraBounds.CutOutOverIntegers L J₀ θ = w399838.w838303 (toL L) J₀ θ := rfl

theorem w942153 (R : ℕ) (ζ : ℂ) : ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ Γ R ζ ↔ w399838.w620157 (toL L) J₀ θ Γ R ζ := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩⟩
  · have f := h.form
    rewrite [w437653 L J₀ Γ] at f
    exact f
  · rewrite [w437653 L J₀ Γ]
    exact h.form

theorem w312980 : ZilberPinkHeights.PureShimuraBounds.FewOptimal L J₀ Γ θ = w399838.w133511 (toL L) J₀ Γ θ := by
  funext K ω ω' V
  unfold ZilberPinkHeights.PureShimuraBounds.FewOptimal w399838.w133511
  rewrite [w830741 L J₀ Γ, comp L J₀ Γ, w003557 L J₀ θ, w156835 L J₀ Γ, w873203 L J₀ Γ]
  exact rfl

theorem w080368 : ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ = w399838.w205981 (toL L) J₀ θ Γ := by
  funext ζ C κ
  unfold ZilberPinkHeights.PureShimuraBounds.ModelBound w399838.w205981
  rewrite [closed L J₀ Γ, w312980 L J₀ Γ θ, w003557 L J₀ θ, fg]
  exact rfl

theorem w461931 : ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ = w399838.w854754 (toL L) J₀ θ Γ := by
  funext c
  unfold ZilberPinkHeights.PureShimuraBounds.OptimalHeights w399838.w854754
  rewrite [closed L J₀ Γ, w830741 L J₀ Γ, dim L J₀ Γ, w866252 L J₀ θ, cone L J₀ θ]
  exact rfl

theorem body (M s : ℕ) (ζ : ℂ) :
    (ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ M) (ZilberPinkHeights.PureShimuraBounds.ackermannBound s) ζ ∧
      ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ ζ (ZilberPinkHeights.PureShimuraBounds.towerBound n (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)))
        (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)) ∧
      ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => ZilberPinkHeights.PureShimuraBounds.ackermannBound^[12] (b + s)) ↔
    (w399838.w620157 (toL L) J₀ θ (Γ ⊓ w399838.w499190 (toL L) J₀ M) (w399838.w927159 s) ζ ∧
      w399838.w205981 (toL L) J₀ θ Γ ζ (w399838.w131897 n (w399838.w927159 (w399838.w927159 s))) (w399838.w927159 (w399838.w927159 s)) ∧
      w399838.w854754 (toL L) J₀ θ Γ fun b => w399838.w927159^[12] (b + s)) := by
  rewrite [w080368 L J₀ Γ θ, w461931 L J₀ Γ θ, om, w927159, w499190 L J₀]
  exact and_congr (w942153 L J₀ _ θ _ _) Iff.rfl

end pure

theorem w684945 : @ZilberPinkHeights.OptimalSubvarieties.Closed = @w228282.v556251 := rfl
theorem w126920 : @ZilberPinkHeights.OptimalSubvarieties.Subvariety = @w228282.w989219 := rfl
theorem w898878 : @ZilberPinkHeights.OptimalSubvarieties.Optimal = @w228282.w061664 := rfl

section w982834
variable (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem w917348 : ZilberPinkHeights.MixedShimura.periodPoints D = w175273.w715738 (toD D) := rfl
theorem w114480 : ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀ = w175273.v202846 (toD D) μ₀ := rfl
theorem w219968 : ZilberPinkHeights.MixedShimura.complexDimension D μ₀ = w175273.w293545 (toD D) μ₀ := rfl
theorem w920547 : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ = w175273.v724242 (toD D) μ₀ Γ := rfl
theorem w904126 : ZilberPinkHeights.MixedShimura.Special D μ₀ Γ = w175273.w733592 (toD D) μ₀ Γ := rfl
theorem w290329 : ZilberPinkHeights.MixedShimura.IsForm D μ₀ Γ = w175273.w232148 (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem w575016 : ZilberPinkHeights.MixedShimura.forms D μ₀ Γ = w175273.w382262 (toD D) μ₀ Γ := by
  unfold ZilberPinkHeights.MixedShimura.forms w175273.w382262
  rewrite [w290329 D μ₀ Γ]
  exact rfl

theorem w410380 : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ Γ = w837530.w348806 (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.MixedShimuraBounds.OptimalWithin w837530.w348806
  rewrite [w575016 D μ₀ Γ]
  exact rfl

theorem w906185 : ZilberPinkHeights.MixedShimura.forms D μ₀ = w175273.w382262 (toD D) μ₀ := funext fun Γ => w575016 D μ₀ Γ
theorem w148558 : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ = w837530.w348806 (toD D) μ₀ := funext fun Γ => w410380 D μ₀ Γ
theorem w381894 : ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ = w837530.v185394 (toD D) μ₀ Γ := rfl
theorem w461292 : ZilberPinkHeights.MixedShimuraBounds.Small D = w837530.v721114 (toD D) := rfl
theorem w488626 : ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound = w837530.Q.w927159 := rfl

variable {κ : Type} (θ : (Fin n → ℂ) → κ → ℂ)

theorem w291833 : ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ = w837530.Q.w838303 (toD D) μ₀ θ := rfl
theorem w931493 : ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ = w837530.Q.v519074 (toD D) μ₀ Γ θ := rfl

theorem w010829 : ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ = w837530.Q.w545457 (toD D) μ₀ Γ θ := by
  funext c
  unfold ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost w837530.Q.w545457
  rewrite [w906185 D μ₀, w148558 D μ₀, w291833 D μ₀ θ]
  exact rfl

theorem w950093 [Fintype κ] (R : ℕ) : ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ R ↔ w837530.Q.v827334 (toD D) μ₀ Γ θ R := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩⟩
  · have f := h.form
    rewrite [w290329 D μ₀ Γ] at f
    exact f
  · have f := h.cl
    rewrite [w575016 D μ₀ Γ] at f
    exact f
  · rewrite [w290329 D μ₀ Γ]
    exact h.form
  · rewrite [w575016 D μ₀ Γ]
    exact h.cl

theorem w771023 [Fintype κ] (N s : ℕ) :
    (ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ (fun ω => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (ω + s)) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ fun b => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s)) ↔
    (w837530.v185394 (toD D) μ₀ Γ (w837530.Q.w927159 s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      w837530.Q.v827334 (toD D) μ₀ Γ θ (w837530.Q.w927159 s) ∧
      w837530.Q.v519074 (toD D) μ₀ Γ θ (fun ω => w837530.Q.w927159 (ω + s)) ∧
      w837530.Q.w545457 (toD D) μ₀ Γ θ fun b => w837530.Q.w927159 (b + s)) := by
  rewrite [w381894 D μ₀ Γ, w931493 D μ₀ Γ θ, w010829 D μ₀ Γ θ, w488626]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (w950093 D μ₀ Γ θ _) Iff.rfl))

end w982834

def w958998 : Prop := w399838.v783589 fun {n} L J₀ M s => ∀ Γ, w399838.v185394 L J₀ Γ s →
  ∃ (r : ℕ) (θ : Fin r → w581521.w196953 L J₀ → ℂ), ∃ ζ,
    w399838.w620157 L J₀ θ (Γ ⊓ w399838.w499190 L J₀ M) (w399838.w927159 s) ζ ∧
      w399838.w205981 L J₀ θ Γ ζ (w399838.w131897 n (w399838.w927159 (w399838.w927159 s))) (w399838.w927159 (w399838.w927159 s)) ∧
      w399838.w854754 L J₀ θ Γ fun b => w399838.w927159^[12] (b + s)

def w402085 : Prop := w399838.v783589 fun {n} L J₀ M s => ∀ Γ, w399838.v185394 L J₀ Γ s →
  ∀ (r : ℕ) (θ : Fin r → w581521.w196953 L J₀ → ℂ) ζ, w399838.w620157 L J₀ θ (Γ ⊓ w399838.w499190 L J₀ M) s ζ → ∃ ξ,
    w399838.w620157 L J₀ θ (Γ ⊓ w399838.w499190 L J₀ M) (w399838.w927159 s) ξ ∧
      w399838.w205981 L J₀ θ Γ ξ (w399838.w131897 n (w399838.w927159 (w399838.w927159 s))) (w399838.w927159 (w399838.w927159 s)) ∧
      w399838.w854754 L J₀ θ Γ fun b => w399838.w927159^[12] (b + s)

theorem w051861 (h : w399838.w771144) : w958998 := fun n L J₀ M s a b c d e Γ i => by
  obtain ⟨r, θ, ζ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i
  exact ⟨r, θ, ζ, m, u, v⟩

theorem w354895 (h : w399838.w855390) : w402085 := fun n L J₀ M s a b c d e Γ i r θ ζ g => by
  obtain ⟨ξ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i r θ ζ g
  exact ⟨ξ, m, u, v⟩

theorem w517641 : ZilberPinkHeights.PureShimuraBounds.ModelHeights ↔ w958998 :=
  ⟨fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (w657865 L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body (w657865 L) J₀ Γ θ M s ζ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body L J₀ Γ θ M s ζ).mpr m⟩⟩

theorem w646068 : ZilberPinkHeights.PureShimuraBounds.AnyModelBounds ↔ w402085 :=
  ⟨fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (w657865 L) J₀ M s a b c d e Γ i r θ ζ ((w942153 (w657865 L) J₀ _ θ s ζ).mpr g)
    exact ⟨ξ, (body (w657865 L) J₀ Γ θ M s ξ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i r θ ζ ((w942153 L J₀ _ θ s ζ).mp g)
    exact ⟨ξ, (body L J₀ Γ θ M s ξ).mpr m⟩⟩

theorem w982834 : ZilberPinkHeights.MixedShimuraBounds.Models.Heights ↔ w837530.Q.w075803 :=
  ⟨fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (w167603 D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (w771023 (w167603 D) μ₀ Λ θ N s).mp m⟩,
   fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (toD D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (w771023 D μ₀ Λ θ N s).mpr m⟩⟩

theorem iff : ZilberPinkHeights.Statement ↔ w958998 ∧ w402085 ∧ w837530.Q.w075803 :=
  and_congr w517641 (and_congr w646068 w982834)

theorem of (a : w399838.w771144) (b : w399838.w855390) (c : w837530.Q.w075803) : ZilberPinkHeights.Statement :=
  iff.mpr ⟨w051861 a, w354895 b, c⟩

end w894081
