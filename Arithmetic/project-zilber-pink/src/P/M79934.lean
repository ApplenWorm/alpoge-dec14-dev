import Mathlib
import P.M94474
import P.M26085

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace w581521.w704916
open Matrix Filter Topology Complex
open w240050 (w151962 w608761)
open w964983.P (w902096 w887782 w733708 w054161 w736802 w893910 w350410)

namespace w156622

structure w947202 : Prop where
  it : w240050.w291498
  w393737 : w240050.w950512
  w040329 : w240050.w650551
  cn : w964983.w731612
  w603763 : w964983.w418758

variable (D : w063846)
def w398963 : (w295602 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) where
  toFun f y := f y.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[irreducible] def R : Subalgebra ℂ (D.X → ℂ) := (w902096 D).map (w398963 D)
theorem w183966 {F : D.X → ℂ} : F ∈ R D ↔ ∃ f ∈ w902096 D, w398963 D f = F := by unfold R; exact Subalgebra.mem_map
def w979494 (p : D.X) : R D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (R D).val
variable {D}
theorem w433548 (p : D.X) (F : R D) : w979494 D p F = F.1 p := rfl
def lift (F : R D) : w295602 D.n ℝ → ℂ := ((w183966 D).1 F.2).choose
theorem w209072 (F : R D) : lift F ∈ D.w414667 := ((w183966 D).1 F.2).choose_spec.1
theorem v456568 (F : R D) (p : D.X) : lift F p.1 = F.1 p := congrFun ((w183966 D).1 F.2).choose_spec.2 p
def mk (f : w295602 D.n ℝ → ℂ) (m : f ∈ D.w414667) : R D := ⟨w398963 D f, (w183966 D).2 ⟨f, m, rfl⟩⟩
theorem v163148 (f : w295602 D.n ℝ → ℂ) (m : f ∈ D.w414667) (p : D.X) : (mk f m).1 p = f p.1 := rfl
theorem w906786 {F G : R D} (h : ∀ p : D.X, F.1 p = G.1 p) : F = G := Subtype.ext (funext h)

theorem w499379 (h : w947202) {F : w295602 D.n ℝ → ℂ} (m : F ∈ D.w414667) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : w608761 D F y :=
  (h.it D F).1.1 m.1 y hy
theorem w390118 (h : w947202) {F G : w295602 D.n ℝ → ℂ} (m : F ∈ D.w414667) (m' : G ∈ D.w414667) {y : w295602 D.n ℝ} (hy : y ∈ D.X)
    (e : F =ᶠ[𝓝[D.X] y] G) : ∀ x ∈ D.X, F x = G x :=
  (h.it D F).2.2 G _ (fun _ h' => ⟨h', self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun _ h' => ⟨w499379 h m h', w499379 h m' h'⟩) y hy e
theorem v643380 : (0 : w295602 D.n ℝ → ℂ) ∈ D.w414667 := (w902096 D).zero_mem

theorem w361101 {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    (a + b) * (g * g') = f * g' + f' * g := by rw [← e, ← e']; ring
theorem w801803 {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    a * b * (g * g') = f * f' := by rw [← e, ← e']; ring
theorem w724193 {K : Type} [Field K] {f g f' g' w309973 dg df' w102650 : K} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (c : f' * g = f * g') (w685942 : f' * dg + g * df' = f * w102650 + g' * w309973) :
    (df' * g' - f' * w102650) / g' ^ 2 = (w309973 * g - f * dg) / g ^ 2 := by
  rw [div_eq_div_iff (pow_ne_zero 2 hg') (pow_ne_zero 2 hg)]
  linear_combination (g * g') * w685942 - (dg * g' + w102650 * g) * c
theorem w304023 {K : Type} [Field K] {f g f' g' w309973 dg df' w102650 : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * w102650 + g' * w309973 + (f' * dg + g * df')) * (g * g') - (f * g' + f' * g) * (g * w102650 + g' * dg)) / (g * g') ^ 2 =
      (w309973 * g - f * dg) / g ^ 2 + (df' * g' - f' * w102650) / g' ^ 2 := by
  field_simp; ring
theorem w968364 {K : Type} [Field K] {f g f' g' w309973 dg df' w102650 : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * df' + f' * w309973) * (g * g') - (f * f') * (g * w102650 + g' * dg)) / (g * g') ^ 2 =
      f / g * ((df' * g' - f' * w102650) / g' ^ 2) + f' / g' * ((w309973 * g - f * dg) / g ^ 2) := by
  field_simp; ring
theorem w451333 {L : Type} [Field L] (k f g w309973 dg : L) :
    (k * w309973 * g - k * f * dg) / g ^ 2 = k * ((w309973 * g - f * dg) / g ^ 2) := by ring
theorem w215068 {K : Type} [Field K] {a g x1 w838305 w693590 w920222 w931225 w643113 : K} (hg : g ≠ 0)
    (e1 : a * w693590 + g * x1 = w931225) (e2 : a * w920222 + g * w838305 = w643113) (h1 : w693590 = w920222) (h2 : w931225 = w643113) : x1 = w838305 := by
  subst h1 h2; exact mul_left_cancel₀ hg (by linear_combination e1 - e2)

theorem v202846 (h : w947202) : IsDomain (R D) := by
  have : Nonempty D.X := ⟨⟨_, w350410⟩⟩
  have : NoZeroDivisors (R D) := ⟨fun {F G} e => by
    have e' : ∀ x ∈ D.X, lift F x * lift G x = 0 := fun x hx => by
      rw [v456568 F ⟨x, hx⟩, v456568 G ⟨x, hx⟩]; exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
    have ev : (fun x => lift F x * lift G x) =ᶠ[𝓝[D.X] D.y₀] 0 := eventually_nhdsWithin_of_forall e'
    rcases (h.it D (lift F)).2.1 _ w350410 (w499379 h (w209072 F) w350410) |>.2.2 _ (w499379 h (w209072 G) w350410) ev with a | a
    · left; exact w906786 fun p => (v456568 F p).symm.trans (w390118 h (w209072 F) v643380 w350410 a _ p.2)
    · right; exact w906786 fun p => (v456568 G p).symm.trans (w390118 h (w209072 G) v643380 w350410 a _ p.2)⟩
  exact NoZeroDivisors.to_isDomain _

section
variable [IsDomain (R D)]
variable (D) in
def M : Type := FractionRing (R D)
set_option maxHeartbeats 1000000 in
instance : Field (M D) := inferInstanceAs (Field (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra (R D) (M D) := inferInstanceAs (Algebra (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra ℂ (M D) := inferInstanceAs (Algebra ℂ (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsScalarTower ℂ (R D) (M D) := inferInstanceAs (IsScalarTower ℂ (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsFractionRing (R D) (M D) := inferInstanceAs (IsFractionRing (R D) (FractionRing (R D)))
abbrev ι : R D →+* M D := algebraMap (R D) (M D)
theorem w644635 : Function.Injective (ι (D := D)) := IsFractionRing.injective (R D) (M D)
theorem w726514 {G : R D} (g : G ≠ 0) : ι G ≠ 0 := fun e => g (w644635 (e.trans (map_zero _).symm))
theorem w577937 (c : ℂ) : ι (algebraMap ℂ (R D) c) = algebraMap ℂ (M D) c := (IsScalarTower.algebraMap_apply ℂ (R D) (M D) c).symm

def v208099 (y : w295602 D.n ℝ) (a : M D) (F G : R D) : Prop := ∃ hy : y ∈ D.X, w979494 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F
open Classical in
def val (y : w295602 D.n ℝ) (a : M D) : ℂ :=
  if h : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, w979494 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧ z * w979494 D ⟨y, hy⟩ G = w979494 D ⟨y, hy⟩ F
  then h.choose else 0

theorem v629579 {a : M D} {F G F' G' : R D} (e : a * ι G = ι F) (e' : a * ι G' = ι F') : F * G' = F' * G :=
  w644635 (by rw [map_mul, map_mul, ← e, ← e']; exact mul_right_comm _ _ _)

theorem v939105 {y : w295602 D.n ℝ} {a : M D} {F G : R D} (r : v208099 y a F G) :
    val y a * w979494 D ⟨y, r.1⟩ G = w979494 D ⟨y, r.1⟩ F := by
  obtain ⟨hy, g, e⟩ := r
  have ex : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, w979494 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧
      z * w979494 D ⟨y, hy⟩ G = w979494 D ⟨y, hy⟩ F :=
    ⟨w979494 D ⟨y, hy⟩ F / w979494 D ⟨y, hy⟩ G, F, G, hy, g, e, div_mul_cancel₀ _ g⟩
  have w573381 : val y a = ex.choose := by unfold val; exact dif_pos ex
  obtain ⟨F', G', hy', g', e', z⟩ := ex.choose_spec
  rw [w573381]
  have c := congrArg (w979494 D ⟨y, hy⟩) (v629579 e e')
  simp only [map_mul] at c
  apply mul_right_cancel₀ g'
  rw [mul_right_comm, z, c]

theorem v994837 {y : w295602 D.n ℝ} {a : M D} {F G : R D} (r : v208099 y a F G) :
    val y a = w979494 D ⟨y, r.1⟩ F / w979494 D ⟨y, r.1⟩ G := eq_div_of_mul_eq r.2.1 (v939105 r)

theorem w304044 (a : M D) : ∃ F G : R D, G ≠ 0 ∧ a * ι G = ι F := by
  obtain ⟨⟨F, G⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R D)) a
  exact ⟨F, G, nonZeroDivisors.ne_zero G.2, e⟩

theorem w628979 {y : w295602 D.n ℝ} (hy : y ∈ D.X) : v208099 y (1 : M D) 1 1 := ⟨hy, by simp, by simp⟩
theorem w554532 {y : w295602 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : v208099 y a F G) (r' : v208099 y b F' G') :
    v208099 y (a * b) (F * F') (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_mul]; exact w801803 _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem w296842 {y : w295602 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : v208099 y a F G) (r' : v208099 y b F' G') :
    v208099 y (a + b) (F * G' + F' * G) (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_add, map_mul, map_mul]; exact w361101 _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem w158019 {y : w295602 D.n ℝ} (hy : y ∈ D.X) (c : ℂ) : v208099 y (algebraMap ℂ (M D) c) (algebraMap ℂ (R D) c) 1 :=
  ⟨hy, by simp, by rw [map_one, mul_one, w577937]⟩
theorem w963709 {y : w295602 D.n ℝ} (hy : y ∈ D.X) (F : R D) : v208099 y (ι F) F 1 := ⟨hy, by simp, by simp⟩

variable (D) in
def v129527 (y : w295602 D.n ℝ) : Subalgebra ℂ (M D) where
  carrier := {a | y ∈ D.X → ∃ F G, v208099 y a F G}
  mul_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, w554532 r r'⟩
  add_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, w296842 r r'⟩
  algebraMap_mem' := fun c hy => ⟨_, _, w158019 hy c⟩

theorem w228450 {y : w295602 D.n ℝ} {a : M D} {F G : R D} (r : v208099 y a F G) : a ∈ v129527 D y := fun _ => ⟨F, G, r⟩

def ε {y : w295602 D.n ℝ} (hy : y ∈ D.X) : v129527 D y →ₐ[ℂ] ℂ where
  toFun a := val y a
  map_one' := by
    have := v939105 (w628979 (D := D) hy); simpa using this
  map_mul' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := v939105 (w554532 r r'); have e1 := v939105 r; have e2 := v939105 r'
    simp only [map_mul] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 * b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  map_zero' := by
    have := v939105 (y := y) (a := (0 : M D)) (F := 0) (G := 1) ⟨hy, by simp, by simp⟩; simpa using this
  map_add' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := v939105 (w296842 r r'); have e1 := v939105 r; have e2 := v939105 r'
    simp only [map_mul, map_add] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 + b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  commutes' c := by
    have := v939105 (w158019 (D := D) hy c); simpa using this
end

section
variable [IsDomain (R D)]
theorem v731433 (c : ℂ) (F : R D) : ι (c • F) = algebraMap ℂ (M D) c * ι F := by
  rw [Algebra.smul_def, map_mul, w577937]

def w710044 (d : Derivation ℂ (R D) (R D)) (F G : R D) : M D := (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2

theorem w147911 (d : Derivation ℂ (R D) (R D)) {a : M D} {F G F' G' : R D} (g : G ≠ 0) (g' : G' ≠ 0)
    (e : a * ι G = ι F) (e' : a * ι G' = ι F') : w710044 d F' G' = w710044 d F G := by
  have c0 := v629579 e' e
  have c : ι F' * ι G = ι F * ι G' := by rw [← map_mul, ← map_mul, c0]
  have l : F' * d G + G * d F' = F * d G' + G' * d F :=
    (d.leibniz F' G).symm.trans ((congrArg d c0).trans (d.leibniz F G'))
  have w685942 : ι F' * ι (d G) + ι G * ι (d F') = ι F * ι (d G') + ι G' * ι (d F) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, l]
  exact w724193 (w726514 g) (w726514 g') c w685942

def ext (d : Derivation ℂ (R D) (R D)) (a : M D) : M D :=
  w710044 d (w304044 a).choose (w304044 a).choose_spec.choose

theorem w286000 (d : Derivation ℂ (R D) (R D)) {a : M D} {F G : R D} (g : G ≠ 0) (e : a * ι G = ι F) :
    ext d a = (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2 :=
  w147911 d g (w304044 a).choose_spec.choose_spec.1 e (w304044 a).choose_spec.choose_spec.2

theorem w584038 (d : Derivation ℂ (R D) (R D)) (F : R D) : ext d (ι F) = ι (d F) := by
  rw [w286000 d (a := ι F) (F := F) (G := 1) one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero]
  simp only [map_one, map_zero, mul_one, mul_zero, sub_zero, one_pow, div_one]

def w069117 (d : Derivation ℂ (R D) (R D)) : Derivation ℂ (M D) (M D) :=
  Derivation.mk'
    { toFun := ext d
      map_add' := fun a b => by
        obtain ⟨F, G, g, e⟩ := w304044 a; obtain ⟨F', G', g', e'⟩ := w304044 b
        have r : (a + b) * ι (G * G') = ι (F * G' + F' * G) := by
          rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
        rw [w286000 d (mul_ne_zero g g') r, w286000 d g e, w286000 d g' e']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
        exact w304023 (w726514 g) (w726514 g')
      map_smul' := fun c a => by
        obtain ⟨F, G, g, e⟩ := w304044 a
        have r : (c • a) * ι G = ι (c • F) := by rw [v731433, smul_mul_assoc, e, Algebra.smul_def]
        rw [w286000 d g r, w286000 d g e, d.map_smul, v731433, v731433, RingHom.id_apply, Algebra.smul_def]
        exact w451333 _ _ _ _ _ }
    fun a b => by
      obtain ⟨F, G, g, e⟩ := w304044 a; obtain ⟨F', G', g', e'⟩ := w304044 b
      have r : a * b * ι (G * G') = ι (F * F') := by
        rw [map_mul, map_mul, ← e, ← e']; ring
      change ext d (a * b) = a * ext d b + b * ext d a
      rw [w286000 d (mul_ne_zero g g') r, w286000 d g e, w286000 d g' e']
      have w986238 : a = ι F / ι G := eq_div_of_mul_eq (w726514 g) e
      have w779527 : b = ι F' / ι G' := eq_div_of_mul_eq (w726514 g') e'
      rw [w986238, w779527]
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
      exact w968364 (w726514 g) (w726514 g')

theorem w199500 (d : Derivation ℂ (R D) (R D)) (F : R D) : w069117 d (ι F) = ι (d F) := w584038 d F

theorem w968131 {d1 d2 : Derivation ℂ (M D) (M D)} (h : ∀ F : R D, d1 (ι F) = d2 (ι F)) : d1 = d2 := by
  ext a
  obtain ⟨F, G, g, e⟩ := w304044 a
  have e1 := congrArg d1 e; have e2 := congrArg d2 e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1 e2
  exact w215068 (w726514 g) e1 e2 (h G) (h F)
end

section
variable (K : w151962 D)
def W (x : w295602 D.n ℂ) (y : w295602 D.n ℝ) : Fin K.N → ℂ := K.A *ᵥ (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ x)
def w344057 (f : w295602 D.n ℝ → ℂ) : (Fin K.N → ℂ) → ℂ := fun u => f (K.pt u)
variable {K}
theorem w404326 {y : w295602 D.n ℝ} (hy : y ∈ D.X) : K.cd y ∈ K.Ω := (K.bij.2 y hy).1
theorem w378075 {f : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ} (hy : y ∈ D.X) : w344057 K f (K.cd y) = f y :=
  congrArg f (K.bij.2 y hy).2.1
theorem w186131 {f : w295602 D.n ℝ → ℂ} (m : f ∈ D.w414667) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    DifferentiableAt ℂ (w344057 K f) (K.cd y) :=
  ((w733708 K.tow122178).1 m.1 _ (w404326 hy)).differentiableAt (K.op.1.mem_nhds (w404326 hy))
theorem w785933 {f g : w295602 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    w344057 K f =ᶠ[𝓝 (K.cd y)] w344057 K g :=
  Filter.mem_of_superset (K.op.1.mem_nhds (w404326 hy)) fun u hu => e _ (K.bij.1 u hu).1
theorem w421005 {f : w295602 D.n ℝ → ℂ} (m : f ∈ D.w414667) (x : w295602 D.n ℂ) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    K.w614456 0 x f y = fderiv ℂ (w344057 K f) (K.cd y) (W K x y) := by
  have hd := (w186131 (K := K) m hy).hasFDerivAt
  have e : (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) = w344057 K f ∘ Prod.snd := by
    funext p; simp [w344057]
  show fderiv ℂ (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) (1, K.cd y) (K.V (0, x) (1, K.cd y)) = _
  rw [e, (HasFDerivAt.comp (1, K.cd y) hd hasFDerivAt_snd).fderiv]
  rfl

variable (K) in
def w214359 (h : w947202) (x : w295602 D.n ℂ) (F : R D) : R D :=
  mk (K.w614456 0 x (lift F)) ((h.w393737 D K).2.2.2.1 0 x _ (w209072 F))

theorem w826323 (h : w947202) (x : w295602 D.n ℂ) (F : R D) {f : w295602 D.n ℝ → ℂ} (m : f ∈ D.w414667)
    (e : ∀ p : D.X, f p.1 = F.1 p) (p : D.X) :
    (w214359 K h x F).1 p = fderiv ℂ (w344057 K f) (K.cd p.1) (W K x p.1) := by
  show K.w614456 0 x (lift F) p.1 = _
  rw [w421005 (w209072 F) x p.2, (w785933 (K := K) (fun y hy => (v456568 F ⟨y, hy⟩).trans (e ⟨y, hy⟩).symm) p.2).fderiv_eq]

variable (K) in
def w577489 (h : w947202) (x : w295602 D.n ℂ) : Derivation ℂ (R D) (R D) :=
  Derivation.mk'
    { toFun := w214359 K h x
      map_add' := fun F G => w906786 fun p => by
        have m : lift F + lift G ∈ D.w414667 := (w902096 D).add_mem (w209072 F) (w209072 G)
        rw [w826323 h x (F + G) m (fun q => show lift F q.1 + lift G q.1 = F.1 q + G.1 q by rw [v456568, v456568]) p]
        change _ = (w214359 K h x F).1 p + (w214359 K h x G).1 p
        rw [w826323 h x F (w209072 F) (v456568 F) p, w826323 h x G (w209072 G) (v456568 G) p]
        show fderiv ℂ (w344057 K (lift F) + w344057 K (lift G)) _ _ = _
        rw [((w186131 (w209072 F) p.2).hasFDerivAt.add (w186131 (w209072 G) p.2).hasFDerivAt).fderiv]; rfl
      map_smul' := fun c F => w906786 fun p => by
        have m : c • lift F ∈ D.w414667 := (w902096 D).smul_mem (w209072 F) c
        rw [w826323 h x (c • F) m (fun q => show c • lift F q.1 = c • F.1 q by rw [v456568]) p]
        change _ = c * (w214359 K h x F).1 p
        rw [w826323 h x F (w209072 F) (v456568 F) p]
        show fderiv ℂ (c • w344057 K (lift F)) _ _ = _
        rw [((w186131 (w209072 F) p.2).hasFDerivAt.const_smul c).fderiv]; rfl }
    fun F G => w906786 fun p => by
      have m : lift F * lift G ∈ D.w414667 := (w902096 D).mul_mem (w209072 F) (w209072 G)
      change (w214359 K h x (F * G)).1 p = F.1 p * (w214359 K h x G).1 p + G.1 p * (w214359 K h x F).1 p
      rw [w826323 h x (F * G) m (fun q => show lift F q.1 * lift G q.1 = F.1 q * G.1 q by rw [v456568, v456568]) p,
        w826323 h x F (w209072 F) (v456568 F) p, w826323 h x G (w209072 G) (v456568 G) p]
      show fderiv ℂ (w344057 K (lift F) * w344057 K (lift G)) _ _ = _
      rw [((w186131 (w209072 F) p.2).hasFDerivAt.mul (w186131 (w209072 G) p.2).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w378075 p.2, v456568]
end

section
variable [IsDomain (R D)] (K : w151962 D) (h : w947202)
theorem w105898 (x : w295602 D.n ℂ) (F : R D) (p : D.X) :
    (w577489 K h x F).1 p = fderiv ℂ (w344057 K (lift F)) (K.cd p.1) (W K x p.1) := w826323 h x F (w209072 F) (v456568 F) p
theorem w789343 (x z : w295602 D.n ℂ) (y : w295602 D.n ℝ) : W K (x + z) y = W K x y + W K z y := by simp only [W, mulVec_add]
theorem w412326 (c : ℂ) (x : w295602 D.n ℂ) (y : w295602 D.n ℝ) : W K (c • x) y = c • W K x y := by simp only [W, mulVec_smul]

def v932159 : w295602 D.n ℂ →ₗ[ℂ] Derivation ℂ (M D) (M D) where
  toFun x := w069117 (w577489 K h x)
  map_add' x z := w968131 fun F => by
    rw [Derivation.add_apply, w199500, w199500, w199500, ← map_add]
    congr 1
    exact w906786 fun p => by
      change (w577489 K h (x + z) F).1 p = (w577489 K h x F).1 p + (w577489 K h z F).1 p
      rw [w105898, w105898, w105898, w789343, map_add]
  map_smul' c x := w968131 fun F => by
    rw [Derivation.smul_apply, w199500, w199500, RingHom.id_apply, Algebra.smul_def (A := M D), ← v731433]
    congr 1
    exact w906786 fun p => by
      change (w577489 K h (c • x) F).1 p = c * (w577489 K h x F).1 p
      rw [w105898, w105898, w412326, map_smul, smul_eq_mul]
theorem w697869 (x : w295602 D.n ℂ) (F : R D) : v932159 K h x (ι F) = ι (w577489 K h x F) := w199500 _ F

theorem w370425 (q : Fin K.N) : (fun y => K.cd y q) ∈ D.w414667 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 K.op.2.2.1
  refine ⟨⟨fun z => (K.A *ᵥ z) q, ?_, fun y hy => ?_⟩, C, 0, fun y hy => ?_⟩
  · show DifferentiableOn ℂ (fun z : Fin D.n → ℂ => ∑ j, K.A q j * z j) _
    fun_prop
  · show K.cd y q = (K.A *ᵥ D.co D.y₀ y) q
    rw [← (K.bij.2 y hy).2.2, mulVec_mulVec, K.w085426.1, one_mulVec]
  · simpa using (norm_le_pi_norm (K.cd y) q).trans (hC _ (w404326 hy))
def w909415 (q : Fin K.N) : R D := mk _ (w370425 K q)
end

section
variable [IsDomain (R D)] {K : w151962 D} (h : w947202)
theorem w257593 {L : Type} [Field L] {u g : L} (hg : g ≠ 0) : u / g ^ 2 * (g * g) = u := by
  rw [← sq]; exact div_mul_cancel₀ u (pow_ne_zero 2 hg)
theorem w550146 {y : w295602 D.n ℝ} {hy : y ∈ D.X} {G : R D} (g : w979494 D ⟨y, hy⟩ G ≠ 0) : G ≠ 0 := by
  rintro rfl; exact g (map_zero _)

theorem w661328 {y : w295602 D.n ℝ} (hy : y ∈ D.X) (q : Fin K.N) : ι (w909415 K q) ∈ v129527 D y ∧ val y (ι (w909415 K q)) = K.cd y q := by
  refine ⟨w228450 (w963709 hy _), ?_⟩
  rw [v994837 (w963709 hy _), map_one, div_one]; rfl

theorem w604585 {y : w295602 D.n ℝ} (hy : y ∈ D.X) (a : M D) : ∃ b ∈ v129527 D y, b ≠ 0 ∧ b * a ∈ v129527 D y := by
  obtain ⟨F, G, g, e⟩ := w304044 a
  exact ⟨ι G, w228450 (w963709 hy G), w726514 g, by rw [mul_comm, e]; exact w228450 (w963709 hy F)⟩

theorem w468747 {y : w295602 D.n ℝ} {a : M D} {F G : R D} (r : v208099 y a F G) (n : val y a ≠ 0) : a⁻¹ ∈ v129527 D y := by
  rw [v994837 r] at n
  have w085608 : w979494 D ⟨y, r.1⟩ F ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at n)
  have a0 : a ≠ 0 := by
    rintro rfl
    have := r.2.2
    rw [zero_mul] at this
    exact w550146 w085608 (w644635 (this.symm.trans (map_zero _).symm))
  exact w228450 ⟨r.1, w085608, (congrArg (a⁻¹ * ·) r.2.2).symm.trans (inv_mul_cancel_left₀ a0 _)⟩

theorem w926662 (x : w295602 D.n ℂ) {y : w295602 D.n ℝ} {a : M D} {F G : R D} (r : v208099 y a F G) :
    v208099 y (v932159 K h x a) (w577489 K h x F * G - F * w577489 K h x G) (G * G) := by
  refine ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r.2.1, ?_⟩
  change ext (w577489 K h x) a * ι (G * G) = _
  rw [w286000 _ (w550146 r.2.1) r.2.2, map_mul, map_sub, map_mul, map_mul]
  exact w257593 (w726514 (w550146 r.2.1))

theorem w905297 (K : w151962 D) {y : w295602 D.n ℝ} {a : M D} {F G : R D} (r : v208099 y a F G) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ hx : x ∈ D.X, v208099 x a F G ∧ val x a = lift F x / lift G x := by
  have c := (w054161 K.tow122178 (w209072 G).1 y r.1).eventually_ne (by rw [v456568 G ⟨y, r.1⟩]; exact r.2.1)
  filter_upwards [c, self_mem_nhdsWithin] with x hx m
  have w949345 : v208099 x a F G := ⟨m, by rw [w433548, ← v456568 G ⟨x, m⟩]; exact hx, r.2.2⟩
  exact ⟨m, w949345, by rw [v994837 w949345, w433548, w433548, ← v456568 F ⟨x, m⟩, ← v456568 G ⟨x, m⟩]⟩

theorem w004098 (h : w947202) (K : w151962 D) {y : w295602 D.n ℝ} {a : M D} {F G : R D} (r : v208099 y a F G) : w608761 D (val · a) y := by
  obtain ⟨φ, w464246, ev⟩ := w499379 h (w209072 F) r.1
  obtain ⟨ψ, w791590, w521630⟩ := w499379 h (w209072 G) r.1
  have w586492 : ψ (D.co D.y₀ y) ≠ 0 := by
    rw [← w521630.self_of_nhdsWithin r.1, v456568 G ⟨y, r.1⟩]; exact r.2.1
  refine ⟨fun z => φ z / ψ z, w464246.div w791590 w586492, ?_⟩
  filter_upwards [w905297 K r, ev, w521630] with x ⟨_, _, e⟩ e1 e2
  rw [e, e1, e2]

theorem v340681 (h : w947202) (K : w151962 D) {y : w295602 D.n ℝ} {a : M D} {F G : R D} (r : v208099 y a F G)
    (z : (val · a) =ᶠ[𝓝[D.X] y] 0) : a = 0 := by
  have e : lift F =ᶠ[𝓝[D.X] y] 0 := by
    filter_upwards [w905297 K r, z] with x ⟨m, w949345, e⟩ e'
    have g := w949345.2.1
    rw [w433548, ← v456568 G ⟨x, m⟩] at g
    rw [e'] at e
    exact (div_eq_zero_iff.1 e.symm).resolve_right g
  have w042989 : F = 0 := w906786 fun p => (v456568 F p).symm.trans (w390118 h (w209072 F) v643380 r.1 e _ p.2)
  have := r.2.2
  rw [w042989, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (w726514 (w550146 r.2.1))
end

section
variable [IsDomain (R D)]
theorem w994837 (f g : w295602 D.n ℝ → ℂ) (w187845 : f ∈ D.w414667) (w894435 : g ∈ D.w414667) :
    ∃ a : M D, ∀ y ∈ D.X, g y ≠ 0 → a ∈ v129527 D y ∧ val y a * g y = f y := by
  by_cases w586492 : mk g w894435 = 0
  · refine ⟨0, fun y hy n => absurd ?_ n⟩
    have := congrArg (fun F : R D => F.1 ⟨y, hy⟩) w586492
    exact this
  · refine ⟨ι (mk f w187845) / ι (mk g w894435), fun y hy n => ?_⟩
    have r : v208099 y (ι (mk f w187845) / ι (mk g w894435)) (mk f w187845) (mk g w894435) := ⟨hy, n, div_mul_cancel₀ _ (w726514 w586492)⟩
    exact ⟨w228450 r, v939105 r⟩
end

section
variable {K : w151962 D}
theorem w243168 {f g : w295602 D.n ℝ → ℂ} (w187845 : f ∈ D.w414667) (w894435 : g ∈ D.w414667) (e : ∀ x ∈ D.X, f x = g x)
    (x : w295602 D.n ℂ) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : K.w614456 0 x f y = K.w614456 0 x g y := by
  rw [w421005 w187845 x hy, w421005 w894435 x hy, (w785933 e hy).fderiv_eq]

theorem w201510 (h : w947202) {f : w295602 D.n ℝ → ℂ} (m : f ∈ D.w414667) (x z : w295602 D.n ℂ) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    K.w614456 0 x (K.w614456 0 z f) y - K.w614456 0 z (K.w614456 0 x f) y = -K.w614456 0 (ad D.L ℂ x *ᵥ z) f y := by
  obtain ⟨-, hs⟩ := (h.w393737 D K).2.2.2.2 y hy
  obtain ⟨w464246, ev⟩ := (hs 1).2 0 f
  have H := w499379 h m hy
  have a := (w464246 one_ne_zero).1 H
  have e1 := ev H (0, z); have e2 := ev H (0, x)
  have w059037 := (h.w393737 D K).2.2.1 (0, x) (0, z) (1, K.cd y) (K.hat 0 f) a
  dsimp only at e1 e2 w059037
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add] at e1 e2
  have w456038 : w240050.w269440 K.V (0, x) (w240050.w269440 K.V (0, z) (K.hat 0 f)) (1, K.cd y) =
      w240050.w269440 K.V (0, x) (K.hat 0 (K.w614456 0 z f)) (1, K.cd y) := by
    show fderiv ℂ (w240050.w269440 K.V (0, z) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.w614456 0 z f)) _ _
    rw [e1.fderiv_eq]
  have w475049 : w240050.w269440 K.V (0, z) (w240050.w269440 K.V (0, x) (K.hat 0 f)) (1, K.cd y) =
      w240050.w269440 K.V (0, z) (K.hat 0 (K.w614456 0 x f)) (1, K.cd y) := by
    show fderiv ℂ (w240050.w269440 K.V (0, x) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.w614456 0 x f)) _ _
    rw [e2.fderiv_eq]
  rw [w456038, w475049] at w059037
  exact w059037

variable [IsDomain (R D)]
theorem w911774 (h : w947202) (x z : w295602 D.n ℂ) (F : R D) :
    w577489 K h x (w577489 K h z F) - w577489 K h z (w577489 K h x F) = -w577489 K h (ad D.L ℂ x *ᵥ z) F := w906786 fun p => by
  have w646542 : K.w614456 0 z (lift F) ∈ D.w414667 := (h.w393737 D K).2.2.2.1 0 z _ (w209072 F)
  have w382937 : K.w614456 0 x (lift F) ∈ D.w414667 := (h.w393737 D K).2.2.2.1 0 x _ (w209072 F)
  change K.w614456 0 x (lift (w577489 K h z F)) p.1 - K.w614456 0 z (lift (w577489 K h x F)) p.1 = -K.w614456 0 (ad D.L ℂ x *ᵥ z) (lift F) p.1
  rw [w243168 (w209072 _) w646542 (fun q hq => v456568 (w577489 K h z F) ⟨q, hq⟩) x p.2,
    w243168 (w209072 _) w382937 (fun q hq => v456568 (w577489 K h x F) ⟨q, hq⟩) z p.2]
  exact w201510 h (w209072 F) x z p.2

theorem w122570 (h : w947202) (x z : w295602 D.n ℂ) (a : M D) :
    v932159 K h x (v932159 K h z a) - v932159 K h z (v932159 K h x a) = -v932159 K h (ad D.L ℂ x *ᵥ z) a := by
  have : ⁅v932159 K h x, v932159 K h z⁆ = -v932159 K h (ad D.L ℂ x *ᵥ z) := w968131 fun F => by
    rw [Derivation.commutator_apply, w697869, w697869, w697869, w697869, Derivation.neg_apply, w697869, ← map_sub, ← map_neg, w911774]
  have := congrArg (· a) this
  simpa only [Derivation.commutator_apply, Derivation.neg_apply] using this
end
end w156622
end w581521.w704916
