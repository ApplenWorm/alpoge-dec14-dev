import P.M89527

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Finset w063846 w581521.L Complex
open w933418 (Frame w289150 Over w940399 v159054 v083616)
open w380013 (w579524 w394300 w387038)

variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p) {R : Type} [CommRing R] {M M' M'' d : ℕ} {y : w295602 D.n ℝ}
abbrev w040329 (x : R →+* e.w.V) : R →+* ℂ := e.w.V.subtype.comp x
abbrev v458770 : ℂ →+* ℂ := e.v.σ.toRingHom
def w161820 (k : w427199 e.s.N ℂ) : Prop := w560912 e.s.w k ∧ w779882 e.v k ∧ ∃ k', w779882 e.v k' ∧ k' * k = 1
def w305071 (a : w289150 e.w C e.s M) (x : a.R →+* e.w.V) : w427199 e.s.m ℂ := (of fun i j => a.A i (e.s.low j).1).map (w040329 e x)
def w121925 (a : w289150 e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R) : w427199 e.s.m ℂ := (of fun i j => a.d i (f j)).map (w040329 e x)
structure w574571 (a : w289150 e.w C e.s M) (b : w289150 e.w C e.s M') (x : a.R →+* e.w.V) (η : b.R →+* a.R) (k : w427199 e.s.N ℂ) : Prop where
  w113447 : w161820 e k
  w707046 : w121925 e a x (fun j => η (b.t j)) * w305071 e b (x.comp η) = w305071 e a x * (w683382 e.s.low k)ᵀ
  fr : ∀ ξ G G', e.ι.comp ξ = x → w394300 e a e.w836620 ξ G → w394300 e b e.w836620 (ξ.comp η) G' →
    G'.map (w040329 e e.ι) * k = k.map (v458770 e) * G.map (w040329 e e.ι)
variable {e} {a : w289150 e.w C e.s M} {b : w289150 e.w C e.s M'} {c : w289150 e.w C e.s M''} {x : a.R →+* e.w.V} {η : b.R →+* a.R}
  {k k' : w427199 e.s.N ℂ} {E E' : w387038 e} {α : w427199 D.n ℚ}
theorem w161820.mul (h : w161820 e k) (h' : w161820 e k') : w161820 e (k * k') :=
  let ⟨u, i, l⟩ := h.2.2; let ⟨u', i', l'⟩ := h'.2.2
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, u' * u, i'.mul i, by rw [mul_assoc, ← mul_assoc u, l, one_mul, l']⟩
theorem w161820.v308409 (h : w161820 e k) : ∃ u, w161820 e u ∧ u * k = 1 :=
  let ⟨u, i, l⟩ := h.2.2; ⟨u, ⟨h.1.v308409 l, i, k, h.2.1, mul_eq_one_comm.1 l⟩, l⟩
theorem w161820.w648953 (h : w161820 e k) {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // e.s.w a = j}) (l : ℂ) (z : κ → ℂ)
    (z0 : z ≠ 0) (s : w683382 q k *ᵥ z = l • z) : e.v.ν l = 1 :=
  let ⟨u, g, i⟩ := h.v308409
  w779882.v791575 (U := w683382 q k) (U' := w683382 q u) (fun _ _ => h.2.1 _ _) (fun _ _ => g.2.1 _ _)
    (by rw [← w687994 q g.1 h.1, i, w051372]) z0 s
theorem w960752 (x : R →+* e.w.V) {g : w427199 e.s.N R} (u : IsUnit g) (f : w560912 e.s.w (g.map (w040329 e x))) : w161820 e (g.map (w040329 e x)) :=
  let ⟨g', i⟩ := u.exists_left_inv
  ⟨f, fun _ _ => (e.w285451 _).1 (x _).2, g'.map (w040329 e x), fun _ _ => (e.w285451 _).1 (x _).2,
    Matrix.map_mul.symm.trans (i ▸ Matrix.map_one _ (map_zero _) (map_one _))⟩
theorem w082872 (o : a.w662836 x y E) : y ∈ D.X := (a.fr x y E o).1.choose_spec.1
theorem w221738 : v159054 (D' := D) 1 y = y := (congrArg (· *ᵥ y) w261683).trans (one_mulVec y)
theorem w452417 (o : a.w662836 x y E) : a.w662836 x (v159054 (D' := D) 1 y) E := (congrArg (a.w662836 x · E) w221738).mpr o
theorem w150567 (h : 0 < d) : w940399 D D d 1 :=
  have o : D.Hom D 1 := ⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y h => (congrArg (· ∈ D.X) w221738).mpr h⟩
  ⟨h, o, 1, o, mul_one _, mul_one _, fun i j => by constructor <;> simp only [one_apply] <;> split_ifs <;> simp⟩
theorem w501138 : v083616 (1 : w427199 D.n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w167416 {f : Fin e.s.m → a.R} {z : b.R →+* e.w.V} {B : w427199 e.s.m ℂ} (h : w121925 e a x f * w305071 e b z = w305071 e a x * Bᵀ)
    (l : 1 ≤ e.v.ν B.det) : IsUnit (x (of fun i j => a.d i (f j)).det) := by
  have := congrArg (fun A => e.v.ν A.det) h
  simp only [det_mul, map_mul, det_transpose, w121925, w305071, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact (w925577 e).2 ((one_le_mul_of_one_le_of_one_le ((w925577 e).1 (a.w076561.map x)) l).trans (this.ge.trans
    (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.w285451 _).1 (z _).2))))
variable (H : w947202 e)
include H
theorem w124499 (m : a ∈ e.𝒜 M) (ξ : a.R →+* e.W) : ∃ G, w394300 e a e.w836620 ξ G :=
  let ⟨φ, f⟩ := (H.ok M a m).1; let ⟨G, u⟩ := H.fb M a m φ f ξ; ⟨G, φ, f, u⟩
theorem w145165 (m : 3 ∣ M) (o : a.w662836 x y E) (o' : a.w662836 x y E') : E' = E := by
  obtain ⟨γ, g, s, t⟩ := ((a.fr x y E o).2.2 y E').1 o'
  have w : D.v460018 ⊥ y = {y} := Set.ext fun z => ⟨fun h => sub_eq_zero.1 ((w934931 (W := ⊥)).2 (fun _ h =>
    (congrArg w729349 h).trans (funext fun _ => Rat.cast_zero)) h.2), fun h => (congrArg (· ∈ D.v460018 ⊥ y) h).mpr (v286093.w529582 (w082872 o))⟩
  have := (H.c2 D ⊥ y γ ((Subgroup.closure_mono fun _ h => And.intro h.1 fun i j =>
    (Int.natCast_dvd_natCast.2 m).trans (h.2 i j) : D.w499190 M ≤ D.w499190 3) g)
    ⟨v286093.w536226 (w082872 o), fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, ← s])).2
  have k : w430843 γ = 1 := ext_of_mulVec_single fun i => (this _ (w860166.2 fun x h => by
    rw [show x = 0 from h, w611040, zero_mulVec])).trans (one_mulVec _).symm
  rw [← t, show γ.1.map (Int.cast : ℤ → ℂ) = v083616 (w430843 γ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, k, w501138,
    Matrix.mul_one]
theorem v754230 (w845128 : a ∈ e.𝒜 M) (w841755 : b ∈ e.𝒜 M') (m : 3 ∣ M) (m' : 3 ∣ M') (cd : d.Coprime p) (hk : w940399 D D d α)
    {g : GL (Fin e.s.N) a.R} (h : Over a b η g α) (o : a.w662836 x y E) (o' : b.w662836 (x.comp η) (v159054 α y) E') :
    ∃ k, w574571 e a b x η k ∧ E' * v083616 α = k * E := by
  have fl : w560912 e.s.w g.1 := h.2.1
  refine ⟨g.1.map (w040329 e x), ⟨w960752 x g.isUnit (fl.map (map_zero _)), Matrix.ext fun i j => ?_, ?_⟩, ?_⟩
  · have u : ad e.s.L a.R (g.1 *ᵥ a.A i - ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) = g.1.map (-a.d i) * g⁻¹.1 := by
      rw [Units.eq_mul_inv_iff_mul_eq, w550753, sub_mul, ← h.1 i, ← h.2.2.1, one_smul, sub_add_cancel_right]; rfl
    have v : ∀ z, ad e.s.L ℂ (w040329 e x ∘ z) = (ad e.s.L a.R z).map (w040329 e x) := fun z => Matrix.ext fun i j => by
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
    have := w436357 (a.fr x y E o).2.1 (w082872 o) ((congrArg (w560912 e.s.w) ((v _).trans (congrArg (Matrix.map · (w040329 e x)) u))).mpr
      (((fl.map (map_zero _)).mul (fl.v308409 g.inv_mul)).map (map_zero _))) (e.s.low j).2
    rw [Function.comp_apply, Pi.sub_apply, ← congrFun (w935132 e.s.low fl fun c l => absurd l (Fin.not_lt_zero _)) j, map_sub,
      sub_eq_zero] at this
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  · rintro ξ G _ rfl u ⟨φ, f, Y', t', rfl⟩
    obtain ⟨φ', f', s, w⟩ := e.w369873.nat M M' a w845128 b w841755 η g α d cd hk h φ f
    obtain ⟨Y, t, rfl⟩ := (H.ok M a w845128).2 φ' f' ξ G u
    have z := H.nat M M' a w845128 b w841755 φ' φ η g.1 f' f h.1 _ _ Y Y' t
      ((congrArg (fun q => w380013.w568236 e.H (e.v157470 b φ) (w518100 e) (ξ.comp q) (e.w836620.comp (ξ.comp η)) Y') s).mpr t')
    have w' : (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (ξ.comp φ') * (e.Φ a φ').map ξ :=
      (Matrix.map_mul (L := (e.Φ b φ).map η) (M := g.1) (f := ξ)).symm.trans ((congrArg (Matrix.map · ξ) w).trans
        (Matrix.map_mul (L := g.1.map φ') (M := e.Φ a φ') (f := ξ)))
    have r : Y' * (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (e.w836620.comp ξ) * (Y * (e.Φ a φ').map ξ) := by
      rw [mul_assoc, w', ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) z
    replace r := congrArg (w040329 e e.ι).mapMatrix r
    rw [map_mul, map_mul _ (g.1.map _)] at r
    exact r.trans (congrArg (· * _) (Matrix.ext fun i j => e.hK.1 (ξ (g.1 i j))))
  · obtain ⟨E₁, E₂, u, u', w⟩ := h.2.2.2 x y E o
    rw [w145165 H m o u, w145165 H m' o' u', Nat.cast_one, one_smul] at w
    exact w
theorem w574571.comp (w841755 : b ∈ e.𝒜 M') {θ : c.R →+* b.R} (h : w574571 e a b x η k) (h' : w574571 e b c (x.comp η) θ k') :
    w574571 e a c x (η.comp θ) (k' * k) := by
  refine ⟨h'.w113447.mul h.w113447, ?_, fun ξ G G' s u u' => ?_⟩
  · rw [w687994 _ h'.w113447.1 h.w113447.1, transpose_mul, ← mul_assoc, ← h.w707046, mul_assoc, ← h'.w707046, ← mul_assoc]
    refine congrArg (· * _) (Matrix.ext fun i j => (congrArg (w040329 e x) (v113546 (H.w895915 p _ _ b.t ⟨b.w589363, b.w619158⟩ b.w368920) b.dt a.w589363
      a.w619158.toIsHausdorff η (a.d i) (θ (c.t j)))).trans ?_)
    simp only [map_sum, map_mul]
    rfl
  · obtain ⟨G₁, u₁⟩ := w124499 H w841755 (ξ.comp η)
    rw [← mul_assoc, h'.fr _ G₁ G' (s ▸ rfl) u₁ u', mul_assoc, h.fr ξ G G₁ s u u₁, Matrix.map_mul, mul_assoc]
theorem v224196 {b b' : w289150 e.w C e.s 3} (w841755 : b ∈ e.𝒜 3) (mb' : b' ∈ e.𝒜 3) (cd : d.Coprime p) (hk : w940399 D D d α)
    {x : b.R →+* e.w.V} {x' : b'.R →+* e.w.V} (o : b.w662836 x y E) (o' : b'.w662836 x' (v159054 α y) E') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z η η' k k',
      RingHom.comp z η = x ∧ RingHom.comp z η' = x' ∧ w574571 e a b z η k ∧ w574571 e a b' z η' (k' * k) ∧ w161820 e k' ∧ E' * v083616 α = k' * E := by
  have h1 : w940399 D D d 1 := w150567 hk.1
  have m : 3 ∣ 3 * 1 * d ^ 2 := dvd_mul_right 3 _
  obtain ⟨a₀, m₀, x₀, w009972, g₀, ⟨E₀, w737203⟩, rfl, v₀⟩ := e.w369873.w548916 1 d 1 y b w841755 x E p.coprime_one_left cd h1 (w082872 o) (w452417 o)
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, rfl, v₁⟩ := e.w369873.w548916 1 d α y b' mb' x' E' p.coprime_one_left cd hk (w082872 o) o'
  obtain ⟨a, w845128, w930615, θ₁, f₀, f₁, z, w₀, w₁, rfl, rfl, F, q⟩ := e.w369873.meet _ a₀ m₀ a₁ m₁ _ _ y _ _ w737203 o₁
  obtain ⟨k₀, r₀, s₀⟩ := v754230 H m₀ w841755 m dvd_rfl cd h1 v₀ w737203 (w452417 o)
  obtain ⟨k₁, r₁, s₁⟩ := v754230 H m₁ mb' m dvd_rfl cd hk v₁ o₁ o'
  obtain ⟨l₀, t₀, u₀⟩ := v754230 H w845128 m₀ m m cd h1 w₀ q (w452417 w737203)
  obtain ⟨l₁, t₁, u₁⟩ := v754230 H w845128 m₁ m m cd h1 w₁ q (w452417 o₁)
  rw [w501138, Matrix.mul_one] at s₀ u₀ u₁
  obtain ⟨u, g, i⟩ := (r₀.w113447.mul t₀.w113447).v308409
  refine ⟨_, a, w845128, z, w930615.comp w009972, θ₁.comp η₁, _, k₁ * l₁ * u, rfl, rfl, t₀.comp H m₀ r₀, ?_, (r₁.w113447.mul t₁.w113447).mul g, ?_⟩
  · rw [mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁)]; exact t₁.comp H m₁ r₁
  · rw [s₁, s₀, u₀, u₁, ← Matrix.mul_assoc k₀, ← Matrix.mul_assoc _ (k₀ * l₀), mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁),
      Matrix.mul_assoc]

end w581521.w851932
