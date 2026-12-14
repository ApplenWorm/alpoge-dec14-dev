import P.M34877
import P.M97952
import P.M64878
import P.M24192
import P.M21636
import P.M32523
import P.M92669

set_option autoImplicit false
noncomputable section
namespace w837530.w801339
open Matrix Complex w581521 w581521.L w175273 w175273.S w175273.w675311
open w810138 (w300491 v460876 Lie w040329 w499241)
open w228282 (w496204 w228578 w982834 v708981 w534672)
open w174642.B (w258383 w982633 w698773 w232181 w845838 w384556)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ} {D : w194980 n} {μ₀ μ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r}

def v388347 {R : Type} [Zero R] (A : v460876 (g + r) R) (C : v460876 g' R) : v460876 (g + g' + (r + 0)) R := w496204 (g := g') (r := 0) (g₁ := g) (r₁ := r) A C
section
variable {R : Type} [Field R] (A A' : v460876 (g + r) R) (C C' : v460876 g' R)
theorem w297901 : v388347 A C + v388347 A' C' = v388347 (A + A') (C + C') := w228282.w753698.w682522 (g := g') (r := 0) A A' C C'
theorem w819563 : v388347 A C - v388347 A' C' = v388347 (A - A') (C - C') := w228282.w753698.w097241 (g := g') (r := 0) A A' C C'
theorem w685615 (t : R) : t • v388347 A C = v388347 (t • A) (t • C) := w228282.w753698.w410701 (g := g') (r := 0) A C t
theorem w419772 : v388347 A C * v388347 A' C' = v388347 (A * A') (C * C') := w228282.LT.w605654.w600590 (g := g') (r := 0) A A' C C'
theorem w212386 {S : Type} [Zero S] (f : R → S) (h : f 0 = 0) : (v388347 A C).map f = v388347 (A.map f) (C.map f) :=
  w228282.LT.w605654.w360105 (g := g') (r := 0) f h A C
variable {A A' C C'}
theorem w980218 (h : v388347 A C = v388347 A' C') : A = A' ∧ C = C' := w228282.w753698.w592851 (g := g') (r := 0) h
end
theorem w563865 {σ : w300491 g'} : σ ∈ w982834 g' 0 ↔ σ ∈ w499241 g' := ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem w230021 (a : w481439) {σ : w300491 g'} (h : σ ∈ w499241 g') : w228282.w779923 (g := g') (r := 0) σ = v708981 (w040329 σ) := by
  have := congrArg w228282.w769232 (a.l.w751528 g' 0 σ (w563865.2 h)).2.2.1
  rw [((a.l.w057649 g' 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1] at this
  refine Eq.trans ?_ this
  ext (i | i) (j | j) <;> rfl
theorem w330205 (𝔥 : Lie (g + r)) : w228282.v482476 g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨_, rfl, rfl⟩
  simpa using 𝔥.zero_mem)
theorem v224196 {k : ℕ} {x : w295602 k ℝ} {A : Matrix (Fin k) (Fin n) ℂ} : v337716 ((2 : ℝ) • x) = A *ᵥ ((2 * I) • μ) ↔ v337716 x = A *ᵥ (I • μ) := by
  rw [mul_smul, mulVec_smul, show v337716 ((2 : ℝ) • x) = (2 : ℂ) • v337716 x from funext fun i => by simp [v337716]]
  exact (smul_right_injective _ two_ne_zero).eq_iff

variable (e : v200799 D μ₀ r B 𝔲) (c : w174642.v748001 B.D.L B.D.y₀ g' m)
theorem w531602 (x : w295602 B.D.n ℝ) : v708981 (c.v463679 x) = w258383 ℂ c (v337716 ((2 : ℝ) • x)) + w982633 ℂ c (v337716 c.t) := by
  rw [w174642.B.w290572, ← map_smul]
  generalize (2 : ℝ) • x = y
  ext; simp [v708981, w698773, w232181, Matrix.sum_apply, v337716]
theorem w425037 (x w) : (w258383 ℂ c x + w982633 ℂ c w).map re = w258383 ℝ c (re ∘ x) + w982633 ℝ c (re ∘ w) := by
  ext; simp [w698773, w232181, Matrix.sum_apply]
theorem w973625 (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (w258383 ℂ c x + w982633 ℂ c w).map φ = w258383 ℚ c (φ ∘ x) + w982633 ℚ c (φ ∘ w) := by
  ext; simp [w698773, w232181, Matrix.sum_apply, mul_comm (x _), mul_comm (w _), ← Rat.smul_def, mul_comm (φ _)]
def w492462 (R : Type) [Field R] : (w295602 n R × w295602 m R) →ₗ[R] v460876 (g + g' + (r + 0)) R where
  toFun p := v388347 (ex R e.ρ p.1) (w258383 R c (w246276 R e.α *ᵥ p.1) + w982633 R c p.2)
  map_add' p q := by
    simp only [w297901, Prod.fst_add, Prod.snd_add, map_add, mulVec_add]
    exact congrArg _ (add_add_add_comm ..)
  map_smul' t p := by simp only [w685615, Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul, smul_add, RingHom.id_apply]
theorem w275361 (x w) : w492462 e c ℚ (x, w) = v388347 (e.ρ x) (w258383 ℚ c (e.α *ᵥ x) + w982633 ℚ c w) := congrArg (v388347 · _) (w229286 e.ρ LinearMap.id x)
theorem w312325 (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (w492462 e c ℂ (x, w)).map φ = w492462 e c ℚ (φ ∘ x, φ ∘ w) := by
  rw [w275361, ← w229286, ← w783970, ← w973625]; exact w212386 _ _ _ φ.map_zero
theorem w612451 (x w y v) : ⁅w492462 e c ℚ (x, w), w492462 e c ℚ (y, v)⁆ = w492462 e c ℚ (ad D.L ℚ x *ᵥ y, 0) := by
  rw [Ring.lie_def, w275361, w275361, w275361, w419772, w419772, w819563, w174642.B.w139012, (e.w059037 x).2.2, w262166, map_zero, add_zero (w258383 ℚ c _)]
theorem w069859 {x w y v} (h : w492462 e c ℚ (x, w) = w492462 e c ℚ (y, v)) : x = y := by
  rw [w275361, w275361] at h
  exact inj e (w980218 h).1 (w845838 c B.D.mem (w384556 c w) (w384556 c v) (w980218 h).2)
def w329807 (D : w194980 n) (U : w508236 n) : Prop := ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem w421852 : w329807 D ⊤ := fun _ _ _ _ => trivial
theorem w200059 : w329807 D ⊥ := by rintro _ - _ rfl; exact mulVec_zero _
variable {U : w508236 n} (u : w329807 D U)
def v074802 : Lie (g + g' + (r + 0)) := { (U.prod ⊤).map (w492462 e c ℚ) with
  lie_mem' := by
    rintro _ _ ⟨p, a, rfl⟩ ⟨q, b, rfl⟩
    exact ⟨(_, 0), ⟨u _ a.1 _ b.1, trivial⟩, (w612451 e c p.1 p.2 q.1 q.2).symm⟩ }
theorem w135869 {A} : A ∈ v074802 e c u ↔ ∃ x ∈ U, ∃ w, w492462 e c ℚ (x, w) = A :=
  ⟨fun ⟨p, a, h⟩ => ⟨p.1, a.1, p.2, h⟩, fun ⟨x, a, w, h⟩ => ⟨(x, w), ⟨a, trivial⟩, h⟩⟩
theorem w050084 {x w} : w492462 e c ℂ (x, w) ∈ w228282.v015092 (v074802 e c u) ↔ x ∈ w534672 ℂ (U : Set (w295602 n ℚ)) := by
  rw [w228282.w753698.w101330, w534748.w401648]
  refine forall_congr' fun φ => ?_
  rw [w312325, w135869]
  exact ⟨fun ⟨y, a, v, h⟩ => w069859 e c h ▸ a, fun a => ⟨_, a, _, rfl⟩⟩
theorem w121806 : w228282.v015092 (v074802 e c u) ≤ LinearMap.range (w492462 e c ℂ) := Submodule.span_le.2 (by
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  refine ⟨(v508012 ℂ p.1, v508012 ℂ p.2), w577332 fun φ => ?_⟩
  have k : ∀ {N} (x : w295602 N ℚ), φ ∘ v508012 ℂ x = φ 1 • x := fun x => funext fun i =>
    (congrArg φ (Rat.smul_one_eq_cast ℂ _).symm).trans ((φ.map_smul _ _).trans (mul_comm _ _))
  rw [w312325, k, k, ← Prod.smul_mk, map_smul, ← w000817, one_smul]; rfl)
variable (a : w481439)
include a
theorem v477196 : ∀ A ∈ v074802 e c u, w228282.w155687 A := fun A h => by
  obtain ⟨x, -, w, rfl⟩ := (w135869 e c u).1 h
  obtain ⟨s, t, k⟩ := (e.w059037 x).1
  rw [w275361]
  exact ⟨(w228282.w753698.w177391 (g := g') (r := 0)).2 ⟨s, w174642.B.w771417 c a.G.f.w613409 _ ((w174642.B.w512826 c _).2 ⟨_, _, rfl⟩)⟩, t,
    (w228282.w753698.w015647 (g := g') (r := 0) t).2 ⟨k, fun j => j.elim0⟩⟩
variable {c} {τ : w295602 B.D.n ℝ → w300491 g'} (w384715 : w399838.B.w925012 c τ)
include w384715
theorem w449027 (h : μ ∈ v202846 D μ₀) : v458770 e τ μ ∈ w982834 (g + g') (r + 0) ∧ w228282.w779923 (v458770 e τ μ) = w492462 e c ℂ ((2 * I) • μ, v337716 c.t) := by
  obtain ⟨x, p, q⟩ := w023841 e h
  obtain ⟨k, -, k'⟩ := (a.l.w055765 g r g' 0).1 (e.σ μ).1 (τ (e.σ μ).2)
  have o := w384715 _ x.2
  have s := k.2 ⟨x.1, w563865.2 o.1.1⟩
  refine ⟨s, (k' s).trans ?_⟩
  rw [w230021 a o.1.1, o.2, w531602, v224196.2 p, q]; rfl
theorem v620471 (h : μ ∈ v202846 D μ₀) : w228282.w668408 (v074802 e c u) (v458770 e τ μ) ↔ μ ∈ w534672 ℂ (U : Set (w295602 n ℚ)) := by
  obtain ⟨p, q⟩ := w449027 e a w384715 h
  rw [w228282.w668408, and_iff_right p, and_iff_right (v477196 e c u a), q, w050084, Submodule.smul_mem_iff _ (by simp)]
variable (pt : w174642.w188430)
include pt
theorem w069986 {T} (h : w228282.w668408 (v074802 e c u) T) : T ∈ v458770 e τ '' v202846 D μ₀ := by
  obtain ⟨⟨ν, w⟩, k⟩ := w121806 e c u h.2.2
  obtain ⟨μ, rfl⟩ : ∃ μ, (2 * I) • μ = ν := ⟨(2 * I)⁻¹ • ν, smul_inv_smul₀ (by simp) _⟩
  obtain ⟨s, σ, rfl⟩ := w228282.w753698.w683382 (g := g') (r := 0) a.l.w751528 h.1 k.symm
  obtain ⟨w456038, -, w475049⟩ := (a.l.w055765 g r g' 0).1 s σ
  obtain ⟨m1, w066881⟩ := w456038.1 h.1
  obtain ⟨p, q⟩ := w980218 (k.trans (w475049 h.1))
  replace q := q.trans (w230021 a w066881.2)
  obtain ⟨x, hx, o⟩ := pt g' _ m _ _ c B.D.mem σ ((w228282.v542856.U.w266337 a.G.f.w079153).2 ⟨w066881.2, (w174642.B.w990276 c _).2
    ⟨_, _, (congrArg (Matrix.map · re) q).symm.trans (w425037 c _ _)⟩⟩)
  have z := (w079735 e (μ := μ) (x := (s, x))).2 ⟨⟨m1, hx⟩, v224196.1 (w845838 c B.D.mem (w384556 c _) (w384556 c _)
    (q.trans ((congrArg v708981 o.2).trans (w531602 c x)))).symm, p.symm⟩
  refine ⟨μ, z.1, ?_⟩
  rw [v458770, ← z.2]
  exact congrArg (w228578 (g := g') (r := 0) s) ((a.G.f.w079153 g').2.1 (w384715 x hx).1.1 w066881.2 ((w384715 x hx).2.trans o.2.symm))
theorem w373349 (h : μ ∈ v232593 D μ₀ U) : w228282.w668408 (v074802 e c u) (v458770 e τ μ) ∧ w228282.v460018 (v074802 e c u) (v458770 e τ μ) = v458770 e τ '' v232593 D μ₀ U := by
  have k := (v620471 e u a w384715 h.1).2 h.2
  refine ⟨k, Set.ext fun T => k.w784722.trans ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨ν, p, rfl⟩ := w069986 e u a w384715 pt t
    exact ⟨ν, ⟨p, (v620471 e u a w384715 p).1 t⟩, rfl⟩
  · rintro ⟨ν, p, rfl⟩
    exact (v620471 e u a w384715 p.1).2 p.2
theorem top (h : μ ∈ v202846 D μ₀) : w228282.w668408 (v074802 e c w421852) (v458770 e τ μ) ∧ w228282.v460018 (v074802 e c w421852) (v458770 e τ μ) = v458770 e τ '' v202846 D μ₀ := by
  have k : v232593 D μ₀ ⊤ = v202846 D μ₀ := Set.ext fun _ => and_iff_left (w534748.w401648.2 fun _ => trivial)
  exact k ▸ w373349 e w421852 a w384715 pt (k.ge h)
theorem v037707 {𝔩 T} (h : w228282.w668408 𝔩 T) (s : w228282.v460018 𝔩 T ⊆ v458770 e τ '' v202846 D μ₀) :
    ∃ U, w329807 D U ∧ (v232593 D μ₀ U).Nonempty ∧ w228282.v460018 𝔩 T = v458770 e τ '' v232593 D μ₀ U := by
  obtain ⟨U, hU'⟩ : ∃ U : w508236 n, ∀ x, x ∈ U ↔ ∃ w, w492462 e c ℚ (x, w) ∈ 𝔩 := ⟨(𝔩.toSubmodule.comap (w492462 e c ℚ)).map (LinearMap.fst _ _ _),
    fun x => ⟨by rintro ⟨p, k, rfl⟩; exact ⟨p.2, k⟩, fun ⟨w, k⟩ => ⟨(x, w), k, rfl⟩⟩⟩
  have u : w329807 D U := fun x p y q => let ⟨w, p⟩ := (hU' x).1 p; let ⟨v, q⟩ := (hU' y).1 q
    (hU' _).2 ⟨0, w612451 e c x w y v ▸ 𝔩.lie_mem p q⟩
  have s' : w228282.v460018 𝔩 T ⊆ v458770 e τ '' v232593 D μ₀ U := fun T' t => by
    obtain ⟨ν, p, rfl⟩ := s t
    have := (h.w784722.1 t).2.2
    rw [(w449027 e a w384715 p).2, w228282.w753698.w101330] at this
    exact ⟨ν, ⟨p, (Submodule.smul_mem_iff _ (show 2 * I ≠ 0 by simp)).1 (w534748.w401648.2 fun φ => (hU' _).2 ⟨_, w312325 e c φ _ _ ▸ this φ⟩)⟩, rfl⟩
  obtain ⟨μ, p, rfl⟩ := s' (w228282.w529582 𝔩 h.1)
  refine ⟨U, u, ⟨μ, p⟩, s'.antisymm ?_⟩
  obtain ⟨t1, t2⟩ := top e a w384715 pt p.1
  obtain ⟨-, mt, w962180, nz, -, un⟩ := (a.l.w556812 _ _).2.2 _ h.1
  obtain ⟨-, u1, w780697, -⟩ := un ⊥ (by rintro _ rfl; exact isSymm_zero)
  have w211120 := fun 𝔩 h => (a.l.w077218 (g + g') (r + 0) 𝔩 (v458770 e τ μ) h).2.2.2.1
  have ce : ∀ A ∈ v074802 e c w421852, ∀ Z ∈ v074802 e c w200059, ⁅A, Z⁆ = 0 := fun A p Z q => by
    obtain ⟨x, -, w, rfl⟩ := (w135869 e c _).1 p
    obtain ⟨_, rfl, v, rfl⟩ := (w135869 e c _).1 q
    rw [w612451, mulVec_zero]; exact map_zero _
  have w617143 := (nz _ (v477196 e c w200059 a)).2 ((mt _ t1.2.2).trans fun A p =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun Z q => ce A p Z q ▸ zero_mem _)
  have w020316 := ((w211120 _ w617143 _ u1).2.2.2.1.1 fun T t => by
    obtain ⟨ν, q, rfl⟩ := t2.le (w228282.w208748 (show v074802 e c w200059 ≤ v074802 e c w421852 from fun _ ⟨p, _, k⟩ => ⟨p, ⟨trivial, trivial⟩, k⟩) _ t)
    have := t.2
    rw [(w449027 e a w384715 q).2, (w449027 e a w384715 p.1).2, ← map_sub, Prod.mk_sub_mk, w050084, ← smul_sub, Submodule.smul_mem_iff _ (by simp),
      w534748.w401648] at this
    rw [sub_eq_zero.1 (w967535 this)]
    exact w228282.w529582 _ h.1).trans ((w228282.w177861 inf_le_right _).trans w780697.le)
  obtain ⟨w223984, y2⟩ := (w211120 _ (w211120 _ (w962180 _ h).1 _ (w962180 _ t1).1).1 _ w617143).2.2.2.2 fun Z q => (LieSubalgebra.mem_normalizer_iff _ _).2 fun A p => by
    rw [← lie_skew, ce A p.2 Z q, neg_zero]; exact zero_mem _
  rw [finrank_bot] at w020316
  rw [← (w373349 e u a w384715 pt p).2]
  refine (w228282.w208748 (fun A k => ?_) _).trans ((w211120 _ w223984 _ (w962180 _ h).1).2.2.2.1.2
    (le_trans (by omega) (w228282.w177861 (le_inf le_sup_left inf_le_left) _)))
  obtain ⟨x, k', w, rfl⟩ := (w135869 e c u).1 k
  obtain ⟨v, k⟩ := (hU' x).1 k'
  rw [show (x, w) = (x, v) + (0, w - v) by simp, map_add]
  exact add_mem ((le_sup_left : _ ≤ _ ⊔ v074802 e c w200059) ⟨k, _, ⟨trivial, trivial⟩, rfl⟩)
    ((le_sup_right : _ ≤ (𝔩 ⊓ v074802 e c w421852) ⊔ _) ⟨(0, _), ⟨rfl, trivial⟩, rfl⟩)
end w837530.w801339
