import P.M43661

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix Complex w581521 w581521.L w175273.S w175273.L w175273.w733156 w892357
open w228282 (v602622 w769232 toC w155687 low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w171979 : Prop := w625077 fun _ D μ₀ g _ _ 𝔲 e => ∀ U : w508236 _, ∀ μ₁ ∈ v202846 D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → D.u ≤ U →
  (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ v508012 ℂ x ∈ w228282.w534672 ℂ (U : Set (w295602 _ ℚ))) → ∃ l, w496948 l (e.σ μ₁) ∧ w228282.v482476 g 𝔲 ≤ l.1 ∧
    v460018 l (e.σ μ₁) = e.σ '' {μ ∈ v202846 D μ₀ | μ - μ₁ ∈ w228282.w534672 ℂ (U : Set (w295602 _ ℚ))}

namespace w689164
variable {n g r : ℕ} {D : w194980 n} {μ₀ μ ν : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
  {P : Matrix (Fin B.w878712.n) (Fin n) ℚ} {U : w508236 n}

def Z : w508236 n where
  carrier := {x | ∀ j, e.ρ x *ᵥ low ℚ g j = 0}
  add_mem' p q j := by rw [map_add, add_mulVec, p j, q j, add_zero]
  zero_mem' j := by rw [map_zero, zero_mulVec]
  smul_mem' c x p j := by rw [map_smul, smul_mulVec, p j, smul_zero]

theorem w387871 (x y : w295602 n ℚ) : ad D.L ℚ x *ᵥ y ∈ Z e := fun j => by
  obtain ⟨-, c, p⟩ := (e.w059037 x).1
  obtain ⟨-, c', q⟩ := (e.w059037 y).1
  rw [(e.w059037 x).2.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, p, q, mulVec_smul, mulVec_smul, p, q, smul_comm, sub_self]

theorem w729034 : D.u ≤ Z e := fun s h => by
  have := w387871 e D.w s
  rw [show ad D.L ℚ D.w *ᵥ s = ((2 : ℕ) : ℚ) • s from D.low h] at this
  exact ((Z e).smul_mem_iff (by norm_num)).1 this

theorem w918351 (φ : ℂ →ₗ[ℚ] ℚ) (μ : w295602 n ℂ) (x : w295602 n ℚ) : φ ∘ (ad D.L ℂ μ *ᵥ v508012 ℂ x) = ad D.L ℚ (φ ∘ μ) *ᵥ x := by
  rw [← S.w194913]
  exact funext fun i => w759810 φ _ x

variable (a : w481439)
include a
theorem w222702 (m : μ ∈ v202846 D μ₀) (m' : ν ∈ v202846 D μ₀) : μ - ν ∈ v015092 (Z e) := w101330.2 fun φ j => by
  have k : ∀ μ ∈ v202846 D μ₀, (2 * I) • w040329 e.ρ μ *ᵥ low ℂ g j = -I • low ℂ g j := fun μ m => by
    obtain ⟨k, -, w475049⟩ := (e.pt μ _).1 ⟨m, rfl⟩
    rw [← smul_mulVec, show (2 * I) • w040329 e.ρ μ = _ from w475049.symm]
    exact (((a.l.w751528 g r _ k.1).2.1 _).2 rfl).2.2 j
  have h : w040329 e.ρ (μ - ν) *ᵥ low ℂ g j = 0 := by
    rw [map_sub, sub_mulVec, smul_right_injective _ (show 2 * I ≠ 0 by simp) ((k μ m).trans (k ν m').symm), sub_self]
  rw [← w315064]
  funext i
  have := congrArg φ (congrFun h i)
  simpa [low] using this

theorem split (m : μ ∈ v202846 D μ₀) (s : ∀ x ∈ U, ad D.L ℂ μ *ᵥ v508012 ℂ x ∈ v015092 U) {d} (h : d ∈ U) (z : d ∈ Z e)
    (k : w769232 (e.ρ d) = 0) : ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  let N : w508236 n :=
    { carrier := {w | ∀ x ∈ U, ad D.L ℚ w *ᵥ x ∈ U}
      add_mem' := fun p q x u => by rw [w512220, add_mulVec]; exact add_mem (p x u) (q x u)
      zero_mem' := fun x u => by rw [w611040, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c w p x u => by rw [w758509, smul_mulVec]; exact U.smul_mem c (p x u) }
  obtain ⟨w, w247127, w187560, v₀, S₀, w850106⟩ := w100141 e a (U := N) ⟨m, (w101330 (U := N)).2 fun φ x u => w918351 φ μ x ▸ w101330.1 (s x u) φ⟩
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.w057649 g r).2.1 ℚ (e.ρ d) 0).1 ⟨(e.w059037 d).1.1, fun j => by rw [z j, neg_zero, zero_smul]⟩
  obtain rfl : b = 0 := (w913491 a 0 b v S).symm.trans (q ▸ k)
  have M := (a.l.w057649 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = v602622 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = v602622 0 0 (v + t • v) (S + t • (w228282.w601501 v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (w247127 x u)), by simp only [mulVec_add, mulVec_smul, w341922, w187560, w611040]; simp, by
      rw [map_add, map_smul, (e.w059037 w).2.2, q, w850106, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [w810138.w238469]) (by simp [w810138.w238469]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, w838305, w862646⟩ := st (-1) _ h v S q
  obtain ⟨y, w223984, y2, w501625⟩ := st (-2⁻¹) x x1 _ _ w862646
  refine ⟨y, w223984, w501625.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), y2.trans w838305⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show w228282.w601501 v₀ 0 = 0 by simp [w228282.w601501], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]

omit a in
theorem w706437 {m : ℕ} (x y : w295602 m ℝ) : v337716 (x - y) = v337716 x - v337716 y := funext fun i => ofReal_sub _ _

theorem w285475 (p : ∀ x, B.ρ (P *ᵥ x) = w769232 (e.ρ x)) (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ v202846 D μ₀)
    (t : ∀ x ∈ U, ad D.L ℂ μ *ᵥ v508012 ℂ x ∈ v015092 U) (z : U ≤ Z e) :
    w496948 (e.w573261 U) (e.σ μ) ∧ v460018 (e.w573261 U) (e.σ μ) = e.σ '' {ν ∈ v202846 D μ₀ | ν - μ ∈ v015092 U} := by
  obtain ⟨k, w456038, w475049⟩ := w313175 e a p m
  have h1 : ∀ ν ∈ v015092 U, w040329 e.ρ ν ∈ w228282.v015092 (e.w573261 U).1 := fun ν u =>
    (w228282.w129794.w094216 (U := (e.w573261 U).1.toSubmodule)).2 fun φ => by
      rw [w315064]; exact (w836961 e s).2 ⟨_, w101330.1 u φ, rfl⟩
  have h2 : ∀ ν ∈ v015092 U, w246276 ℂ (H e P) *ᵥ ν ∈ v015092 (e.w573261 U).2 := fun ν u => w101330.2 fun φ => by
    rw [w783970]; exact (w762706 e p).ge ⟨_, w101330.1 u φ, rfl⟩
  have h3 : ∀ {x : B.P r}, x ∈ B.X r → B.v687841 x ∈ B.E.X := fun k => (B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  refine ⟨⟨⟨k.1, fun A h => let ⟨x, _, k⟩ := (w836961 e s).1 h; k ▸ (e.w059037 x).1, fun A h => ?_⟩, h3 k, ?_, fun x h => ?_⟩,
    Set.ext fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, u, rfl⟩ := (w836961 e s).1 h
    rw [w456038, smul_mul_assoc, mul_smul_comm, ← smul_sub, show toC (e.ρ x) = _ from (w317487 _ x).symm, ← w110904]
    exact Submodule.smul_mem _ _ (h1 _ (t x u))
  · rw [w762706 e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, w406139 e a p]⟩
  · obtain ⟨x, u, rfl⟩ := (w762706 e p).le h
    rw [← LT.A.w021289, w801708, ← w108612, w475049, w758509, smul_mulVec, show v337716 (w729349 ((H e P).mulVecLin x)) = w246276 ℂ (H e P) *ᵥ v508012 ℂ x from
      (funext fun i => ofReal_ratCast _).trans (w358567 _ x).symm, ← w812348 e a p]
    exact Submodule.smul_mem _ _ (h2 _ (t x u))
  · obtain ⟨u, u1, w780697⟩ := (Submodule.span_le (p := (v015092 U).map (w040329 e.ρ))).2 (by
      rintro _ ⟨A, k, rfl⟩
      obtain ⟨x, u, rfl⟩ := (w836961 e s).1 k
      exact ⟨_, w320738 u, w317487 _ x⟩) ((w228282.v015092 _).smul_mem (2 * I)⁻¹ h.1.2)
    obtain ⟨y, w223984, y2⟩ := w210872 _ (w762706 e p ▸ (v015092 _).smul_mem I⁻¹ (LT.A.w021289.2 h.2.2))
    rw [eq_inv_smul_iff₀ (by simp), eq_comm] at w780697 y2
    rw [sub_eq_iff_eq_add, w456038, ← smul_add, ← map_add] at w780697
    rw [w706437, sub_eq_iff_eq_add, w475049, ← smul_add, mulVecLin_apply, ← mulVec_add] at y2
    replace y2 := (w945494 e).1 y2
    obtain ⟨c, ⟨c1, c2⟩, w915672⟩ := w121806 (U := U ⊓ LinearMap.ker P.mulVecLin)
      (V := ((v015092 U ⊓ LinearMap.ker (w040329 e.ρ)).map (w246276 ℂ e.α).mulVecLin).comap (w246276 ℂ e.α).mulVecLin)
      (fun d u => let ⟨d', b, c, q⟩ := split e a m t u.1 (z u.1) (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
        ⟨_, ⟨w320738 b, (w317487 _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (w358567 _ d').trans (q ▸ (w358567 _ d).symm)⟩)
      (w101330.2 fun φ => ⟨w101330.1 (sub_mem u1 w223984) φ, (w783970 φ P _).symm.trans (by
        rw [← add_sub_add_right_eq_sub u y μ, mulVec_sub,
          smul_right_injective _ I_ne_zero ((v288430 e a p h.1.1 w780697).symm.trans y2.1), sub_self]
        exact funext fun _ => φ.map_zero)⟩)
    have := (e.pt (u + μ - c) x).2 ⟨⟨h.1.1, ((B.w938532.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = w246276 ℂ e.α *ᵥ _ by
      rw [mulVec_sub, show w246276 ℂ e.α *ᵥ c = w246276 ℂ e.α *ᵥ _ from w915672, ← mulVec_sub]; congr 1; abel)),
      w780697.trans (congrArg _ (show _ = w040329 e.ρ _ by rw [map_sub, show w040329 e.ρ c = 0 from c2, sub_zero]))⟩
    exact ⟨_, ⟨this.1, by rw [show u + μ - c - μ = u - c by abel]; exact sub_mem u1 c1⟩, this.2.symm⟩
  · rintro ⟨ν, ⟨m', u⟩, rfl⟩
    obtain ⟨j, w630743, w367541⟩ := w313175 e a p m'
    refine ⟨⟨j.1, ?_⟩, h3 j, ?_⟩
    · rw [w630743, w456038, ← smul_sub, ← map_sub]
      exact Submodule.smul_mem _ _ (h1 _ u)
    · rw [← LT.A.w021289, w706437, w367541, w475049, ← smul_sub, ← mulVec_sub]
      exact Submodule.smul_mem _ _ (h2 _ u)

theorem w594291 : w171979 := fun n D μ₀ _ g r B 𝔲 e U μ m s u t => by
  obtain ⟨P, p⟩ := w048372 e a
  have s' : ∀ x ∈ U ⊓ Z e, ∀ y ∈ U ⊓ Z e, ad D.L ℚ x *ᵥ y ∈ U ⊓ Z e := fun x b y c => ⟨s x b.1 y c.1, w387871 e x y⟩
  obtain ⟨h1, h2⟩ := w285475 e a p s' m (fun x b => w101330.2 fun φ =>
    ⟨(w101330 (U := U)).1 (t x b.1) φ, by rw [w918351]; exact w387871 e _ x⟩) inf_le_right
  refine ⟨_, h1, fun A h => ?_, h2.trans (congrArg _ (Set.ext fun ν => and_congr_right fun m' =>
    ⟨fun h => (w101330 (U := U)).2 fun φ => (w101330.1 h φ).1,
      fun h => w101330.2 fun φ => ⟨(w101330 (U := U)).1 h φ, w101330.1 (w222702 e a m' m) φ⟩⟩))⟩
  obtain ⟨x, b, rfl⟩ := (e.w419095.2 A).1 h
  exact (w836961 e s').2 ⟨x, ⟨u b, w729034 e b⟩, rfl⟩
end w689164
end w175273
