import P.M30206

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w675311
open Matrix Complex w581521 w581521.L w175273.S
open w810138 (w613553 w238469 v460876 w040329 v886128 w467740)
open w228282 (v602622 w601501 w683382 v453658 w694113 w772616 w599178 v918804 v708981 w419489 v879467)
variable {n g r : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)

theorem w738304 {R : Type} [Field R] [CharZero R] (γ : w473129 n) : w246276 R (w430843 γ) = γ.1.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w002485 (γ : w473129 n) : w430843 γ * w430843 γ⁻¹ = 1 ∧ w430843 γ⁻¹ * w430843 γ = 1 := w619373 γ
theorem w119666 {G : ℕ} (β β' : w467740 G) : v886128 (β * β').1 = v886128 β.1 * v886128 β'.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w241829 {G : ℕ} : v886128 (1 : w467740 G).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w798973 {G : ℕ} (β : w467740 G) : v886128 β.1 * v886128 β⁻¹.1 = 1 ∧ v886128 β⁻¹.1 * v886128 β.1 = 1 := by
  rw [← w119666, ← w119666, mul_inv_cancel, inv_mul_cancel, w241829, and_self]
theorem w125084 {L : w148367 n} {G : w427199 n ℚ} : w954675 L G ↔ w954675 L (w246276 ℝ G) :=
  ⟨fun h x => w577332 fun φ => by rw [w222755, w565251, S.w194913, S.w194913, w783970, h], fun h x => w181408 (R := ℝ) (by
    rw [w675402, w675402, show w246276 ℝ (ad L ℚ x) = _ from w600122 (Rat.castHom ℝ) x, show w246276 ℝ (ad L ℚ _) = _ from w600122 (Rat.castHom ℝ) _, h,
      show (Rat.castHom ℝ ∘ x) = v508012 ℝ x from rfl, w358567]; rfl)⟩
theorem w960052 {E : w063846} {δ : w473129 E.n} (h : w581521.w323984 E.L E.y₀ δ) : w954675 E.L (w430843 δ) := w787498 h
theorem w806485 {R : Type} [Field R] [CharZero R] {s : w295602 n R} (h : s ∈ G D R 2) (φ : R →ₗ[ℚ] ℚ) : φ ∘ s ∈ G D ℚ 2 := by
  rw [← (w730162 h).2.2, ← w304791, w783970]; exact w066881 _
theorem w124797 {R a : Type} [Field R] [CharZero R] {x y : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = φ ∘ y) : x = y :=
  sub_eq_zero.1 (w967535 fun φ => funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem w079735 {x : B.P r} : (μ ∈ v202846 D μ₀ ∧ x = e.σ μ) ↔
    x ∈ B.X r ∧ v337716 x.2 = w246276 ℂ e.α *ᵥ (I • μ) ∧ w228282.w779923 x.1 = ex ℂ e.ρ ((2 * I) • μ) := by
  rw [e.pt, mulVec_smul, map_smul]; rfl
theorem w023841 (m : μ ∈ v202846 D μ₀) : e.σ μ ∈ B.X r ∧ v337716 (e.σ μ).2 = w246276 ℂ e.α *ᵥ (I • μ) ∧ w228282.w779923 (e.σ μ).1 = ex ℂ e.ρ ((2 * I) • μ) :=
  (w079735 e).1 ⟨m, rfl⟩
theorem w886067 (m : μ ∈ v202846 D μ₀) (m' : μ' ∈ v202846 D μ₀) (h : e.σ μ = e.σ μ') : μ = μ' := by
  obtain ⟨-, p, q⟩ := w023841 e m
  obtain ⟨-, p', q'⟩ := w023841 e m'
  rw [h, p', mulVec_smul, mulVec_smul] at p
  rw [h, q', map_smul, map_smul] at q
  refine w124797 fun φ => inj e ?_ ?_
  · rw [← w229286, ← w229286, smul_right_injective _ (by simp) q]
  · rw [← w783970, ← w783970, smul_right_injective _ I_ne_zero p]
theorem w600655 : w228282.v015092 (w228282.v482476 g 𝔲) = (w228282.w534672 ℂ (D.u : Set (w295602 n ℚ))).map (ex ℂ e.ρ) := by
  rw [w228282.w534672, Submodule.map_span, Set.image_image, w228282.v015092, show (w228282.v482476 g 𝔲 : Set _) = e.ρ '' D.u from
    Set.ext fun A => (e.w419095.2 A).trans (by simp [eq_comm]), Set.image_image]
  refine congrArg _ (Set.image_congr fun x _ => w577332 fun φ => ?_)
  rw [w229286, ← one_smul ℂ (w228282.toC _), show w228282.toC (e.ρ x) = w246276 ℂ _ from rfl, w000817, ← map_smul]
  exact congrArg _ (funext fun i => by simpa [mul_comm] using (φ.map_smul (x i) 1).symm)
theorem w205928 {s} (h : s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact w498036 (Rat.castHom ℂ) (D.low m)) h
theorem v150566 {s} (h : s ∈ G D ℂ 2) : w246276 ℂ e.α *ᵥ s = 0 := w967535 fun φ => by rw [w783970, w550448 e (w806485 h φ)]
def w917840 (μ : w295602 n ℂ) : w295602 n ℝ := fun i => (2 * I * μ i).re
theorem w639108 (m : μ ∈ v202846 D μ₀) : w246276 ℝ e.α *ᵥ w917840 μ = (2 : ℝ) • (e.σ μ).2 := w124797 fun φ => by
  have := w783970 (φ ∘ₗ reLm.restrictScalars ℚ) e.α ((2 * I) • μ)
  rw [w783970]
  refine this.symm.trans ?_
  rw [mul_smul, mulVec_smul, ← (w023841 e m).2.1]
  exact funext fun i => by simp [v337716]

def v667774 (β : v460876 (g + r) ℚ) (δ : w427199 B.D.n ℚ) (γ : w427199 n ℚ) : Prop := e.α * γ = δ * e.α ∧ ∀ x, e.ρ (γ *ᵥ x) * β = β * e.ρ x
theorem w839619 : v667774 e 1 1 1 := ⟨by simp, by simp⟩
section
variable {e} {β β' : v460876 (g + r) ℚ} {δ δ' : w427199 B.D.n ℚ} {γ γ' : w427199 n ℚ}
theorem v667774.v122109 (h : v667774 e 1 1 γ) : γ = 1 := w231635 fun v => inj e (by simpa using h.2 v) (by rw [mulVec_mulVec, h.1]; simp)
variable (h : v667774 e β δ γ)
include h
theorem v667774.v599770 (x : w295602 n ℚ) : e.α *ᵥ γ *ᵥ x = δ *ᵥ e.α *ᵥ x := by rw [mulVec_mulVec, h.1, mulVec_mulVec]
theorem v667774.mul (h' : v667774 e β' δ' γ') : v667774 e (β * β') (δ * δ') (γ * γ') :=
  ⟨by rw [← Matrix.mul_assoc, h.1, Matrix.mul_assoc, h'.1, Matrix.mul_assoc],
    fun x => by rw [← mulVec_mulVec, ← mul_assoc, h.2, mul_assoc, h'.2, mul_assoc]⟩
theorem v667774.v308409 (i : β' * β = 1) (j : δ' * δ = 1) (k : γ * γ' = 1) : v667774 e β' δ' γ' := by
  refine ⟨by rw [← Matrix.one_mul e.α, ← j, Matrix.mul_assoc δ', ← h.1, Matrix.mul_assoc, Matrix.mul_assoc, k, h.1, ← Matrix.mul_assoc δ' δ, j]; simp,
    fun x => ?_⟩
  have := h.2 (γ' *ᵥ x)
  rw [mulVec_mulVec, k, one_mulVec] at this
  rw [← one_mul (_ * β'), ← i, mul_assoc, ← mul_assoc β, ← this, mul_assoc, mul_eq_one_comm.1 i, mul_one]
theorem v667774.ext (i : β * β' = 1) {x y} (p : e.ρ y * β = β * e.ρ x) (q : e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : γ *ᵥ x = y :=
  inj e (by rw [← mul_one (e.ρ _), ← i, ← mul_assoc, h.2, ← p, mul_assoc, i, mul_one]) (by rw [h.v599770, q])
theorem v667774.v080706 (i : β * β' = 1) (j : w954675 B.D.L δ) : w954675 D.L γ := fun x => w231635 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h.ext i ?_ (by rw [w262166, w262166, h.v599770, h.v599770, j.w059037])
  simp only [(e.w059037 _).2.2, sub_mul, mul_sub, mul_assoc, h.2]
  simp only [← mul_assoc, h.2]
end
variable (a : w481439)
include a
theorem w391106 {γ₀ : v460876 g ℚ} (s : γ₀ ∈ symplecticGroup (Fin g) ℚ) (b : w772616 g r ℚ) (c t) {A} (v S) (h : w238469 A) :
    v453658 γ₀ b c * v602622 t A v S = v602622 t (γ₀ * A * γ₀⁻¹) (γ₀ * v - γ₀ * A * γ₀⁻¹ * b + t • b)
      (S + w601501 b (γ₀ * v) - (2 : ℚ)⁻¹ • w601501 b (γ₀ * A * γ₀⁻¹ * b) + (2 * t) • c) * v453658 γ₀ b c :=
  (((a.l.w051665 g r).1 ℚ).2.2 γ₀ s b c).2.2 t A v S h
section
variable {e} {β : w467740 (g + r)} {δ : w473129 B.D.n} (p : w419489 β) (q : w581521.w323984 B.D.L B.D.y₀ δ)
include p
theorem w379555 {T} (m : T ∈ w228282.w982834 g r) : w810138.v089970 β.1 T ∈ w228282.w982834 g r ∧ w228282.w779923 (w810138.v089970 β.1 T) * w246276 ℂ (v886128 β.1) = w246276 ℂ (v886128 β.1) * w228282.w779923 T := by
  obtain ⟨u, v, -⟩ := (a.l.w751528 g r T m).2.2.2 _ ((a.l.w051665 g r).2.2.1 β p).1
  rw [(a.G.f.w586532 _).1, v, mul_assoc, show (w228282.toC _)⁻¹ * w246276 ℂ (v886128 β.1) = 1 from nonsing_inv_mul _
    (isUnit_det_of_right_inverse (B := w246276 ℂ (v886128 β⁻¹.1)) ((w675402 _ _).symm.trans (by rw [(w798973 β).1, w568596]))), mul_one]
  exact ⟨u, rfl⟩
include q
theorem v667774.w754151 {γ} (h : v667774 e (v886128 β.1) (w430843 δ) γ) (m : μ ∈ v202846 D μ₀) :
    w246276 ℂ γ *ᵥ μ ∈ v202846 D μ₀ ∧ (w810138.v089970 β.1 (e.σ μ).1, v089970 δ (e.σ μ).2) = e.σ (w246276 ℂ γ *ᵥ μ) := by
  obtain ⟨x, u, v⟩ := w023841 e m
  obtain ⟨y, z⟩ := w379555 a p x.1
  refine (w079735 e).2 ⟨⟨y, q.2.subset ⟨_, x.2, rfl⟩⟩, ?_, ?_⟩
  · rw [← mulVec_smul, mulVec_mulVec, ← w675402, h.1, w675402, ← mulVec_mulVec, ← u, v089970, w801708, ← w738304, ← w310194 ofRealHom]; rfl
  · rw [← mul_one (w228282.w779923 _), ← mul_one (ex _ _ _), ← w568596, ← (w798973 β).1, w675402, ← mul_assoc, ← mul_assoc, z, v, ← mulVec_smul]
    exact congrArg (· * _) (w577332 fun φ => by rw [w222755, w565251, w229286, w229286, w783970, h.2])
theorem v667774.v905798 {γ : w473129 n} (h : v667774 e (v886128 β.1) (w430843 δ) (w430843 γ)) (p' : w419489 β⁻¹) (q' : w581521.w323984 B.D.L B.D.y₀ δ⁻¹) :
    w323984 D μ₀ (γ.1.map Int.cast) := by
  rw [← w738304]
  refine ⟨(isUnit_det_of_right_inverse (B := w246276 ℝ (w430843 γ⁻¹)) (by rw [← w675402, (w002485 γ).1, w568596])).ne_zero,
    w125084.1 (h.v080706 (w798973 β).1 (w960052 q)), fun s m => w124797 fun φ => ?_, ?_⟩
  · obtain ⟨γ₀, u, b, c, -, v⟩ := (((a.l.w051665 g r).1 ℚ).1 _).1 ((a.l.w051665 g r).2.2.1 β p).1
    have m := w806485 m φ
    rw [w783970]
    refine h.ext (w798973 β).1 ?_ (by rw [w550448 e m, mulVec_zero])
    rw [v113116 e a m, v, w391106 a u _ _ _ _ _ (by simp [w238469])]; simp [w601501]
  · rw [show (w246276 ℝ (w430843 γ)).map ofReal = _ from w310194 ofRealHom _]
    refine Set.Subset.antisymm (by rintro _ ⟨μ, m, rfl⟩; exact (h.w754151 a p q m).1) fun μ m =>
      ⟨_, ((h.v308409 (w798973 β).2 (w002485 δ).2 (w002485 γ).1).w754151 a p' q' m).1, ?_⟩
    simp only [mulVec_mulVec, ← w675402, (w002485 γ).1, w568596, one_mulVec]
end
variable (m : μ ∈ v202846 D μ₀)
include m
theorem w434277 (φ : ℂ →ₗ[ℚ] ℚ) : e.ρ (φ ∘ ((2 * I) • μ)) =
    v602622 (φ I) ((v708981 (w040329 (v918804 (e.σ μ).1))).map φ) (w165243 e (φ ∘ ((2 * I) • μ))) (w603763 e (φ ∘ ((2 * I) • μ))) := by
  obtain ⟨x, -, v⟩ := w023841 e m
  obtain ⟨t, h⟩ := (w479829 e a (φ ∘ ((2 * I) • μ))).1
  have k := w229286 e.ρ φ ((2 * I) • μ)
  rw [← v, (a.l.w751528 g r _ x.1).2.2.1] at k
  refine h.trans (((a.l.w057649 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨(Nat.eq_zero_or_pos r).imp_right fun o => ?_, ?_, rfl, rfl⟩)
  · have := congrFun (congrFun (k.trans h) (w694113 g r (.inr (.inr ⟨0, o⟩)))) (w694113 g r (.inr (.inr ⟨0, o⟩)))
    rwa [map_apply, w728839, w728839, eq_comm] at this
  · exact (congrArg w228282.w769232 k).symm.trans (congrArg (Matrix.map · φ) ((a.l.w057649 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
theorem w137435 (φ : ℝ →ₗ[ℚ] ℚ) : (w040329 (v918804 (e.σ μ).1)).map φ = v180813 e (φ ∘ w917840 μ) :=
  .trans (Matrix.ext fun _ _ => rfl) (v975481 e a (w434277 e a m (φ ∘ₗ reLm.restrictScalars ℚ))).1.symm
omit m in
theorem w268028 : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ v202846 D μ₀, ∀ x, x = φ ∘ ((2 * I) • μ) → e.ρ x = v602622 1 0 (w165243 e x) (w603763 e x) ∧ v132881 D ℚ *ᵥ x = -D.w := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  replace h : φ 1 = 1 := by simpa using LinearMap.congr_fun h 1
  refine ⟨φ ∘ₗ imLm.restrictScalars ℚ, fun μ m x hx => ?_⟩
  have k := w434277 e a m (φ ∘ₗ imLm.restrictScalars ℚ)
  rw [← hx, show (v708981 _).map (φ ∘ₗ imLm.restrictScalars ℚ) = 0 from Matrix.ext fun _ _ => φ.map_zero, show (φ ∘ₗ imLm.restrictScalars ℚ) I = 1 from h] at k
  refine ⟨k, inj e ?_ ?_⟩
  · rw [show v132881 D ℚ *ᵥ x = x + (-1 : ℚ) • w047994 D ℚ *ᵥ x + (-1 : ℚ) • w260135 D ℚ *ᵥ x by linear_combination (norm := module) v989340 (D := D) x]
    simp only [map_add, map_smul, map_neg, e.inj.2.2.1, neg_neg]
    rw [k, v321794 e a (v881710 x), v113116 e a (w066881 x), (w462872 e a x).2.1, (w462872 e a x).2.2]
    simp only [((a.l.w057649 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp [w228282.v599993]
  · rw [w121116, mulVec_neg, w661122, hx, ← w783970, mul_smul, mulVec_smul, ← (w023841 e m).2.1]
    exact funext fun i => by simp [v337716]
include e in
theorem w198504 (h₀ : μ₀ ∈ w715738 D) {s} (h : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, w605519, w454538 (w137494 h₀) μ h]
  by_cases o : r = 0
  · subst o
    rw [show s = 0 from w967535 fun φ => inj e (by
      rw [v113116 e a (w806485 h φ), v113116 e a (G D ℚ 2).zero_mem, Subsingleton.elim (w603763 e _) (w603763 e 0)]) (by rw [w550448 e (w806485 h φ), mulVec_zero])]
    simp
  · have : w731930 D ℂ ((2 * I) • μ) + I = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_add, ← (((a.l.w057649 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((v489398 e a h₀ _).symm.trans (w434277 e a m φ))).1.resolve_left o, w731930, w759810]
      exact add_neg_cancel _
    rw [w731930, smul_dotProduct, ← w731930, smul_eq_mul] at this
    rw [show 2 * w731930 D ℂ μ = -1 from mul_left_cancel₀ I_ne_zero (by linear_combination this)]
    simp
end w175273.w675311
