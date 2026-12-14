import P.M24634

set_option autoImplicit false
noncomputable section
namespace w174642.w018707
open Matrix Complex v805736 Finset w174642.B w174642.w990842 w174642.w644558
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w814766 w496948 v460018 w217070)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

theorem w252017 {G ι : Type} [Group G] [Finite ι] (Λ : Subgroup G) (κ : G → ι) (h : ∀ a b, κ a = κ b → a⁻¹ * b ∈ Λ) :
    Λ.FiniteIndex := by
  have : Finite (G ⧸ Λ) := Finite.of_injective (fun q => κ q.out) fun p q e => by
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem w004446 {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = D * q i := by
  have := Fintype.ofFinite ι
  choose k hk using fun p => dvd_prod_of_mem (fun p => (q p).den) (mem_univ p)
  refine ⟨_, fun i => k i * (q i).num, prod_pos fun p (_ : p ∈ univ) => (q p).den_pos, fun i => ?_⟩
  rw [hk i, Int.cast_mul, ← Rat.mul_den_eq_num]
  push_cast
  ring

section
variable (R : Type) [CommRing R]
def w622489 : w467740 g →* v460876 g R := (Int.castRingHom R).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)
def w391106 (δ : w467740 g) : v460876 g R →ₗ[R] v460876 g R := .mulRight R (w622489 R δ⁻¹) ∘ₗ .mulLeft R (w622489 R δ)
variable {R}
theorem w598714 (δ : w467740 g) : w622489 R δ⁻¹ * w622489 R δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem w144626 (δ : w467740 g) : w622489 R δ * w622489 R δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem w170962 (δ : w467740 g) (Y : v460876 g R) : w391106 R δ Y = w622489 R δ * Y * w622489 R δ⁻¹ := rfl
theorem w822997 (Y : v460876 g R) : w391106 R 1 Y = Y := by rw [w170962, inv_one, map_one, one_mul, mul_one]
theorem w554814 (a b : w467740 g) (Y : v460876 g R) : w391106 R (a * b) Y = w391106 R a (w391106 R b Y) := by
  simp only [w170962, _root_.mul_inv_rev, map_mul, mul_assoc]
theorem w261230 (a : w467740 g) (Y : v460876 g R) : w391106 R a⁻¹ (w391106 R a Y) = Y ∧ w391106 R a (w391106 R a⁻¹ Y) = Y :=
  ⟨by rw [← w554814, inv_mul_cancel, w822997], by rw [← w554814, mul_inv_cancel, w822997]⟩
theorem w283938 (δ : w467740 g) (Y Z : v460876 g R) : w391106 R δ (Y * Z) = w391106 R δ Y * w391106 R δ Z := by
  simp only [w170962, mul_assoc]
  rw [← mul_assoc (w622489 R δ⁻¹), w598714, one_mul]
end

theorem w826212 (δ : w467740 g) : toR (w622489 ℚ δ) = w622489 ℝ δ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w150506 (δ : w467740 g) (A : v460876 g ℚ) : toR (w391106 ℚ δ A) = w391106 ℝ δ (toR A) := by
  have t : ∀ A B : v460876 g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [w170962, t, t, w826212, w826212, w170962]
theorem w787573 (w079641 : v972529) (δ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) :
    v089970 δ.1 τ ∈ w499241 g ∧ w040329 (v089970 δ.1 τ) = w391106 ℝ δ (w040329 τ) := by
  obtain ⟨a, b, -⟩ := ((w079641 g).2.2.2 _ ((w079641 g).2.1 δ).1).2 τ h
  rw [(w079641 g).1, b, show toR (v886128 δ.1) = w622489 ℝ δ from w826212 δ, inv_eq_left_inv (w598714 δ)]
  exact ⟨a, rfl⟩

theorem nz {𝔥 : Lie g} {δ : w467740 g} (h : δ ∈ w070671 𝔥) : ∀ Y ∈ w398963 𝔥, w391106 ℝ δ Y ∈ w398963 𝔥 := by
  refine Subgroup.closure_induction (p := fun δ _ => ∀ Y ∈ w398963 𝔥, w391106 ℝ δ Y ∈ w398963 𝔥)
    (fun δ h Y y => (Submodule.span_le (p := (w398963 𝔥).comap (w391106 ℝ δ))).2 ?_ y) (fun Y y => by rwa [w822997])
    (fun a b _ _ ha hb Y y => by rw [w554814]; exact ha _ (hb _ y)) (fun a _ ha Y y => ?_) h
  · rintro _ ⟨A, a, rfl⟩
    obtain ⟨B, b, e⟩ := h A a
    refine Submodule.subset_span ⟨B, b, (Eq.trans ?_ (congrArg (· * w622489 ℝ δ⁻¹) e).symm)⟩
    change _ = _ * w622489 ℝ δ * w622489 ℝ δ⁻¹
    rw [mul_assoc, w144626, mul_one]
  · obtain ⟨Z, e⟩ := (LinearMap.injective_iff_surjective (f := (w391106 ℝ a).restrict ha)).1 (fun Z Z' e => Subtype.ext
      ((w261230 a Z.1).1.symm.trans ((congrArg (w391106 ℝ a⁻¹) (congrArg Subtype.val e)).trans (w261230 a Z'.1).1))) ⟨Y, y⟩
    rw [← show w391106 ℝ a Z.1 = Y from congrArg Subtype.val e, (w261230 a _).1]
    exact Z.2

variable (c : v748001 L J₀ g m)
def w287700 (δ : w467740 g) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x w, ∃ w', w391106 ℝ δ (w258383 ℝ c x + w982633 ℝ c w) = w258383 ℝ c (M *ᵥ x) + w982633 ℝ c w'

variable {c} (h₀ : J₀ ∈ w715738 L) {a b : w467740 g} {M M' : Matrix (Fin n) (Fin n) ℝ}
theorem w560915 : w287700 c 1 1 := fun x w => ⟨w, by rw [w822997, one_mulVec]⟩
theorem w173432 (h : w287700 c a M) (k : w287700 c b M') : w287700 c (a * b) (M * M') := fun x w => by
  obtain ⟨w', e⟩ := k x w
  rw [w554814, e, ← mulVec_mulVec]
  exact h _ _
include h₀
theorem w653044 (h : w287700 c a M) (k : w287700 c a M') : M = M' := w307637 fun _ x => congrArg _ <|
  let ⟨w, e⟩ := h x 0
  let ⟨w', e'⟩ := k x 0
  w845838 c h₀ (w384556 c w) (w384556 c w') (e.symm.trans e')
theorem w762691 (z : a ∈ w070671 c.v674267) (h : w287700 c a M) (i : M' * M = 1) : w287700 c a⁻¹ M' := fun x w => by
  obtain ⟨y, w', e⟩ := (w990276 c _).1 (nz (inv_mem z) _ ((w990276 c _).2 ⟨x, w, rfl⟩))
  obtain ⟨w'', e'⟩ := h y w'
  rw [← e, (w261230 a _).2] at e'
  exact ⟨w', by rw [e, w845838 c h₀ (w384556 c w) (w384556 c w'') e', mulVec_mulVec, i, one_mulVec]⟩
theorem w160395 (h : w287700 c a M) (x : Fin n → ℝ) : M * ad L ℝ x = ad L ℝ (M *ᵥ x) * M := w307637 fun _ y => congrArg _ (by
  obtain ⟨w, e⟩ := h x 0
  obtain ⟨w', e'⟩ := h y 0
  obtain ⟨w'', e''⟩ := h (ad L ℝ x *ᵥ y) 0
  rw [map_zero, add_zero, ← w139012 c x y 0 0, map_sub, w283938, w283938, e, e', w139012, mulVec_mulVec, mulVec_mulVec] at e''
  exact w845838 c h₀ (w384556 c w'') (fun _ => Commute.zero_left _) (e''.symm.trans (add_zero _).symm))
theorem w744817 (l1 : v804937) (w079641 : v972529) (p : w188430) (h : w287700 c a M) {τ : w300491 g} {x : Fin n → ℝ} (o : c.w878349 τ x) :
    c.w878349 (v089970 a.1 τ) (M *ᵥ x) := by
  obtain ⟨s, e⟩ := w787573 w079641 a o.1.1
  obtain ⟨w, e'⟩ := h ((2 : ℝ) • x) c.t
  rw [map_smul, ← w290572, ← o.2, ← e] at e'
  obtain ⟨y, -, o'⟩ := p g n m L J₀ c h₀ _ ((w266337 l1 s).2 ((w990276 c _).2 ⟨_, _, e'⟩))
  rw [o'.2, w290572, ← map_smul, mulVec_smul] at e'
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) (w845838 c h₀ (w384556 c _) (w384556 c w) e') ▸ o'
theorem w571598 (z : a ∈ w070671 c.v674267) (w : Fin m → ℝ) : ∃ w', w391106 ℝ a (w982633 ℝ c w) = w982633 ℝ c w' := by
  obtain ⟨y, w', e⟩ := (w990276 c _).1 (nz z _ ((w990276 c _).2 ⟨0, w, rfl⟩))
  rw [map_zero, zero_add] at e
  have : 0 = y := w845838 c h₀ (fun u => by
    obtain ⟨u', v, f⟩ := (w990276 c _).1 (nz (inv_mem z) _ ((w990276 c _).2 ⟨u, 0, rfl⟩))
    rw [map_zero, add_zero] at f
    rw [← (w261230 a (w258383 ℝ c u)).2, f]
    exact (w283938 _ _ _).symm.trans ((congrArg _ ((w384556 c w u').add_right (w689435 c w v)).eq).trans (w283938 _ _ _)))
    (w384556 c w') (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans e)
  exact ⟨w', by rw [e, ← this, map_zero, zero_add]⟩

variable (c) in
theorem w260223 (w166225 : w556393) : ∃ N : ℕ, 0 < N ∧ ∀ a ∈ w070671 c.v674267, w217070 N a.1 1 →
    ∃ X : Matrix (Fin n) (Fin n) ℤ, w287700 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨π, hπ⟩ := w653808 (R := ℚ) c h₀
  obtain ⟨D, k, w109557, hk⟩ := w004446 fun p : Fin n × w613553 g × w613553 g => c.ρ p.1 p.2.1 p.2.2
  obtain ⟨E, l, w465394, hl⟩ := w004446 fun p : Fin n × w613553 g × w613553 g => π (single p.2.1 p.2.2 1) p.1
  refine ⟨E * D, mul_pos w465394 w109557, fun a z h => ?_⟩
  choose V hV using h
  let q : v460876 g ℤ →+* v460876 g ℚ := (Int.castRingHom ℚ).mapMatrix
  have h1 : ∀ (W : v460876 g ℤ) i, ∃ s : ℤ, (s : ℚ) = E * π (q W) i := fun W i => ⟨∑ r, ∑ t, W r t * l (i, r, t), by
    rw [matrix_eq_sum_single (q W)]
    simp only [map_sum, Finset.sum_apply, mul_sum, Int.cast_sum, Int.cast_mul, hl]
    refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
    rw [show single r t (q W r t) = (W r t : ℚ) • single r t 1 by rw [smul_single, smul_eq_mul, mul_one]; rfl, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩
  choose s hs using h1
  have h2 : ∀ j, ∃ W, w391106 ℚ a (c.ρ j) = c.ρ j + (E : ℚ) • q W := fun j => by
    refine ⟨(of V * of (fun r t => k (j, r, t)) - of (fun r t => k (j, r, t)) * of V) * a⁻¹.1, ?_⟩
    have e1 : q (of fun r t => k (j, r, t)) = (D : ℚ) • c.ρ j := Matrix.ext fun r t => hk (j, r, t)
    have e2 : w622489 ℚ a = 1 + (E * D : ℚ) • q (of V) := by
      rw [← sub_eq_iff_eq_add', ← map_one q]
      refine (map_sub q a.1 1).symm.trans (Matrix.ext fun r t => (congrArg (Int.cast : ℤ → ℚ) (hV r t)).trans ?_)
      simp [q]
    have w694113 : w391106 ℚ a (c.ρ j) = c.ρ j + (w622489 ℚ a * c.ρ j - c.ρ j * w622489 ℚ a) * w622489 ℚ a⁻¹ := by
      rw [sub_mul, mul_assoc (c.ρ j), w144626, mul_one, add_sub_cancel, w170962]
    rw [w694113, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = w622489 ℚ a⁻¹ from rfl]
    generalize w622489 ℚ a⁻¹ = b
    rw [e2]
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have r : ∀ j, c.ρ j = w258383 ℚ c (Pi.single j 1) + w982633 ℚ c 0 := fun j => by
    rw [map_zero, add_zero, w258383, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (X : Fin n → ℤ) (w : Fin m → ℝ), w391106 ℝ a (toR (c.ρ j)) = w258383 ℝ c (fun i => X i) + w982633 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (w512826 c _).1 ((((w166225 g).2.2 c.v674267).2.1 (w391106 ℚ a (c.ρ j))).1 (by
      rw [w150506]
      exact nz z _ (Submodule.subset_span ⟨_, (w512826 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    obtain ⟨W, hW⟩ := h2 j
    have f := congrArg π (hW.symm.trans e)
    rw [hπ, map_add, map_smul, (congrArg π (r j)).trans (hπ _ _)] at f
    have : ∀ i, ∃ X : ℤ, (X : ℚ) = y i := fun i => ⟨Pi.single (M := fun _ => ℤ) j 1 i + s W i, by
      rw [← f, Int.cast_add, hs]
      simp [Pi.single_apply]⟩
    choose X hX using this
    refine ⟨X, fun i => w i, ?_⟩
    rw [← w150506, e, w083930, w030402, w922917]
    simp only [← hX, Rat.cast_intCast]
  choose X w hX using h3
  refine ⟨(of X)ᵀ, fun x v => ?_⟩
  obtain ⟨v', e⟩ := w571598 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : (of X)ᵀ.map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X j i : ℝ) := funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show w258383 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem w058066 (l1 : v804937) (w079641 : v972529) (p : w188430) (o : w242089) (z : a ∈ w070671 c.v674267) {γ : GL (Fin n) ℤ} (h : w287700 c a (w656176 ℝ γ)) :
    w323984 L J₀ γ := by
  have k : ∀ {a M}, w287700 c a M → ∀ x ∈ v202846 L J₀, M *ᵥ x ∈ v202846 L J₀ := fun h x d =>
    (o g n m L J₀ c h₀ x d).elim fun _ v => w309647 p h₀ (w744817 h₀ l1 w079641 p h v)
  refine ⟨fun x => Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_, Set.Subset.antisymm ?_ fun x d =>
    ⟨_, k (w762691 h₀ z h (w619373 γ).2) x d, ?_⟩⟩
  · have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.castRingHom ℝ) = ad L ℝ fun i => y i := fun y => by
      ext p q
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).trans (Eq.trans ?_ (Matrix.map_mul (f := Int.castRingHom ℝ)).symm)
    rw [mp, mp]
    refine (w160395 h₀ h _).trans (congrArg (ad L ℝ · * w656176 ℝ γ) (funext fun i => ?_))
    simp [mulVec, dotProduct]
  · rintro _ ⟨x, d, rfl⟩
    exact k h x d
  · change w656176 ℝ γ *ᵥ w656176 ℝ γ⁻¹ *ᵥ x = x
    rw [mulVec_mulVec, (w619373 γ).1, one_mulVec]

omit h₀
theorem w790521 (l1 : v804937) (w079641 : v972529) (w166225 : w556393) (p : w188430) (o : w242089) : w992987 := fun g n m L J₀ c h₀ Γ a ⟨_, T, hT, w511153⟩ ha => by
  obtain ⟨N, w314287, hN⟩ := w260223 c h₀ w166225
  let Λ : Subgroup (w070671 c.v674267) :=
    { carrier := {δ | ∃ γ ∈ Γ, w287700 c δ.1 (w656176 ℝ γ)}
      one_mem' := ⟨1, one_mem _, by rw [w533388]; exact w560915⟩
      mul_mem' := fun ⟨γ, a, h⟩ ⟨γ', b, k⟩ => ⟨_, mul_mem a b, by rw [w283727]; exact w173432 h k⟩
      inv_mem' := fun {δ} ⟨γ, a, h⟩ => ⟨_, inv_mem a, w762691 h₀ δ.2 h (w619373 γ).2⟩ }
  let red : w070671 c.v674267 → v460876 g (ZMod N) := fun δ => w622489 (ZMod N) δ.1
  have H0 : ∀ u v, red u = red v → ∃ X : Matrix (Fin n) (Fin n) ℤ, w287700 c (u⁻¹ * v).1 (X.map (Int.cast : ℤ → ℝ)) :=
    fun u v e => hN _ (u⁻¹ * v).2 fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun
      (show w622489 (ZMod N) 1 = w622489 (ZMod N) (u.1⁻¹ * v.1) by
        rw [map_mul, map_one, ← show w622489 (ZMod N) u.1 = w622489 (ZMod N) v.1 from e, w598714]) i) j)
  have H : ∀ u v, red u = red v → ∃ (γ : GL (Fin n) ℤ) (t : T), w287700 c (u⁻¹ * v).1 (w656176 ℝ γ) ∧ t.1⁻¹ * γ ∈ Γ := fun u v e => by
    obtain ⟨X, hX⟩ := H0 u v e
    obtain ⟨X', hX'⟩ := H0 v u e.symm
    have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ))
      ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans ((w653044 h₀ (w173432 hX hX') (by
        rw [← Subgroup.coe_mul, show u⁻¹ * v * (v⁻¹ * u) = 1 by group]; exact w560915)).trans w533388.symm))
    let γ : GL (Fin n) ℤ := ⟨X, X', i, mul_eq_one_comm.1 i⟩
    obtain ⟨t, ht, k⟩ := w511153 γ (w058066 h₀ l1 w079641 p o (u⁻¹ * v).2 hX)
    exact ⟨γ, ⟨t, ht⟩, hX, k⟩
  choose γ t h1 h2 using fun v => H (Function.invFun red (red v)) v (Function.invFun_eq ⟨v, rfl⟩)
  have := hT.to_subtype
  have : NeZero N := ⟨w314287.ne'⟩
  refine ⟨Λ, w252017 Λ (fun v => (red v, t v)) fun u v e => ⟨(γ u)⁻¹ * γ v, ?_, ?_⟩, fun δ ⟨γ, b, h⟩ => ⟨⟨γ, b⟩, fun τ d => ?_⟩⟩
  · have := mul_mem (inv_mem (h2 u)) (h2 v)
    rwa [show t u = t v from congrArg Prod.snd e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · have := w173432 (w762691 h₀ (Subtype.prop _) (h1 u) (w619373 _).2) (h1 v)
    rwa [show red u = red v from congrArg Prod.fst e, ← w283727, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · obtain ⟨x, -, v⟩ := p g n m L J₀ c h₀ τ d
    have v1 := ha ⟨γ, b⟩ τ x v
    have v2 := w744817 h₀ l1 w079641 p h v
    exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end w174642.w018707
