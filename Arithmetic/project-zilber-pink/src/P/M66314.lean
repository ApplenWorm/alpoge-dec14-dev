import P.M35037
import P.M47962
import P.M38803

set_option autoImplicit false
noncomputable section
namespace w581521.w725849
open Matrix w581521.L w581521.w476069
open w692049 (w555103)
open Lie (v298013)
open v011509 (w112899 w931262 w150603)
variable {n l k : ℕ} {H : w555103 n l} {R O : Type} [CommRing R] [CommRing O] {Λ : v574918 l} {ρ μ : Fin l → ℤ} {S : Set (Fin l → ℤ)}
  {g g' u w : w427199 n R} {y y' : w295602 n R} {M : w427199 n O} {f : O →+* R}
theorem v568159 : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem m768693 (w379032 : Function.Injective f) : Function.Injective (f.mapMatrix : w427199 n O → w427199 n R) := fun _ _ h => Matrix.map_injective w379032 h
theorem w401351 (f : O →+* R) (h : M ∈ w681938 H O S) : f.mapMatrix M ∈ w681938 H R S := fun i j e => by
  rw [RingHom.mapMatrix_apply, map_apply, h i j e, map_zero]
theorem w232865 (w379032 : Function.Injective f) (h : f.mapMatrix M ∈ w681938 H R S) : M ∈ w681938 H O S := fun i j e =>
  w379032 ((h i j e).trans f.map_zero.symm)
theorem w895498 (f : O →+* R) (y : w295602 n O) : f.mapMatrix (ad H.L O y) = ad H.L R (f ∘ y) := by
  ext; simp [ad, Matrix.sum_apply]
theorem w693822 (w379032 : Function.Injective f) (h : w954675 H.L (f.mapMatrix M)) : w954675 H.L M :=
  w033987 fun i => sub_eq_zero.1 (m768693 w379032 (by rw [w071569, h, sub_self, map_zero]))
theorem w165106 (a : v298013 H.L g) (b : v298013 H.L g') : v298013 H.L (g * g') := ⟨a.1.mul b.1, w954675.mul a.2 b.2⟩
theorem w468587 (f : O →+* R) (a : v298013 H.L M) : v298013 H.L (f.mapMatrix M) := ⟨a.1.map _, w791900 f a.2⟩
theorem v449048 (a : v298013 H.L g) : ∃ g', v298013 H.L g' ∧ g * g' = 1 ∧ g' * g = 1 :=
  let ⟨u, e⟩ := a.1; ⟨u⁻¹.1, ⟨u⁻¹.isUnit, w954675.v308409 a.2 (e ▸ u.mul_inv)⟩, e ▸ u.mul_inv, e ▸ u.inv_mul⟩
theorem w241062 (h : g ∈ w681938 H R (w095070 Λ μ)) (d : ℤ → R) : (g * diagonal fun i => d (H.wt i ⬝ᵥ μ)) = (diagonal fun i => d (H.wt i ⬝ᵥ μ)) * g := by
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a - H.wt b ∈ w095070 Λ μ
  · rw [show H.wt a ⬝ᵥ μ = H.wt b ⬝ᵥ μ from sub_eq_zero.1 ((sub_dotProduct _ _ μ).symm.trans (v011509.w844146.1 c).2)]
  · rw [h a b c, mul_zero, mul_zero]

variable (H Λ ρ k) in
def w449706 (g : w427199 n R) (y : w295602 n R) : Prop := ad H.L R y ∈ w681938 H R (v836415 Λ ρ k) ∧ g - 1 - ad H.L R y ∈ w681938 H R (v836415 Λ ρ (k + 1))
theorem w449706.v121055 (h : w449706 k H Λ ρ g y) : g - 1 ∈ w681938 H R (v836415 Λ ρ k) := by simpa using add_mem (w502688 h.2 k.le_succ) h.1
theorem w449706.mul (h : w449706 k H Λ ρ g y) (h' : w449706 k H Λ ρ g' y') : w449706 k H Λ ρ (g * g') (y + y') :=
  ⟨by rw [w512220]; exact add_mem h.1 h'.1, by
    rw [w512220, show g * g' - 1 - (ad H.L R y + ad H.L R y') = g - 1 - ad H.L R y + (g' - 1 - ad H.L R y') + (g - 1) * (g' - 1) by noncomm_ring]
    exact add_mem (add_mem h.2 h'.2) (w502688 (w159407 v568159 h.v121055 h'.v121055) (by omega))⟩
theorem w449706.map {y : w295602 n O} (h : w449706 k H Λ ρ M y) (f : O →+* R) : w449706 k H Λ ρ (f.mapMatrix M) (f ∘ y) :=
  ⟨w895498 f y ▸ w401351 f h.1, by have := w401351 f h.2; rwa [map_sub, map_sub, map_one, w895498] at this⟩
theorem w449706.ex (γ : w161820 H R) (h : w954675 H.L g) (e : g - 1 ∈ w681938 H R (v836415 Λ ρ k)) : ∃ y, w449706 k H Λ ρ g y := w551769 γ (by simpa using h) e
theorem w449706.w145165 (γ : w161820 H R) (h : w449706 k H Λ ρ g y) (h' : w449706 k H Λ ρ g y') {i} (hi : H.wt i ∉ v836415 Λ ρ (k + 1)) : y i = y' i :=
  sub_eq_zero.1 (γ.v928440 (y := y - y') (by have := sub_mem h'.2 h.2; rwa [sub_sub_sub_cancel_left, ← w550753] at this) hi)
theorem w449706.exp (γ : w161820 H R) (hy : ∀ i, H.wt i ∉ v836415 Λ ρ k → y i = 0) : ∃ u ∈ w938593 H Λ ⊤ ρ, w449706 k H Λ ρ u y :=
  let ⟨u, a, b⟩ := γ.w342103 hy; ⟨u, a, w257354 hy, b⟩

variable (H f) in
def w939974 : Submonoid (w427199 n R) where
  carrier := {g | ∃ M, v298013 H.L M ∧ f.mapMatrix M = g}
  one_mem' := ⟨1, ⟨isUnit_one, w762015⟩, map_one _⟩
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, w165106 ha hb, map_mul _ _ _⟩
theorem w694524 (h : g ∈ w939974 H f) : ∃ g' ∈ w939974 H f, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', b, c, d⟩ := v449048 a
  exact ⟨_, ⟨M', b, rfl⟩, by rw [← map_mul, c, map_one], by rw [← map_mul, d, map_one]⟩
theorem w465155 (h : g * g' ∈ w939974 H f) (h' : g' ∈ w939974 H f) : g ∈ w939974 H f := by
  obtain ⟨a, b, c, -⟩ := w694524 h'
  have := mul_mem h b
  rwa [mul_assoc, c, mul_one] at this
theorem w516623 (γ : w161820 H O) (w379032 : Function.Injective f) (h : v298013 H.L g) (e : ∀ a b, ∃ y, f y = g a b) : g ∈ w939974 H f := by
  choose M hM using e
  obtain rfl : f.mapMatrix (of M) = g := Matrix.ext hM
  obtain ⟨g', -, c, -⟩ := v449048 h
  have := congrArg det (w954675.w825663 h.2 c)
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, w947640, ← map_intCast f, ← w947640, ← map_mul, ← map_mul] at this
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right ((w379032 this).symm ▸ γ.w825663)), w693822 w379032 h.2⟩, rfl⟩

section
variable {φ : O →+* O} {ψ : R →+* R} {c : ℚ →+* R} (hψ : ∀ a, ψ (f a) = f (φ a))
include hψ
theorem w102779 (h : g ∈ w939974 H f) : ψ.mapMatrix g ∈ w939974 H f := by
  obtain ⟨M, a, rfl⟩ := h
  exact ⟨_, w468587 φ a, Matrix.ext fun _ _ => (hψ _).symm⟩
omit hψ in
theorem w638105 (g : w427199 n ℚ) : ψ.mapMatrix (c.mapMatrix g) = c.mapMatrix g :=
  Matrix.ext fun _ _ => congrFun (congrArg DFunLike.coe (Subsingleton.elim (ψ.comp c) c)) _
variable (γ : w112899 H O) (γ₀ : w161820 H ℚ) (w379032 : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
include γ γ₀ w379032 as
omit hψ in
theorem v791119 (hu : u ∈ w938593 H Λ ⊤ ρ) (hw : w ∈ w939974 H f) (e : ψ.mapMatrix u = w * u) (hk : u - 1 ∈ w681938 H R (v836415 Λ ρ k)) :
    ∃ v ∈ w938593 H Λ ⊤ ρ, ∃ u₀ ∈ w938593 H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ w681938 H R (v836415 Λ ρ (k + 1)) := by
  have δ := (γ.map f).tow161820
  obtain ⟨y, hy⟩ := w449706.ex δ (δ.w171840.1 hu).1 hk
  obtain ⟨u', hu', e1, -⟩ := δ.w340419 hu
  obtain ⟨W, hW, rfl⟩ := hw
  have d := sub_mem (hy.map ψ).v121055 hk
  have w247127 := add_mem d (w502688 (w159407 v568159 d (δ.w171840.1 hu').2) (by omega : k ≤ _))
  rw [e, mul_sub, mul_one, add_sub_cancel, sub_sub_sub_cancel_right, sub_mul, mul_assoc, e1, mul_one] at w247127
  obtain ⟨y', hy'⟩ := w449706.ex γ.tow161820 hW.2 (w232865 w379032 (by rw [map_sub, map_one]; exact w247127))
  have : ∀ i, ∃ q b, (H.wt i ∉ v836415 Λ ρ k → q = 0 ∧ b = 0) ∧ (H.wt i ∉ v836415 Λ ρ (k + 1) → y i = f b + c q) := fun i => by
    by_cases h : H.wt i ∈ v836415 Λ ρ k ∧ H.wt i ∉ v836415 Λ ρ (k + 1)
    · have z := (hy'.map f).mul hy
      rw [← e] at z
      have z := w449706.w145165 δ (hy.map ψ) z h.2
      obtain ⟨q, b, a⟩ := as (y i) (y' i) (sub_eq_of_eq_add z)
      exact ⟨q, b, fun a => absurd h.1 a, fun _ => a⟩
    · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun a => by rw [δ.v928440 hy.1 fun b => h ⟨b, a⟩, map_zero, map_zero, add_zero]⟩
  choose q b h0 h1 using this
  obtain ⟨v, w573381, l1⟩ := w449706.exp γ.tow161820 (y := -b) fun i a => neg_eq_zero.2 (h0 i a).2
  obtain ⟨u₀, w407711, w079641⟩ := w449706.exp γ₀ (y := -q) fun i a => neg_eq_zero.2 (h0 i a).1
  have := add_mem (((l1.map f).mul hy).mul (w079641.map c)).2 (w257354 (y := f ∘ (-b) + y + c ∘ (-q)) fun i a => by simp [h1 i a])
  exact ⟨v, w573381, u₀, w407711, by rwa [sub_add_cancel] at this⟩
theorem peel (hu : u ∈ w938593 H Λ ⊤ ρ) (hw : w ∈ w939974 H f) (e : ψ.mapMatrix u = w * u) :
    ∃ u₀ ∈ w938593 H Λ ⊤ ρ, u * c.mapMatrix u₀ ∈ w939974 H f := by
  have ia : ∀ v ∈ w938593 H Λ (⊤ : Subring O) ρ, f.mapMatrix v ∈ w939974 H f := fun v a => ⟨v, γ.tow161820.w667625 (w828747 a), rfl⟩
  have : ∀ k, ∃ v ∈ w938593 H Λ ⊤ ρ, ∃ u₀ ∈ w938593 H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ w681938 H R (v836415 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 1, one_mem _, by rw [map_one, map_one, one_mul, mul_one]; exact ((γ.map f).w171840.1 hu).2⟩
    | succ k ih =>
      obtain ⟨v, w573381, u₀, h₀, h⟩ := ih
      obtain ⟨v', a, -, b⟩ := w694524 (ia v w573381)
      obtain ⟨v₁, hv₁, u₁, h₁, h⟩ := v791119 γ γ₀ w379032 as (mul_mem (mul_mem (w785547 f γ.two w573381) hu) (w785547 c γ₀.two h₀))
        (mul_mem (mul_mem (w102779 hψ (ia v w573381)) hw) a) (by
          rw [map_mul, map_mul, w638105, e]; simp only [mul_assoc]; rw [← mul_assoc v', b, one_mul]) h
      exact ⟨_, mul_mem hv₁ w573381, _, mul_mem h₀ h₁, by simpa only [map_mul, mul_assoc] using h⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : Fin n × Fin n => ((H.wt x.1 - H.wt x.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, w573381, u₀, h₀, h⟩ := this B
  obtain ⟨v', a, -, b⟩ := w694524 (ia v w573381)
  have z : f.mapMatrix v * u * c.mapMatrix u₀ = 1 := sub_eq_zero.1 (Matrix.ext fun i j => h i j fun a => by
    have := a.2; have := hB (i, j); dsimp only at this; omega)
  exact ⟨u₀, h₀, by rwa [← one_mul (u * _), ← b, mul_assoc, ← mul_assoc _ u, z, mul_one]⟩
end

theorem v467982 {F : Type} [Field F] {f : O →+* F} {φ : O →+* O} {ψ : F →+* F} {c : ℚ →+* F} (hψ : ∀ a, ψ (f a) = f (φ a))
    (γ : w112899 H O) (γ₀ : w161820 H ℚ) (w379032 : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
    {V : ValuationSubring F} (hV : ∀ a, a ∈ V ↔ ∃ b, f b = a) {ϖ : ℚˣ}
    (w249014 : ∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = Units.map c ϖ ^ r * Units.map f.toMonoidHom u) {g w k : w427199 n F} (hg : v298013 H.L g)
    (hk : k ∈ G H ⊤ ⊤) (e1 : g = f.mapMatrix M * k) (hs : g ∈ w681938 H F (w095070 ⊤ μ)) (hw : w ∈ w939974 H f) (e : ψ.mapMatrix g = w * g) :
    ∃ m ∈ G H (w095070 ⊤ μ) ⊤, g * c.mapMatrix m ∈ w939974 H f := by
  have δ := (γ.map f).tow161820
  have w419730 : w112899 H V.toSubring := γ.map (f.codRestrict V.toSubring fun a => (hV _).2 ⟨a, rfl⟩)
  have w091329 : ∀ {Λ g}, g ∈ G H Λ V.toSubring → g ∈ w939974 H f := fun h => w516623 γ.tow161820 w379032 (δ.w667625 h) fun a b => (hV _).1 (w740360 w419730.two h a b)
  obtain ⟨ρ, w575353, r1, -⟩ := γ.w739279.refine μ
  obtain ⟨k', hk', w219224, -⟩ := δ.w086024 hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := w419730.w451289 (μ := ρ) (fun i a _ => w575353 i a) hk'
  have z : ∀ v ∈ w095070 ⊤ μ, v ∈ (⊤ : v574918 l) ∧ v ⬝ᵥ μ = 0 := fun v => v011509.w844146.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.w333524 z (mul_mem (δ.w438737 z (fun v a b => v011509.w844146.2 ⟨a, b⟩) r1 hu) (δ.w062299 z (w202949 ht)))
  obtain ⟨_, ⟨K, -, rfl⟩, w456038, -⟩ := w694524 (w091329 hk₀)
  have w694113 : g * m * N = f.mapMatrix (M * K) := by
    rw [map_mul, mul_assoc, ← e2, e1, mul_assoc, ← mul_one (u * t), ← w456038, ← mul_assoc (u * t), ← mul_assoc k, w219224, one_mul]
  have w656176 := w680974 hs (v011509.w433694 hm) v568159
  have w674330 : g * m ∈ w939974 H f := w516623 γ.tow161820 w379032 (w165106 hg (δ.w667625 hm)) fun a b => by
    by_cases h : H.wt a - H.wt b ∈ w095070 ⊤ μ
    · have := w680974 (S'' := {v | 0 < v ⬝ᵥ μ}) w656176 (δ.w171840.1 hN).2
        (fun v x w y => by rw [Set.mem_setOf_eq, add_dotProduct, (z v x).2, zero_add]; exact y.2) a b (z _ h).2.not_gt
      rw [mul_sub, mul_one, w694113, Matrix.sub_apply, sub_eq_zero] at this
      exact ⟨_, this⟩
    · exact ⟨0, by rw [map_zero, w656176 a b h]⟩
  obtain ⟨u, hu, t, ht, k₁, hk₁, rfl⟩ := w419730.w451289 (μ := ρ) (fun i a _ => w575353 i a) hm
  obtain ⟨τ, -, rfl⟩ := v011509.w468405.1 ht
  choose r ε hτ using fun k => w249014 (τ k)
  have w368920 : w150603 H τ = H.w857491 r (Units.map c ϖ) * w150603 H fun k => Units.map f.toMonoidHom (ε k) := by
    rw [v011509.w495937, v011509.w119666]; exact congrArg _ (funext hτ)
  obtain ⟨y, hy, w033666⟩ := v011509.w793776 (v011509.w821735 (-r) (Units.map c ϖ)) hu
  have w574061 : u * H.w857491 r (Units.map c ϖ) = H.w857491 r (Units.map c ϖ) * y := by
    rw [← one_mul u, ← v011509.w082909 (H := H) r (Units.map c ϖ), mul_assoc _ _ u, w033666, mul_assoc, mul_assoc,
      mul_eq_one_comm.1 (v011509.w082909 (H := H) (R := F) r (Units.map (c : ℚ →* F) ϖ)), mul_one]
  rw [w368920, ← mul_assoc, ← mul_assoc u, w574061, ← mul_assoc, ← mul_assoc, ← w956639] at w674330
  have w399631 := w465155 (w465155 w674330 (w091329 hk₁)) (w091329 (Λ := ⊤) (w202949 (v011509.w468405.2
    ⟨_, fun k => ⟨(hV _).2 ⟨_, rfl⟩, (hV _).2 ⟨(ε k)⁻¹.1, rfl⟩⟩, rfl⟩)))
  obtain ⟨y', hy', w223984, -⟩ := δ.w340419 hy
  obtain ⟨a, ha, -, a1⟩ := w694524 (w102779 hψ w399631)
  obtain ⟨u₀, h₀, w514551⟩ := peel hψ γ γ₀ w379032 as hy' (mul_mem (mul_mem ha hw) w399631) (by
    rw [← one_mul (ψ.mapMatrix y'), ← a1, mul_assoc, ← map_mul, mul_assoc _ y, w223984, mul_one, map_mul, w638105, e]
    simp only [mul_assoc, w223984, mul_one])
  have := mul_mem w399631 w514551
  rw [← mul_assoc, mul_assoc _ y, w223984, mul_one, mul_assoc, ← map_mul] at this
  exact ⟨_, mul_mem (w202949 (v011509.w821735 r ϖ)) (w828747 h₀), this⟩

end w581521.w725849
