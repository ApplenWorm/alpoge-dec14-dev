import P.M32383
import P.M70898
import P.M66487

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w441269.S
open Matrix Complex w581521.L w581521.LT.M
open W (w039537 w093127 w137743 w997872)
open w926680 (w871141 w373212 w697109)
open LT.A (w509195 v921748)
open Top.U (w972854 w246276)
variable {D : w063846} {J : w295602 D.n ℝ} {E : w559729} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ}
  {z : w427199 m ℝ} {n : w509195 → ℤ} {K : w032377 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : w509195 → w892880 ι} {c : w427199 m ℂ}

section
variable (u v : w427199 m ℚ) (u' v' : w427199 m ℝ)
theorem w709852 : w871141 (u * v) = w871141 u * w871141 v := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w549315 : w871141 (u + v) = w871141 u + w871141 v := Matrix.map_add _ Rat.cast_add _ _
theorem w491202 : w871141 (u - v) = w871141 u - w871141 v := Matrix.map_sub _ Rat.cast_sub _ _
theorem w657394 : w871141 (0 : w427199 m ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem w153475 : w871141 uᵀ = (w871141 u)ᵀ := rfl
theorem w484738 : Function.Injective (w871141 : w427199 m ℚ → _) := map_injective Rat.cast_injective
def v708981 : w427199 m ℝ →+* w427199 m ℂ := ofRealHom.mapMatrix
theorem w211988 : Function.Injective (v708981 : w427199 m ℝ → _) := map_injective ofReal_injective
theorem w779682 : v708981 (w093127 u) = w871141 u := Matrix.ext fun _ _ => ofReal_ratCast _
theorem w253933 : v708981 u'ᵀ = (v708981 u')ᵀ := rfl
theorem w454485 : (v708981 u').trace = u'.trace := (ofReal_sum _ _).symm
end
theorem w149111 (x : w295602 D.n ℚ) : w871141 (∑ k, x k • ϱ k) = w373212 ϱ (w972854 ℂ x) := by ext; simp [w871141, w373212, w972854, Matrix.sum_apply]
theorem w256543 (x : w295602 D.n ℝ) : v708981 (∑ k, x k • w093127 (ϱ k)) = w373212 ϱ (v337716 x) := by ext; simp [v708981, w871141, w093127, w373212, v337716, Matrix.sum_apply]
theorem w926657 (i) : w373212 ϱ (Pi.single i 1) = w871141 (ϱ i) := by simp [w373212, Pi.single_apply]
theorem w174784 {k : ℕ} (i : Fin k) : w972854 ℂ (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [w972854, Pi.single_apply, apply_ite]
theorem w498092 {k : ℕ} (σ : w509195) (x : w295602 k ℚ) : σ ∘ w972854 ℂ x = w972854 ℂ x := funext fun _ => map_ratCast σ _
theorem w374940 {k l : ℕ} (σ : w509195) (t : Matrix (Fin k) (Fin l) ℚ) (x) : σ ∘ (w871141 t *ᵥ x) = w871141 t *ᵥ σ ∘ x := Top.U.v458770 σ x
theorem w232996 {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : w871141 t *ᵥ w972854 ℂ x = w972854 ℂ (t *ᵥ x) := Top.U.w172034 t x
theorem w452238 {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : v337716 (w039537 t x) = w871141 t *ᵥ v337716 x :=
  funext fun i => by simp [v337716, w039537, w871141, mulVec, dotProduct]
def v388347 (σ : w509195) : w892880 ι ≃+* w892880 ι := σ.mapMatrix
theorem w123134 (σ : w509195) (Y : w892880 ι) : Y.map σ = v388347 σ Y := rfl
theorem w685615 (σ : w509195) (w : ℂ) (Y : w892880 ι) : v388347 σ (w • Y) = σ w • v388347 σ Y := Matrix.ext fun _ _ => map_mul σ _ _
theorem w704289 (σ : w509195) (Y : w892880 ι) : v388347 σ (v388347 σ.symm Y) = Y := (v388347 σ).apply_symm_apply Y
theorem w820839 (σ : w509195) (Y : w892880 ι) : v388347 σ.symm (v388347 σ Y) = Y := (v388347 σ).symm_apply_apply Y
theorem w721151 (σ : w509195) (d : ι → ℂ) : v388347 σ (diagonal d) = diagonal fun p => σ (d p) := diagonal_map (map_zero σ)
theorem w831643 (σ : w509195) (U : Finset ι) : v388347 σ (v424999 U) = v424999 U := by simp [v424999, w721151, apply_ite σ]
theorem w810995 (σ : w509195) (d : ι → ℤ) : v388347 σ (v201174 d) = v201174 d := by simp [v201174, w721151]
theorem w947523 (σ : w509195) (Y : w892880 ι) : (v388347 σ Y).trace = σ Y.trace := (map_sum σ _ _).symm
theorem w358447 (w : ℂ) : (w • (1 : w892880 ι)).map star = star w • 1 := Matrix.ext fun p q => by
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, star_smul, one_apply, apply_ite star, star_one, star_zero]
theorem w769761 (U : Finset ι) : v424999 U * v424999 U = v424999 U := by
  rw [v424999, diagonal_mul_diagonal]; congr; funext p; split_ifs <;> simp
theorem w727561 (U : Finset ι) : w514042 U = 1 - (v424999 U + v424999 U) := by
  rw [w514042, v424999, ← diagonal_one, diagonal_add, diagonal_sub]; congr; funext p; split_ifs <;> simp
theorem w960172 (U : Finset ι) : w514042 U * w514042 U = 1 := by
  rw [w514042, diagonal_mul_diagonal, ← diagonal_one]; congr; funext p; split_ifs <;> simp
theorem w879955 {U : Finset ι} {Y : w892880 ι} : Y * w514042 U = w514042 U * Y ↔ Y * v424999 U = v424999 U * Y := by
  rw [w727561, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ,
    smul_right_inj two_ne_zero]
theorem w026421 (U : Finset ι) : w853093 E (v424999 U) := fun p q => by
  rw [v424999, diagonal_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]
theorem w461786 {U : Finset ι} {e : w427199 m ℚ} (r : w987681 β (v424999 U) e) : Q β (fun _ => v424999 U) (w871141 e) := (Q.v343061 r).congr fun σ => w831643 σ U
variable (ρ) in
def v132842 (σ : w509195) (x : w295602 D.n ℂ) : w892880 ι := v388347 σ (ρ (σ.symm ∘ x))
theorem w863037 (σ : w509195) (x) : v132842 ρ σ x = ∑ k, x k • (ρ (Pi.single k 1)).map σ := by
  simp only [v132842, ← w123134, w433610 ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]
theorem w469459 (r : ∀ k, w987681 β (ρ (Pi.single k 1)) (ϱ k)) (x) : Q β (fun σ => v132842 ρ σ x) (w373212 ϱ x) :=
  (Q.v078602 (fun k => Q.v343061 (r k)) x).congr fun σ => (w863037 σ x).symm
section
variable (R : w254209 D J E h ν 𝔪 ρ)
include R
theorem w265721 (σ x y) : v132842 ρ σ (ad D.L ℂ x *ᵥ y) = v132842 ρ σ x * v132842 ρ σ y - v132842 ρ σ y * v132842 ρ σ x := by
  simp only [v132842, w059512, R.lie, map_sub, map_mul]
theorem w922845 {x y} (e : ∀ σ, v132842 ρ σ x = v132842 ρ σ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ => by
  rw [show σ ∘ (x - y) = σ ∘ x - σ ∘ y from funext fun _ => map_sub σ _ _, map_sub]
  exact sub_eq_zero.2 ((v388347 σ.symm).injective (e σ.symm)))
theorem w963875 {x y} (e : ρ (w972854 ℂ x) = ρ (w972854 ℂ y)) : x = y := funext fun k => Rat.cast_injective (α := ℂ)
  (congrFun (w922845 R (x := w972854 ℂ x) (y := w972854 ℂ y) fun σ => by rw [v132842, v132842, w498092, w498092, e]) k)
theorem w449782 (δ : ℂ) (σ x) : (v132842 ρ (w199037 σ) x)ᵀ * (diagonal fun p => σ (δ * h p)) + (diagonal fun p => σ (δ * h p)) * v132842 ρ σ x = 0 := by
  ext p q
  have a := fun k => congrArg σ (congrFun₂ (R.w313531 (Pi.single k 1)) p q)
  simp only [Pi.star_single, star_one, Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, map_add, map_mul,
    (R.mem.2.1.2.2 σ _ (R.w536605 _ _ _)).2, Matrix.zero_apply, map_zero] at a
  simp only [w863037, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, show ∀ w, w199037 σ w = star (σ w) from fun _ => rfl]
  exact Finset.sum_eq_zero fun k _ => by linear_combination x k * σ δ * a k
theorem w183834 {σ : w509195} {C : w892880 ι} : w145145 𝔪 (v388347 σ.symm C) ↔ ∀ x, C * v132842 ρ σ x = v132842 ρ σ x * C := by
  refine ⟨fun k x => by simpa only [map_mul, w704289] using! congrArg (v388347 σ) (k _ (R.ran _)), fun k Y y => ?_⟩
  obtain ⟨x, rfl, -⟩ := R.lift Y y
  simpa only [v132842, w229302, map_mul, w820839] using congrArg (v388347 σ.symm) (k (σ ∘ x))
theorem w934953 : Nonempty ι := not_isEmpty_iff.1 fun _ => R.mem.2.2.1.ne.elim fun _ k => k.2 fun _ _ => Subsingleton.elim _ _
end

variable (J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) in
structure w613442 : Prop where
  w457948 : w558391 J E h ν 𝔪 ρ β ϱ ψ a z n
  f : LT.M.w196953 β γ K
  w342685 : Q β (fun σ => σ α • 1) (w871141 a)
  w603763 : w871141 ψ = w599178 β (fun σ => diagonal fun p => σ (δ * h p)) K
  al : α ∈ E ∧ star α = -α
  pr : ∀ σ τ : w509195, σ α = τ α → ∀ x ∈ E, σ x = τ x
  sd : ∀ (σ : w509195) p, star (σ (δ * h p)) = -σ (δ * h p)
  w544493 : ∀ p, δ * h p ∈ E
  sg : ∀ (σ : w509195) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
theorem v457408 (M : w558391 J E h ν 𝔪 ρ β ϱ ψ a z n) : ∃ (K : w032377 E), ∃ γ α δ, w613442 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ := by
  obtain ⟨K, γ, α, δ, w747348, w583709, w462446, w810668, w623347, w355749, w331617, w709898, w069654, c1, c2, w915672⟩ := M.fr
  have s := M.w744206.1.mem.2.1.2.2
  have k := M.w744206.1.mem.2.2.2
  refine ⟨K, γ, α, δ, M, ⟨w747348, w583709, w462446, w810668⟩, (Q.v343061 w355749).congr fun σ => (w685615 σ _ _).trans (by rw [map_one]),
    w623347.trans (Finset.sum_congr rfl fun t _ => ?_), ⟨w331617, w069654⟩, c2, fun σ p => by
      rw [← (s σ _ (mul_mem w709898 (k p).1)).2, star_mul', c1, (k p).2.1, neg_mul, map_neg], fun p => mul_mem w709898 (k p).1, w915672⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _),
    show βᴴ.map (K.s t) = (β.map (K.s t))ᴴ from Matrix.ext fun p q => (s _ _ (w747348 q p)).2]
  rfl
namespace w613442
variable (k : w613442 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ)
include k
theorem w343542 (x) : Q β (fun σ => v132842 ρ σ x) (w373212 ϱ x) := w469459 k.w457948.w687699 x
theorem w868977 : Q β (fun σ => I • v201174 fun p => 2 * n σ + 1 - 2 * ν σ p) (v708981 (w399938 ϱ z J)) := fun σ => (k.w457948.w847820 σ).2
theorem w555943 : ∃ w : w509195 → ℝ, Q β (fun σ => (I * w σ) • 1) (v708981 z) := by
  choose w e using fun σ => (k.w457948.w847820 σ).1
  exact ⟨w, fun σ => (e σ).trans (by rw [Matrix.smul_mul, Matrix.one_mul])⟩
theorem v081207 {w : w509195 → ℂ} {b : w427199 m ℂ} (u : Q β (fun σ => w σ • 1) b) (v : Q β X c) : b * c = c * b :=
  k.f.ext (u.mul v) (v.mul u) fun σ => by simp
theorem v597811 (σ : w509195) (p) : σ (δ * h p) ≠ 0 := fun e => by simpa [e] using k.sg σ p
theorem v056009 (x y) : w373212 ϱ (ad D.L ℂ x *ᵥ y) = w373212 ϱ x * w373212 ϱ y - w373212 ϱ y * w373212 ϱ x :=
  k.f.ext (k.w343542 _) (((k.w343542 x).mul (k.w343542 y)).v121055 ((k.w343542 y).mul (k.w343542 x))) fun σ => w265721 k.w457948.w744206.1 σ x y
theorem w313531 (x) : (w373212 ϱ x)ᵀ * w871141 ψ + w871141 ψ * w373212 ϱ x = 0 := by
  rw [k.w603763]; exact w646448 (k.w343542 x) fun σ => w449782 k.w457948.w744206.1 δ σ x
theorem w729349 (e : c * w871141 a = w871141 a * c) : ∃ X, Q β X c := ⟨_, k.f.w067924 k.pr k.w342685 e⟩
theorem w480093 (u : Q β X c) (e : ∀ x, c * w373212 ϱ x = w373212 ϱ x * c) (σ) : ∃ w : ℂ, X σ = w • 1 := by
  obtain ⟨w, q⟩ := k.w457948.w744206.2 _ ((w183834 k.w457948.w744206.1).2 fun x => k.f.inj (u.mul (k.w343542 x)) ((k.w343542 x).mul u) (e x) σ)
  exact ⟨σ w, by rw [← w704289 σ (X σ), q, w685615, map_one]⟩
theorem w865818 {U : Finset ι} {e : w427199 m ℚ} (r : w987681 β (v424999 U) e) : e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a := by
  have q := w461786 r
  refine ⟨w484738 ((w709852 _ _).trans (k.f.ext (q.mul q) q fun _ => w769761 U)), w484738 ?_, w484738 (by
    rw [w709852, w709852, k.v081207 k.w342685 q])⟩
  rw [w709852, w709852, w153475, k.w603763, ← mul_one (_ * w599178 _ _ _), w405450 .v122109 q, ← one_mul (w599178 β (fun σ => diagonal _) K),
    ← transpose_one (n := Fin m), w405450 q .v122109]
  simp [v424999, mul_comm]
end w613442
end w581521.w441269.S
