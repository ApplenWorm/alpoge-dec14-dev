import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RegularLocalRing.Defs

namespace w588922

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

structure w479928 (τ : R →+ ℤ) : Prop where
  comm : ∀ x y, τ (x * y) = τ (y * x)
  pos : ∀ x ≠ 0, 0 < τ (star x * x)
  mul_le : ∀ x y, τ (star (x * y) * (x * y)) ≤ τ (star x * x) * τ (star y * y)

def w818809 (h : Matrix ι ι R) : Prop :=
  IsUnit h ∧ hᴴ = h ∧ ∃ (d : ℕ) (γ : Matrix ι ι R), d ≠ 0 ∧ d • h = γᴴ * γ

variable (R ι) in
def w574526 (N : ℕ) : Prop := ∀ h : Fin (N + 1) → Matrix ι ι R, (∀ k, w818809 (h k)) →
  ∃ a b, a ≠ b ∧ ∃ U : Matrix ι ι R, Uᴴ * h a * U = h b

def w374764 (β : Matrix ι ι R) (d d' : ℕ) (u : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Prop :=
  uᴴ * u = (d * d') • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) ∧
    ∃ (k k' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) (w : Matrix ι (ι ⊕ ι) R),
    k' * k = 1 ∧ (k.map (Int.cast : ℤ → R) * u).toRows₂ = β * (k.map (Int.cast : ℤ →
      R) * u).toRows₁ + d • w

end w588922

namespace w588922

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : R →+ ℤ}
    {N d d' : ℕ}

theorem w574526.v831783 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (h : w574526 R ι N) (e : ι' ≃ ι) :
    w574526 R ι' N := by
  intro F hF
  have key : ∀ k, w818809 ((F k).submatrix e.symm e.symm) := fun k => by
    obtain ⟨h1, h2, d, γ, hd, h3⟩ := hF k
    refine ⟨h1.map (reindexRingEquiv R e), ?_, d, γ.submatrix e.symm e.symm, hd, ?_⟩
    · rw [conjTranspose_submatrix, h2]
    · rw [conjTranspose_submatrix, submatrix_mul_equiv, ← h3]
      exact Matrix.ext fun _ _ => rfl
  obtain ⟨a, b, hab, U, hU⟩ := h _ key
  refine ⟨a, b, hab, U.submatrix e e, ?_⟩
  have h1 : ∀ k, F k = ((F k).submatrix e.symm e.symm).submatrix e e := fun k => by simp
  rw [h1 b, ← hU, ← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e, ← h1 a,
    conjTranspose_submatrix]

theorem w574526.w256751 [IsAddTorsionFree R] (h : w574526 R ι N) {d : Fin (N + 1) →
    ℕ} (hd : ∀ k, d k ≠ 0)
    {γ g s s' : Fin (N + 1) → Matrix ι ι R} (h₁ : ∀ k, γ k * g k = d k • (1 : Matrix ι ι R))
    (h₂ : ∀ k, g k * γ k = d k • (1 : Matrix ι ι R)) (h₃ : ∀ k, (γ k)ᴴ * γ k = d k • s k)
    (h₄ : ∀ k, g k * (g k)ᴴ = d k • s' k) :
    ∃ a b, a ≠ b ∧ ∃ v : Matrix ι ι R,
      (γ a * v)ᴴ * (γ a * v) = (d a * d b) • (1 : Matrix ι ι R) := by
  have hc : ∀ k (x y : Matrix ι ι R), d k • x = d k • y → x = y := fun k x y hxy =>
    nsmul_right_injective (M := ι → ι → R) (hd k) hxy
  have h₁' : ∀ k, (g k)ᴴ * (γ k)ᴴ = d k • (1 : Matrix ι ι R) := fun k => by
    rw [← conjTranspose_mul, h₁, conjTranspose_nsmul, conjTranspose_one]
  have h₂' : ∀ k, (γ k)ᴴ * (g k)ᴴ = d k • (1 : Matrix ι ι R) := fun k => by
    rw [← conjTranspose_mul, h₂, conjTranspose_nsmul, conjTranspose_one]
  obtain ⟨a, b, hab, U, hU⟩ := h s fun k => by
    refine ⟨⟨⟨s k, s' k, hc k _ _ (hc k _ _ ?_), hc k _ _ (hc k _ _ ?_)⟩, rfl⟩, hc k _ _ ?_, d k,
      γ k, hd k, (h₃ k).symm⟩
    · rw [← mul_smul_comm, ← smul_mul_assoc, ← h₃, ← h₄, mul_assoc, ← mul_assoc (γ k), h₁,
        smul_one_mul, mul_smul_comm,
        h₂']
    · rw [← mul_smul_comm, ← smul_mul_assoc, ← h₃, ← h₄, mul_assoc, ← mul_assoc (g k)ᴴ, h₁',
        smul_one_mul, mul_smul_comm,
        h₂]
    · rw [← conjTranspose_nsmul, ← h₃, conjTranspose_mul, conjTranspose_conjTranspose]
  have e : ∀ k (x : Matrix ι ι R), (γ k * x)ᴴ * (γ k * x) = d k • (xᴴ * s k * x) := fun k x => by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc (γ k)ᴴ, h₃, smul_mul_assoc, mul_smul_comm,
      mul_assoc]
  refine ⟨a, b, hab, U * g b, ?_⟩
  have e' : (g b)ᴴ * s b * g b = d b • (1 : Matrix ι ι R) := hc b _ _ <| by
    rw [← e, h₁, conjTranspose_nsmul, conjTranspose_one, smul_one_mul]
  rw [e, mul_smul, ← e', ← hU, conjTranspose_mul]
  simp only [mul_assoc]

theorem w807944 {b : ℕ} (hd : d = 4 * b ^ 2 + 1) {σ : Matrix ι ι R} (hσ : σᴴ = -σ) :
    ∃ γ g s s' : Matrix (ι ⊕ ι) (ι ⊕ ι) R, γ * g = d • (1 : Matrix _ _ R) ∧
      g * γ = d • (1 : Matrix _ _ R) ∧
      γᴴ * γ = d • s ∧ g * gᴴ = d • s' ∧ ∃ k k' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, k' * k = 1 ∧
        k.map (Int.cast : ℤ → R) * γ = fromBlocks 1 0 σ (d • (1 : Matrix ι ι R)) := by
  refine ⟨fromBlocks (1 + b • σ) ((b * d) • 1) ((2 * b) • 1 + (1 + 2 * b ^ 2) • σ)
    (((1 + 2 * b ^ 2) * d) • 1),
    fromBlocks (((1 + 2 * b ^ 2) * d) • 1) (-((b * d) • 1)) (-((2 * b) • 1 + (1 + 2 * b ^ 2) • σ))
      (1 + b • σ),
    fromBlocks (1 - (b ^ 2 + 1) • (σ * σ)) ((b * (d + 2)) • 1 - (d * (b ^ 2 + 1)) • σ)
      ((b * (d + 2)) • 1 + (d * (b ^ 2 + 1)) • σ) ((d * (b ^ 2 + 1) * d) • 1),
    fromBlocks ((d * (b ^ 2 + 1) * d) • 1) ((d * (b ^ 2 + 1)) • σ - (b * (d + 2)) • 1)
      (-((b * (d + 2)) • 1 + (d * (b ^ 2 + 1)) • σ)) (1 - (b ^ 2 + 1) • (σ * σ)), ?_, ?_, ?_, ?_,
    fromBlocks ((1 + 2 * b ^ 2) • 1) (-(b • 1)) (-((2 * b) • 1)) 1,
    fromBlocks 1 (b • 1) ((2 * b) • 1) ((1 + 2 * b ^ 2) • 1), ?_, ?_⟩
  rotate_right
  · have e : ∀ n : ℕ, (n • (1 : Matrix ι ι ℤ)).map (Int.cast : ℤ → R) = n • (1 : Matrix ι ι R) :=
      fun n =>
      (map_nsmul (Int.castRingHom R).mapMatrix n 1).trans (by rw [map_one])
    rw [fromBlocks_map, Matrix.map_neg _ Int.cast_neg, Matrix.map_neg _ Int.cast_neg, e, e, e,
      Matrix.map_one _ Int.cast_zero Int.cast_one]
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
      neg_mul, hd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> module
  all_goals
    simp only [← fromBlocks_one (l := ι) (m := ι), fromBlocks_smul, fromBlocks_conjTranspose,
      conjTranspose_add,
      conjTranspose_neg, conjTranspose_nsmul, conjTranspose_one, hσ, fromBlocks_multiply,
        fromBlocks_inj, mul_add, add_mul,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, hd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> module

theorem w574526.w180192 [IsAddTorsionFree R] (h : w574526 R (ι ⊕ ι) N) {d b : Fin (N + 1) →
    ℕ}
    (hd : ∀ k, d k = 4 * b k ^ 2 + 1) {σ : Matrix ι ι R} (hσ : σᴴ = -σ) :
    ∃ a a', a ≠ a' ∧ ∃ u, w374764 σ (d a) (d a') u := by
  choose γ g s s' h₁ h₂ h₃ h₄ k k' hk hγ using fun a => w807944 (hd a) hσ
  obtain ⟨a, a', ha, v, w573381⟩ := h.w256751 (fun a => by rw [hd]; omega) h₁ h₂ h₃ h₄
  refine ⟨a, a', ha, _, w573381, k a, k' a, v.toRows₂, hk a, ?_⟩
  rw [← Matrix.mul_assoc, hγ, ← fromRows_toRows v, fromBlocks_mul_fromRows]
  simp only [toRows₁_fromRows, toRows₂_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
    Matrix.smul_mul]

end w588922

namespace w588922

open Module

variable {M P : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [AddCommGroup P]
    [Module.Free ℤ P]
  [Module.Finite ℤ P] {d d' : ℕ}

theorem w897663 {B : M →+ M →+ ℤ} (hB : ∀ x, B x x = 0 → x = 0) {U U' : M →+ M}
    (adj : ∀ x y, B (U x) y = B x (U' y)) {m : ℕ} (hm : m ≠ 0) (hU : ∀ x, U' (U x) = m • x) :
    U.range.index ^ 2 = m ^ finrank ℤ M := by
  classical
  let b := Free.chooseBasis ℤ M
  let β : LinearMap.BilinForm ℤ M :=
    LinearMap.mk₂ ℤ (fun x y => B x y) (by simp) (by simp) (by simp) (by simp)
  have hβ : (LinearMap.toMatrix₂ b b β).det ≠ 0 :=
    (LinearMap.separatingLeft_iff_det_ne_zero b).1 fun x hx => hB x (hx x)
  have h1 : β.compLeft U.toIntLinearMap = β.compRight U'.toIntLinearMap :=
    LinearMap.ext₂ fun x y => adj x y
  have h2 := congrArg (fun γ => (LinearMap.BilinForm.toMatrix b γ).det) h1
  simp only [LinearMap.BilinForm.toMatrix_compLeft, LinearMap.BilinForm.toMatrix_compRight,
    Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix] at h2
  have h3 : LinearMap.det U.toIntLinearMap = LinearMap.det U'.toIntLinearMap :=
    mul_right_cancel₀ hβ (h2.trans (mul_comm _ _))
  have h4 : U'.toIntLinearMap ∘ₗ U.toIntLinearMap = (m : ℤ) • LinearMap.id :=
    LinearMap.ext fun x => by simp [hU]
  have h5 := congrArg LinearMap.det h4
  rw [LinearMap.det_comp, ← h3, LinearMap.det_smul, LinearMap.det_id, mul_one, ← sq] at h5
  have inj : Function.Injective U := (injective_iff_map_eq_zero U).2 fun x hx => by
    have := hU x
    rw [hx, map_zero, eq_comm, ← natCast_zsmul, smul_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.2 hm)
  have w911673 : (LinearMap.det U.toIntLinearMap).natAbs = U.range.index :=
    Submodule.natAbs_det_equiv U.range.toIntSubmodule (AddMonoidHom.ofInjective inj)
  rw [← w911673, ← Int.natAbs_pow, h5, Int.natAbs_pow, Int.natAbs_natCast]

theorem w303945 (hr : finrank ℤ M = 2 * finrank ℤ P) (hd : d ≠ 0) (hc : d.Coprime d')
    {H : AddSubgroup M}
    (hi : H.index ∣ (d * d') ^ finrank ℤ P) (hH : ∀ x, d • x ∈ H) (p : M →+ P)
    (inj : ∀ v ∈ H, (∃ n, p v = d • n) → ∃ x, v = d • x) (y : P) :
      ∃ v ∈ H, ∃ n, p v = y + d • n := by
  let D := (nsmulAddMonoidHom (α := M) d).range
  let E := (nsmulAddMonoidHom (α := P) d).range
  have hD : D.index = d ^ finrank ℤ P * d ^ finrank ℤ P := by
    rw [AddSubgroup.index_range_nsmul, hr, two_mul, pow_add]
  have hE : Nat.card (P ⧸ E) = d ^ finrank ℤ P := AddSubgroup.index_range_nsmul P d
  have d0 : 0 < d ^ finrank ℤ P := pow_pos (Nat.pos_of_ne_zero hd) _
  have fin : Finite (P ⧸ E) := Nat.finite_of_card_ne_zero (hE ▸ d0.ne')
  have le : D ≤ H := by
    rintro _ ⟨x, rfl⟩
    exact hH x
  have h1 : H.index ∣ d ^ finrank ℤ P := by
    rw [mul_pow] at hi
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ hi
    refine Nat.Coprime.coprime_dvd_left (hD ▸ AddSubgroup.index_dvd_of_le le) ?_
    rw [← pow_add]
    exact hc.pow _ _
  let f : H →+ P ⧸ E := ((QuotientAddGroup.mk' E).comp p).comp H.subtype
  have hk : f.ker = D.addSubgroupOf H := by
    ext ⟨v, w573381⟩
    refine (QuotientAddGroup.eq_zero_iff (p v)).trans ⟨fun ⟨n, hn⟩ => ?_, fun ⟨x, hx⟩ => ⟨p x, ?_⟩⟩
    · exact (inj v w573381 ⟨n, hn.symm⟩).imp fun x hx => hx.symm
    · exact (map_nsmul p d x).symm.trans (congrArg p hx)
  have h2 : Nat.card f.range * H.index = d ^ finrank ℤ P * d ^ finrank ℤ P := by
    rw [← AddSubgroup.index_ker, hk, ← hD]
    exact AddSubgroup.relIndex_mul_index le
  have top : f.range = ⊤ := AddSubgroup.eq_top_of_le_card _ (by
    rw [hE]
    refine Nat.le_of_mul_le_mul_right (h2.ge.trans ?_) d0
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd d0 h1))
  obtain ⟨⟨v, w573381⟩, e⟩ := AddMonoidHom.range_eq_top.1 top (y : P ⧸ E)
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.1 e.symm
  exact ⟨v, w573381, n, (eq_neg_add_iff_add_eq.1 hn).symm⟩

end w588922

namespace w588922

open Matrix Module

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : R →+ ℤ}
    {N d d' : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem w479928.v479103 (hτ : w479928 τ) (x : R) : 0 ≤ τ (star x * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hτ.pos x hx).le

private theorem w787703 [Module.Free ℤ R] [Module.Finite ℤ R] (hτ : w479928 τ)
    {m : ℕ} (hm : m ≠ 0)
    {u : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (hu : uᴴ * u = m • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R)) :
    (AddMonoidHom.mk' (u *ᵥ ·) (mulVec_add u)).range.index = m ^ finrank ℤ (ι → R) := by
  let B : (ι ⊕ ι → R) →+ (ι ⊕ ι → R) →+ ℤ :=
    .mk' (fun x => .mk' (fun y => τ (star x ⬝ᵥ y)) fun y z => by
      rw [dotProduct_add, map_add]) fun x y => by
      ext z
      simp [star_add, add_dotProduct]
  have hB : ∀ x, B x x = 0 → x = 0 := fun x hx => by
    have h1 : ∑ a, τ (star (x a) * x a) = 0 := by
      rw [← map_sum]
      exact hx
    funext a
    by_contra h0
    exact (hτ.pos _ h0).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      hτ.v479103 (x b)).1 h1 a (Finset.mem_univ a))
  have h := w897663 hB (U := .mk' (u *ᵥ ·) (mulVec_add u)) (U' :=
    .mk' (uᴴ *ᵥ ·) (mulVec_add uᴴ))
    (fun x y => by
      change τ (star (u *ᵥ x) ⬝ᵥ y) = τ (star x ⬝ᵥ uᴴ *ᵥ y)
      rw [star_mulVec, dotProduct_mulVec]) hm
    (fun x => by
      change uᴴ *ᵥ u *ᵥ x = m • x
      rw [mulVec_mulVec, hu, smul_mulVec, one_mulVec])
  have hr : finrank ℤ (ι ⊕ ι → R) = finrank ℤ (ι → R) * 2 := by
    simp [finrank_pi_fintype, add_mul, mul_two]
  rw [hr, pow_mul] at h
  exact Nat.pow_left_injective two_ne_zero h

private def v076777 (S : StarSubalgebra ℤ R) (β : Matrix ι ι R) (d : ℕ) :
    AddSubgroup (ι ⊕ ι → S) where
  carrier := {v | ∃ w : ι → R, ∀ i, (v (.inr i) : R) = ∑ j, β i j * v (.inl j) + d • w i}
  zero_mem' := ⟨0, fun i => by simp⟩
  add_mem' := fun ⟨w, hw⟩ ⟨w', hw'⟩ => ⟨w + w', fun i => by
    simp only [Pi.add_apply, AddMemClass.coe_add, hw, hw', mul_add, Finset.sum_add_distrib,
      smul_add]
    abel⟩
  neg_mem' := fun ⟨w, hw⟩ => ⟨-w, fun i => by
    simp only [Pi.neg_apply, NegMemClass.coe_neg, hw, mul_neg, Finset.sum_neg_distrib, smul_neg]
    abel⟩

theorem w374764.w168708 [Module.Free ℤ R] [Module.Finite ℤ R] (hτ : w479928 τ)
    (S : StarSubalgebra ℤ R)
    (hS : ∀ x, d • x ∈ S → x ∈ S) (hd : d ≠ 0) (hd' : d' ≠ 0) (hc : d.Coprime d') {β : Matrix ι ι R}
    {u : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (h : w374764 β d d' u) (hu : ∀ i k, u i k ∈ S) (i k : ι) :
    ∃ y, β i k - d • y ∈ S := by
  obtain ⟨hm, c, c', w, hcc, hw⟩ := h
  let ε : S →ₗ[ℤ] R := S.subtype.toAddMonoidHom.toIntLinearMap
  have hε : Function.Injective ε := Subtype.val_injective
  have : Module.Finite ℤ S := Module.Finite.of_injective ε hε
  have : Module.IsTorsionFree ℤ S := hε.moduleIsTorsionFree ε ε.map_smul
  have hτ' : w479928 (τ.comp ε.toAddMonoidHom) :=
    ⟨fun x y => hτ.comm x y, fun x hx => hτ.pos x fun h0 => hx (Subtype.ext h0), fun x y =>
      hτ.mul_le x y⟩
  let u' : Matrix (ι ⊕ ι) (ι ⊕ ι) S := .of fun a b => ⟨u a b, hu a b⟩
  have hu' : u'ᴴ * u' = (d * d') • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) S) := by
    ext a b
    have := congrFun (congrFun hm a) b
    simp only [mul_apply, conjTranspose_apply, Matrix.smul_apply, one_apply] at this ⊢
    split_ifs at this ⊢ <;> simpa [u'] using this
  let K : (ι ⊕ ι → S) →+ (ι ⊕ ι → S) := .mk' (c.map (Int.cast : ℤ → S) *ᵥ ·) (mulVec_add _)
  have hK : Function.Surjective K := fun v => ⟨c'.map (Int.cast : ℤ → S) *ᵥ v, by
    change c.map (Int.castRingHom S) *ᵥ c'.map (Int.castRingHom S) *ᵥ v = v
    rw [mulVec_mulVec, ← Matrix.map_mul, mul_eq_one_comm.1 hcc,
      Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec]⟩
  have hle : (AddMonoidHom.mk' (u' *ᵥ ·) (mulVec_add u')).range ≤ (v076777 S β d).comap K := by
    rintro _ ⟨x, rfl⟩
    have hx : ∀ a, (K (u' *ᵥ x) a : R) = ∑ l, (c.map (Int.cast : ℤ → R) * u) a l * x l :=
      fun a => by
      change ((c.map (Int.cast : ℤ → S) *ᵥ u' *ᵥ x) a : R) = _
      rw [mulVec_mulVec]
      simp [mulVec, dotProduct, mul_apply, u']
    refine ⟨fun i => ∑ l, w i l * x l, fun i => ?_⟩
    have hi : ∀ l, (c.map (Int.cast : ℤ → R) * u) (.inr i) l =
        ∑ j, β i j * (c.map (Int.cast : ℤ → R) * u) (.inl j) l + d • w i l :=
          fun l => congrFun (congrFun hw i) l
    change (K (u' *ᵥ x) (.inr i) : R) = ∑ j, β i j * K (u' *ᵥ x) (.inl j) + d • ∑ l, w i l * x l
    simp only [hx, hi, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      Finset.smul_sum, smul_mul_assoc,
      mul_assoc]
    rw [Finset.sum_comm]
  have hi := AddSubgroup.index_dvd_of_le hle
  rw [AddSubgroup.index_comap_of_surjective _ hK,
    w787703 hτ' (mul_ne_zero hd hd') hu'] at hi
  obtain ⟨v, ⟨z, hz⟩, n, hn⟩ := w303945 (M := ι ⊕ ι → S) (P := ι → S)
    (by simp [finrank_pi_fintype, add_mul, two_mul]) hd hc hi
    (fun x => ⟨fun i => x (.inr i) - ∑ j, β i j * x (.inl j), fun i => by
      simp only [Pi.smul_apply, AddSubmonoidClass.coe_nsmul, mul_smul_comm, smul_sub,
        Finset.smul_sum,
        add_sub_cancel]⟩)
    (.mk' (fun v => v ∘ Sum.inl) fun _ _ => rfl)
    (fun v ⟨z, hz⟩ ⟨n, hn⟩ => by
      have hn' : ∀ j, v (.inl j) = d • n j := congrFun hn
      have hz' : ∀ i, (v (.inr i) : R) = d • (∑ j, β i j * n j + z i) := fun i => by
        simp only [hz, hn', AddSubmonoidClass.coe_nsmul, mul_smul_comm, smul_add, Finset.smul_sum]
      refine ⟨Sum.elim n fun i => ⟨_, hS _ (hz' i ▸ (v (.inr i)).2)⟩, funext fun a => ?_⟩
      rcases a with j | i
      · exact hn' j
      · exact Subtype.ext (hz' i))
    (Pi.single k 1)
  have hn' : ∀ j, (v (.inl j) : R) = (if j = k then 1 else 0) + d • (n j : R) := fun j => by
    have : v (.inl j) = (Pi.single k 1 : ι → S) j + d • n j := congrFun hn j
    rw [this, Pi.single_apply]
    split_ifs <;> simp
  refine ⟨-(∑ j, β i j * n j + z i), ?_⟩
  convert (v (.inr i)).2 using 1
  simp only [hz, hn', mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_smul_comm, smul_neg, smul_add, Finset.smul_sum, sub_neg_eq_add,
      add_assoc]

theorem w374764.w512830 (hτ : w479928 τ) {β : Matrix ι ι R} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (h : w374764 β d d' u)
    (i k : ι ⊕ ι) : τ (star (u i k) * u i k) ≤ (d * d' : ℕ) * τ 1 := by
  have h1 : ∑ a, τ (star (u a k) * u a k) = (d * d' : ℕ) * τ 1 := by
    have := congrArg τ (congrFun (congrFun h.1 k) k)
    rwa [mul_apply, map_sum, Matrix.smul_apply, one_apply_eq, map_nsmul, nsmul_eq_mul] at this
  rw [← h1]
  exact Finset.single_le_sum (fun a _ => hτ.v479103 (u a k)) (Finset.mem_univ i)

end w588922
