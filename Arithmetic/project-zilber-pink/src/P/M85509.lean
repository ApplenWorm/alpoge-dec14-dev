import P.M82344
import P.M25747
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w581521.L w581521.w260135
open Lie (w059037)
section
variable {n : ℕ} {ι : Type} (ρ : w295602 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {U : w508236 n} {L : w148367 n}
def w541791 (K : Type) [Field K] [CharZero K] : w295602 n K →ₗ[K] Matrix ι ι K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
theorem w356792 (K : Type) [Field K] [CharZero K] (x : w295602 n ℚ) : w541791 ρ K (fun i => x i) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [w541791, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w691505 (x : w295602 n ℚ) : w541791 ρ ℝ (w729349 x) = (ρ x).map Rat.cast := w356792 ρ ℝ x
theorem w509512 (x : w295602 n ℝ) : w541791 ρ ℂ (v337716 x) = (w541791 ρ ℝ x).map ofReal := by
  ext a b; simp [w541791, Fintype.linearCombination_apply, Matrix.sum_apply, v337716]
theorem w572096 (x : w295602 n ℚ) : v337716 (w729349 x) = fun i => (x i : ℂ) := funext fun _ => ofReal_ratCast _
theorem w318149 {x : w295602 n ℝ} : v337716 x ∈ v015092 U ↔ x ∈ w398963 U :=
  ⟨fun h => w990276.2 fun φ => w101330.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
    fun h => w101330.2 fun φ => w990276.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem w121806 {W : Submodule ℂ (w295602 n ℂ)} (h : ∀ x ∈ U, v337716 (w729349 x) ∈ W) : v015092 U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem w125576 (τ : ℂ ≃+* ℂ) {x : w295602 n ℂ} (h : x ∈ v015092 U) : τ ∘ x ∈ v015092 U :=
  w101330.2 fun φ => w101330.1 h (φ ∘ₗ τ.toAddMonoidHom.toRatLinearMap)
theorem w638486 (τ : ℂ ≃+* ℂ) (x y : w295602 n ℂ) : τ ∘ w059037 L ℂ x y = w059037 L ℂ (τ ∘ x) (τ ∘ y) := funext fun i => by
  simp [w059037, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem w807479 (u v : w295602 n ℝ) : v337716 (ad L ℝ u *ᵥ v) = w059037 L ℂ (v337716 u) (v337716 v) := by rw [w059037, w108612, w801708]
theorem w273497 {s : Set (w295602 n ℂ)} {W : Submodule ℂ (w295602 n ℂ)} (h : ∀ x ∈ s, ∀ y ∈ s, w059037 L ℂ x y ∈ W) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, w059037 L ℂ x y ∈ W := fun x a y b => by
  induction a using Submodule.span_induction with
  | mem x a => exact Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin).2 (fun z c => h x a z c) b
  | zero => rw [w059037, w611040, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ p q => rw [w059037, w512220, add_mulVec]; exact add_mem p q
  | smul c _ _ p => rw [w059037, w758509, smul_mulVec]; exact W.smul_mem c p
end
variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n}
theorem w181186 (h : D.Sub U) : Lie.Sub D.L (v015092 U) := w273497 (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← w807479, w412362]; exact w318149.2 (w663332 (h x a z b)))
theorem w841394 {z : w295602 D.n ℂ} {s : ℂ} (s1 : s * s = 1) (h : D.w046811 y *ᵥ z = (I * s) • z) : D.v132842 y *ᵥ z = z ∨ D.pm y *ᵥ z = z := by
  refine (mul_self_eq_one_iff.1 s1).imp (fun e => ?_) fun e => ?_ <;> subst e <;>
    simp only [w063846.v132842, w063846.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul] <;>
    match_scalars <;> linear_combination -I_mul_I

section
variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {P : Type} [Ring P] [Algebra ℂ P]
  (j : w295602 D.n ℂ →ₗ[ℂ] P) (T : (ℂ ≃+* ℂ) → P →+* P) (T1 : ∀ τ x, T τ (j x) = j (τ ∘ x)) (t : D.v970510 U y)
  (hb : ∀ x ∈ v015092 U, ∀ z ∈ v015092 U, j (w059037 D.L ℂ x z) = j x * j z - j z * j x)
  (hs : ∀ x ∈ v015092 U, D.v132842 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → j x ^ 2 = 0)
include fx T1 t hb hs
theorem w487729 : v015092 U = Submodule.span ℂ {x ∈ v015092 U | j x ^ 2 = 0} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ a => a.1)
  generalize e : Submodule.span ℂ {x ∈ v015092 U | j x ^ 2 = 0} = W
  have m : ∀ x ∈ v015092 U, j x ^ 2 = 0 → x ∈ W := fun x a b => e ▸ Submodule.subset_span ⟨a, b⟩
  have s := w181186 t.1.2.1
  have a1 : ∀ x ∈ v015092 U, j x ^ 2 = 0 → ∀ z ∈ v015092 U, j z ^ 2 = 0 →
      z + w059037 D.L ℂ x z + (2 : ℂ)⁻¹ • w059037 D.L ℂ x (w059037 D.L ℂ x z) ∈ W := fun x a b z c d => by
    refine m _ (add_mem (add_mem c (s x a z c)) (Submodule.smul_mem _ _ (s x a _ (s x a z c)))) ?_
    rw [map_add, map_add, map_smul, hb x a _ (s x a z c), hb x a z c]
    generalize j x = X, j z = Z at b d
    rw [show X * (X * Z - Z * X) - (X * Z - Z * X) * X = (2 : ℂ) • -(X * Z * X) by
      rw [two_smul]; linear_combination (norm := noncomm_ring) b * Z + Z * b, inv_smul_smul₀ two_ne_zero]
    linear_combination (norm := noncomm_ring) (1 + X) * d * (1 - X) - (1 + X) * Z * b * Z * (1 - X)
  have w : Lie.Sub D.L W := fun x a z b => w273497 (by
    rintro x ⟨a, b⟩ z ⟨c, d⟩
    have := W.smul_mem 2⁻¹ (sub_mem (a1 x a b z c d) (a1 (-x) (neg_mem a) (by rw [map_neg, neg_sq, b]) z c d))
    simp only [w059037, w846479, neg_mulVec, mulVec_neg, neg_neg] at this ⊢
    convert this using 1; module) x (e ▸ a) z (e ▸ b)
  obtain ⟨U', u⟩ : ∃ U' : w508236 D.n, ∀ x, x ∈ U' ↔ v337716 (w729349 x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [w572096]; rfl⟩
  have d : W ≤ v015092 U' := v467982 fx (fun τ x a => by
    rw [← e] at a
    induction a using Submodule.span_induction with
    | mem x a => exact m _ (w125576 τ a.1) (by rw [← T1, ← map_pow, a.2, map_zero])
    | zero => rw [show τ ∘ (0 : w295602 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ a b => exact (show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _) ▸ add_mem a b
    | smul c x _ a => exact (show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _) ▸ W.smul_mem _ a)
    fun q a => by rw [← w572096] at a ⊢; exact w318149.2 (w663332 ((u q).2 a))
  refine w121806 fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => w318149.1 (d ?_)) a)
  · rw [← w412362, w807479]; exact w _ ((u x).1 a) _ ((u z).1 b)
  have k : ∀ s : ℂ, s * s = 1 → v337716 x - (I * s) • v337716 (ad D.L ℝ y *ᵥ x) ∈ W := fun s s1 => by
    have c := sub_mem (w318149.2 a.1) (Submodule.smul_mem _ (I * s) (w318149.2 (w922871 t.1.2.2 x a.1)))
    refine m _ c (hs _ c (w841394 s1 ?_))
    rw [w063846.w046811, mulVec_sub, mulVec_smul, w108612, ← w801708, ← w801708, w769347 t.1.1 a.2,
      show v337716 (-x) = -v337716 x from funext fun _ => ofReal_neg _]
    match_scalars
    · linear_combination s * s * I_mul_I - s1
    · ring
  convert W.smul_mem 2⁻¹ (add_mem (k 1 (one_mul 1)) (k (-1) (by simp))) using 1; module
theorem w722437 (w074002 : ∀ τ (c : ℂ) a, T τ (c • a) = τ c • T τ a) : ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : w295602 D.n ℚ →ₗ[ℚ] w427199 m ℚ)
    (v₀ : Fin m → ℂ) (Λ : Algebra.adjoin ℂ (j '' v015092 U) →ₐ[ℂ] w427199 m ℂ), Function.Bijective (fun a => Λ a *ᵥ v₀) ∧
      ∀ x (h : x ∈ v015092 U), w541791 ρ ℂ x = Λ ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := by
  classical
  obtain ⟨s, s1, s2, w624511⟩ := exists_linearIndependent ℂ {x ∈ v015092 U | j x ^ 2 = 0}
  rw [← w487729 fx j T T1 t hb hs] at s2
  have := w624511.setFinite.fintype
  have k : Fintype.card s ≤ D.n := by simpa using w624511.fintype_card_le_finrank
  have w541482 : ∀ x ∈ v015092 U, j x ∈ Submodule.span ℂ (Set.range fun i : s => j i) := fun x a => by
    rw [← Set.image_eq_range, ← Submodule.map_span, s2]; exact ⟨x, a, rfl⟩
  have le : (Algebra.adjoin ℂ (j '' v015092 U)).toSubmodule ≤ _ := fun a h => w020471 (x := fun i : s => j i) (e := 1)
    (fun i l => by rw [← hb _ (s1 i.2).1 _ (s1 l.2).1]; exact w541482 _ (w181186 t.1.2.1 _ (s1 i.2).1 _ (s1 l.2).1))
    (fun i => by rw [(s1 i.2).2]; exact zero_mem _)
    (Algebra.adjoin_le (by rintro _ ⟨x, a, rfl⟩; exact Algebra.span_le_adjoin _ _ (w541482 x a)) h)
  have w085608 := Module.Finite.span_of_finite ℂ (Set.finite_range fun f : Fin (Fintype.card s * 1) → Option s =>
    (List.ofFn fun l => (f l).elim 1 fun i : s => j i).prod)
  have : FiniteDimensional ℂ (Algebra.adjoin ℂ (j '' v015092 U)) := Submodule.finiteDimensional_of_le le
  have rk : Module.finrank ℂ (Algebra.adjoin ℂ (j '' v015092 U)) ≤ (D.n + 1) ^ D.n :=
    ((Submodule.finrank_mono le).trans (finrank_range_le_card _)).trans (by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, mul_one]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k))
  have q : ∀ τ x, T τ (j (v337716 (w729349 x))) = j (v337716 (w729349 x)) := fun τ x => by
    rw [T1, w572096]; congr 1; exact funext fun _ => map_ratCast τ _
  let j' : v015092 U →ₗ[ℂ] Algebra.adjoin ℂ (j '' v015092 U) := (j ∘ₗ (v015092 U).subtype).codRestrict
    (Algebra.adjoin ℂ (j '' v015092 U)).toSubmodule fun x => Algebra.subset_adjoin ⟨x, x.2, rfl⟩
  obtain ⟨R, hR⟩ := j'.exists_extend
  replace hR : ∀ x (h : x ∈ v015092 U), R x = ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := fun x h => LinearMap.congr_fun hR ⟨x, h⟩
  obtain ⟨F, f1, f2, w207706⟩ := exists_linearIndependent ℂ {a : Algebra.adjoin ℂ (j '' v015092 U) | ∀ τ, T τ a = a}
  have top : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : F → _)) := by
    rw [Subtype.range_coe, f2]
    have g : ∀ a : Algebra.adjoin ℂ (j '' v015092 U), (∀ τ, T τ a = a) →
      a ∈ Submodule.span ℂ {a : Algebra.adjoin ℂ (j '' v015092 U) | ∀ τ, T τ a = a} := fun a h => Submodule.subset_span h
    rintro ⟨a, h⟩ -
    induction h using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨x, h, rfl⟩ := h
      rw [← hR x h]
      refine Submodule.mem_comap.1 (w121806 (fun x a => Submodule.mem_comap.2 (g _ fun τ => ?_)) h)
      rw [hR _ (w318149.2 (w663332 a))]; exact q τ x
    | algebraMap r =>
      have := Submodule.smul_mem _ r (g 1 fun τ => map_one (T τ))
      rwa [← Algebra.algebraMap_eq_smul_one] at this
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b =>
      have := Submodule.mul_mem_mul a b
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, c, b, d, rfl⟩ τ
      exact (map_mul (T τ) _ _).trans (congrArg₂ _ (c τ) (d τ))
  have := w207706.setFinite.fintype
  obtain ⟨b, w747348⟩ : ∃ b : Module.Basis (Fin (Fintype.card F)) ℂ (Algebra.adjoin ℂ (j '' v015092 U)), ∀ i τ, T τ (b i) = b i :=
    ⟨(Module.Basis.mk w207706 top).reindex (Fintype.equivFin F), fun i => by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact f1 (Subtype.prop _)⟩
  have w022064 : ∀ a : Algebra.adjoin ℂ (j '' v015092 U), (∀ τ, T τ a = a) → ∀ i, ∃ r : ℚ, (r : ℂ) = b.repr a i := fun a h i =>
    fx _ fun τ => by
      have : ∑ i, τ (b.repr a i) • b i = a := Subtype.ext (by
        conv_rhs => rw [← h τ, ← b.sum_repr a]
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, w074002, w747348])
      conv_rhs => rw [← this, b.repr_sum_self]
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  refine ⟨_, w207706.fintype_card_le_finrank.trans rk, φ.mapMatrix ∘ₗ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R).restrictScalars ℚ ∘ₗ
    (Algebra.linearMap ℚ ℂ).compLeft _, b.repr 1, Algebra.leftMulMatrix b, ?_, fun x h => ?_⟩
  · simp only [Algebra.leftMulMatrix_mulVec_repr, mul_one]; exact b.equivFun.bijective
  rw [← hR x h]
  refine w121806 (W := LinearMap.eqLocus _ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R)) (fun x a => ?_) h
  rw [LinearMap.mem_eqLocus, w572096, w356792]
  ext r s
  change (φ (Algebra.leftMulMatrix b (R fun i => x i) r s) : ℂ) = Algebra.leftMulMatrix b (R fun i => x i) r s
  obtain ⟨c, e⟩ := w022064 (R (v337716 (w729349 x)) * b s) (fun τ => by
    rw [hR _ (w318149.2 (w663332 a))]; exact (map_mul (T τ) _ _).trans (congrArg₂ _ (q τ x) (w747348 s τ))) r
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← w572096, ← e]
  exact congrArg _ (LinearMap.congr_fun hφ c)
end

def w731930 {m : ℕ} (τ : ℂ ≃+* ℂ) (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ) : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ where
  toFun x := τ.symm.mapMatrix (σ (τ ∘ x))
  map_add' x z := by rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, map_add, map_add]
  map_smul' c x := by
    rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, map_smul]; ext; simp
theorem w909379 {m : ℕ} (τ : ℂ ≃+* ℂ) {σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ} (h : w060384 y U σ) : w060384 y U (w731930 τ σ) := fun x a =>
  ⟨fun z b => by
    change τ.symm.mapMatrix (σ (τ ∘ _)) = _
    rw [w638486, (h _ (w125576 τ a)).1 _ (w125576 τ b), map_sub, map_mul, map_mul]; rfl, fun p τ' => by
    change τ.symm.mapMatrix (σ ((τ'.trans τ) ∘ x)) ^ 2 = 0
    rw [← map_pow, (h x a).2 p, map_zero]⟩
theorem v003294 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.v970510 U y) :
    ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : w295602 D.n ℚ →ₗ[ℚ] w427199 m ℚ) (v₀ : Fin m → ℂ), w060384 y U (w541791 ρ ℂ) ∧
      Set.BijOn (fun A : w427199 m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (w541791 ρ ℂ '' v015092 U)) Set.univ ∧
      ∀ m' (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m' ℂ), w060384 y U σ →
        ∃ f : Algebra.adjoin ℂ (w541791 ρ ℂ '' v015092 U) →ₐ[ℂ] w427199 m' ℂ, ∀ x (h : x ∈ v015092 U), f ⟨_, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ = σ x := by
  let S := Σ m, {σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ // w060384 y U σ}
  let j : w295602 D.n ℂ →ₗ[ℂ] ∀ s : S, w427199 s.1 ℂ := LinearMap.pi fun s => s.2.1
  have hb : ∀ x ∈ v015092 U, ∀ z ∈ v015092 U, j (w059037 D.L ℂ x z) = j x * j z - j z * j x := fun x a z b =>
    funext fun s => (s.2.2 x a).1 z b
  obtain ⟨m, hm, ρ, v₀, Λ, l1, w079641⟩ := w722437 fx j (fun τ => RingHom.pi fun s => τ.toRingHom.mapMatrix.comp
      (Pi.evalRingHom (fun s : S => w427199 s.1 ℂ) ⟨s.1, w731930 τ s.2.1, w909379 τ s.2.2⟩))
    (fun τ x => funext fun s => Matrix.ext fun _ _ => τ.apply_symm_apply _) t hb
    (fun x a p => funext fun s => (s.2.2 x a).2 p (.refl ℂ)) fun τ c a => funext fun s => Matrix.ext fun _ _ => map_mul τ _ _
  have i : Function.Injective Λ := fun a b e => l1.1 (congrArg (· *ᵥ v₀) e)
  have e : Algebra.adjoin ℂ (w541791 ρ ℂ '' v015092 U) = Λ.range := by
    rw [← Algebra.map_top, ← Algebra.adjoin_adjoin_coe_preimage, AlgHom.map_adjoin]
    congr 1; ext A
    exact ⟨fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, (w079641 x a).symm.trans b⟩,
      fun ⟨_, ⟨x, a, b⟩, c⟩ => ⟨x, a, (w079641 x a).trans ((congrArg Λ (Subtype.ext b)).trans c)⟩⟩
  refine ⟨m, hm, ρ, v₀, fun x a => ⟨fun z b => ?_, fun p τ => ?_⟩, ?_, fun m' σ h => ⟨((Pi.evalAlgHom ℂ (fun s : S => w427199 s.1 ℂ)
    ⟨m', σ, h⟩).comp (Subalgebra.val _)).comp ((AlgEquiv.ofInjective Λ i).symm.toAlgHom.comp (Subalgebra.inclusion e.le)),
    fun x a => ?_⟩⟩
  · rw [w079641 x a, w079641 z b, w079641 _ (w181186 t.1.2.1 x a z b), ← map_mul, ← map_mul, ← map_sub]
    exact congrArg Λ (Subtype.ext (hb x a z b))
  · rw [w079641 _ (w125576 τ a), ← map_pow, ← map_zero Λ]
    exact congrArg Λ (Subtype.ext (funext fun s => (s.2.2 x a).2 p τ))
  · rw [e]
    refine ⟨fun _ _ => trivial, ?_, fun v _ => ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h; exact congrArg Λ (l1.1 h)
    · obtain ⟨a, h⟩ := l1.2 v; exact ⟨_, ⟨a, rfl⟩, h⟩
  · exact congrArg (fun a : Algebra.adjoin ℂ (j '' v015092 U) => a.1 ⟨m', σ, h⟩)
      ((AlgEquiv.ofInjective Λ i).symm_apply_eq.2 (Subtype.ext (w079641 x a) :
        Subalgebra.inclusion e.le ⟨_, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩ = AlgEquiv.ofInjective Λ i ⟨j x, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩))

end w581521.w418758
