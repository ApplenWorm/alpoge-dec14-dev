import P.M48663
import P.M00977
import P.M78420
import P.M94398

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix Complex w581521.Lie w581521.L w581521.Top w581521.Top.U
open scoped ComplexOrder
variable {n r : ℕ} {L : w148367 n} {J : w295602 n ℝ} {E : w559729} {A : Matrix (Fin r) (Fin r) ℤ}

structure v208099 (L : w148367 n) (J : w295602 n ℝ) (E : w559729) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ
  h : ι → ℂ
  lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  tr : ∀ x, (ρ x).trace = 0
  w536605 : ∀ k p q, ρ (Pi.single k 1) p q ∈ E
  hm : ∀ p, h p ∈ E ∧ star (h p) = h p
  w313531 : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x : w295602 n ℂ, (∀ σ : ℂ ≃+* ℂ, ρ (σ ∘ x) = 0) → x = 0
  w375690 : ∀ σ : ℂ ≃+* ℂ, ∃ (a η : ℝ) (ε : ι → ℝ), η ≠ 0 ∧ (∀ p, (ε p = 1 ∨ ε p = -1) ∧ 0 < η * ε p * (σ (h p)).re) ∧
    (2 : ℂ) • (ρ (σ.symm ∘ v337716 J)).map σ = diagonal fun p => I * (a + ε p)

def G (_ : w148367 n) := w295602 n ℂ
instance : LieRing (G L) := w797567 L ℂ
instance : LieAlgebra ℂ (G L) := la L ℂ
instance : FiniteDimensional ℂ (G L) := inferInstanceAs (FiniteDimensional ℂ (w295602 n ℂ))
variable (L) in
def w628957 : G L →ₛₗ[starRingEnd ℂ] G L := (starLinearEquiv ℂ : w295602 n ℂ ≃ₗ⋆[ℂ] w295602 n ℂ).toLinearMap
section
variable (σ : ℂ ≃+* ℂ) (x z : w295602 n ℂ)
theorem w059512 : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem w287225 (c : ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem w445960 : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem w229302 : σ.symm ∘ σ ∘ x = x := funext fun _ => σ.symm_apply_apply _
theorem v356608 : σ ∘ (0 : w295602 n ℂ) = 0 := funext fun _ => map_zero σ
theorem w503331 (y : w295602 n ℝ) : star (v337716 y) = v337716 y := funext fun _ => conj_ofReal _
variable {σ x z} in
theorem w223442 {l : ℂ} (h : ad L ℂ x *ᵥ σ ∘ z = l • σ ∘ z) : ad L ℂ (σ.symm ∘ x) *ᵥ z = σ.symm l • z := by
  simpa only [w059512, w287225, w229302] using congrArg (σ.symm ∘ ·) h
end
theorem w457624 (x y : G L) : w628957 L ⁅x, y⁆ = ⁅w628957 L x, w628957 L y⁆ := w059512 starRingAut x y
theorem w533836 (x : G L) : w628957 L (w628957 L x) = x := star_star (R := w295602 n ℂ) x
theorem w771953 (h : w661643 A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  obtain ⟨v, a, b⟩ := exists_vecMul_eq_zero_iff.2 z
  have := p.dotProduct_mulVec_pos a
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, b, zero_dotProduct] at this
  exact this.false
theorem w552020 {ι : Type} [Finite ι] {ν : ι → ℤ} (h : ∀ p q, ν p - ν q ≤ 1) : ∃ k, ∀ p, ν p = k ∨ ν p = k + 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  · obtain ⟨q, a⟩ := Finite.exists_min ν
    exact ⟨ν q, fun p => by have := a p; have := h p q; omega⟩
theorem w783970 (φ : ℂ →ₗ[E] ℂ) {κ : Type} [Fintype κ] {a : κ → ℂ} (h : ∀ k, a k ∈ E) (x : κ → ℂ) :
    φ (∑ k, a k * x k) = ∑ k, a k * φ (x k) :=
  (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => φ.map_smul ⟨_, h k⟩ _)
theorem w194913 (φ : ℂ →ₗ[E] ℂ) {y : w295602 n ℂ} (h : ∀ k, y k ∈ E) (x : w295602 n ℂ) : φ ∘ (ad L ℂ y *ᵥ x) = ad L ℂ y *ᵥ φ ∘ x :=
  funext fun i => w783970 φ (fun j => by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)) x
theorem v431237 {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [Finset.prod_insert m, Finset.sum_insert m, ih, zpow_add₀ (by norm_num)]

namespace w369169
variable (P : w290982 L J E A ⊤)
include P
theorem gen (W : Submodule ℂ (w295602 n ℂ)) (a : Lie.Sub L W) (b : ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ P.e i ∈ W) (x) : x ∈ W :=
  P.gen.2 ⟨a, b⟩ (w395428.2 fun _ => trivial)
theorem w879939 (cm : w296332 E) (i) : P.c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (P.mem i).1
  have b : star (P.e i k) = P.c i * P.f i k := congrFun (P.mem i).2.2 k
  rw [eq_div_of_mul_eq (right_ne_zero_of_mul (b ▸ star_ne_zero.2 a)) b.symm]
  exact div_mem (cm.2.2 starRingAut _ ((P.mem i).2.1 k).1).1 ((P.mem i).2.1 k).2
theorem w302158 (cm : w296332 E) (σ : ℂ ≃+* ℂ) (i) : star (σ ∘ P.e i) = σ (P.c i) • σ ∘ P.f i := by
  rw [← w287225, ← (P.mem i).2.2]
  exact funext fun k => (cm.2.2 σ _ ((P.mem i).2.1 k).1).2.symm
theorem w072722 (cm : w296332 E) (σ : ℂ ≃+* ℂ) : (∀ i, σ (P.c i) ≠ 0 ∧ star (σ (P.c i)) = σ (P.c i) ∧
    w628957 L (σ ∘ P.f i) = (σ (P.c i))⁻¹ • σ ∘ P.e i) ∧ v667774 (L := G L) A (fun i => σ ∘ P.e i) fun i => σ ∘ P.f i :=
  v029958 (w628957 L) w457624 w533836 (w302158 P cm σ) P.w133764.1.two (U.w369169.v164908 P σ) (fun i j => by
    have := congrArg (σ ∘ ·) (P.rel i j).1
    simp only [w059037, w059512] at this
    exact this.trans (funext fun k => map_zsmul σ _ _)) fun i j d =>
    (w059512 σ _ _).symm.trans ((congrArg (σ ∘ ·) ((P.rel i j).2 d)).trans (v356608 σ))
theorem v229546 (cm : w296332 E) (σ : ℂ ≃+* ℂ) (i) : ad L ℂ (v337716 J) *ᵥ σ ∘ P.f i = -(I * P.μ σ i) • σ ∘ P.f i :=
  w360115 (w628957 L) w457624 (w302158 P cm σ) (w072722 P cm σ).1 (w503331 J) (by simp) (P.w375690 σ i)
variable (w513829 : J ∈ w715738 L) (cm : w296332 E)
include w513829 cm
theorem top (x : G L) : ∃ y ∈ v657442 (L := G L) P.e P.f, x - y ∈ w684624 (L := G L) P.e P.f := by
  have : LieAlgebra.IsKilling ℂ (G L) := w881889 L ℂ w513829
  have k := P.w001567 (v657442 (L := G L) P.e P.f).toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) (e721402 (L := G L))
  refine w887455 (L := G L) (gen P (v657442 (L := G L) P.e P.f).normalizer.toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) fun σ i =>
    w225675 (L := G L) fun j => ⟨k σ i j, ?_⟩) x
  have s := (w072722 P cm (RingEquiv.refl ℂ)).1
  have := w237953 (w628957 L) w457624 (fun i => (P.mem i).2.2) s (k (σ.trans starRingAut) i j)
  replace this : ad L ℂ (star (star (σ ∘ P.e i))) *ᵥ star (P.e j) ∈ (v657442 (L := G L) P.e P.f).toSubmodule := (w457624 _ _ ▸ this :)
  rw [star_star, (P.mem j).2.2, mulVec_smul] at this
  exact (Submodule.smul_mem_iff _ (s j).1).1 this
theorem v458770 (σ : ℂ ≃+* ℂ) (i) : 0 < (-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i := by
  have q : (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(w825663 L ℂ * (1 + (2 : ℂ) • ad L ℂ (v337716 J) ^ 2)) := by
    rw [w325980, w108612, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
    simp only [map_neg, map_mul, map_add, map_one, map_pow]
  have a := w524161 (w628957 L) w457624 (w302158 P cm σ) (w072722 P cm σ).1 (w072722 P cm σ).2 P.w133764.1.two (U.w369169.v164908 P σ) (w503331 J) (killingForm ℂ (G L))
    (LieModule.traceForm_apply_lie_apply ℂ _ _) (fun (y : w295602 n ℂ) d => by
      have := (q ▸ w444814 w513829.2).dotProduct_mulVec_pos d
      rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] at this
      exact this.trans_eq (congrArg _ (w660132 L ℂ _ _).symm)) (P.w375690 σ i)
  have b := congrArg (· *ᵥ σ ∘ P.e i) (w178239 w513829)
  simp only [pow_three, ← mulVec_mulVec, show ad L ℂ (v337716 J) *ᵥ _ = _ from P.w375690 σ i, mulVec_smul, neg_mulVec, smul_smul,
    ← neg_smul] at b
  have d : ((P.μ σ i * ((P.μ σ i - 1) * (P.μ σ i + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ (U.w369169.v164908 P σ i) b - ((P.μ σ i : ℂ) ^ 3 * (I * I - 1) + P.μ σ i) * I_mul_I
  have := (pos_iff.1 a).1
  simp only [Int.cast_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at d
  rcases d with d | d | d <;> rw [d] at this ⊢ <;> norm_num at this ⊢ <;> simpa using this
end w369169

theorem w348291 {κ : Type} [Fintype κ] {e f : Fin r → w295602 n ℂ} (ρ : w295602 n ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (m : ∀ i, (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ (∀ p q, ρ (e i) p q ∈ E) ∧ ∀ p q, ρ (f i) p q ∈ E)
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ρ x = 0)
    (top : ∀ x : G L, ∃ y ∈ v657442 (L := G L) e f, x - y ∈ w684624 (L := G L) e f) (l p q) : ρ (Pi.single l 1) p q ∈ E := by
  let W : Submodule ℂ (w295602 n ℂ) := ⟨⟨⟨{x | ∀ φ : ℂ →ₗ[E] ℂ, ρ (φ ∘ x) = (ρ x).map φ}, fun {x y} u v φ => by
    rw [map_add, Matrix.map_add _ φ.map_add, ← u, ← v, ← map_add]; exact congrArg ρ (funext fun k => φ.map_add _ _)⟩, fun φ => by
    rw [map_zero, Matrix.map_zero _ φ.map_zero, ← ρ.map_zero]; exact congrArg ρ (funext fun k => φ.map_zero)⟩, fun c x u φ => by
    rw [map_smul]; exact u (φ ∘ₗ LinearMap.mul E ℂ c)⟩
  have k : ∀ y : w295602 n ℂ, (∀ k, y k ∈ E) → (∀ p q, ρ y p q ∈ E) → y ∈ W ∧ ∀ x ∈ W, ad L ℂ y *ᵥ x ∈ W := fun y b c => by
    have u : ∀ φ : ℂ →ₗ[E] ℂ, ∀ v ∈ E, φ v = φ 1 * v := fun φ v m => by
      simpa [mul_comm] using w783970 φ (κ := Unit) (fun _ => m) 1
    refine ⟨fun φ => ((congrArg ρ (funext fun k => u φ _ (b k))).trans (ρ.map_smul (φ 1) y)).trans
      (Matrix.ext fun p q => (u φ _ (c p q)).symm), fun x m φ => ?_⟩
    rw [w194913 φ b, lie, m, lie]
    ext p q
    simp only [Matrix.sub_apply, map_apply, map_sub, mul_apply, mul_comm (ρ x _ _), mul_comm (φ _), w783970 φ (c p),
      w783970 φ fun k => c k q]
  have w456038 := fun i => k _ (fun l => ((m i).1 l).1) (m i).2.1
  have w475049 := fun i => k _ (fun l => ((m i).1 l).2) (m i).2.2
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap E ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := all (L := G L) top W (fun (x : w295602 n ℂ) a φ => by
    have u : ∀ y : w295602 n ℂ, (∀ k, y k ∈ E) → ad L ℂ x *ᵥ y = 0 → ad L ℂ (φ ∘ x) *ᵥ y = 0 := fun y b c => by
      rw [w605519, neg_eq_zero] at c ⊢
      rw [← w194913 φ b, c]; exact funext fun _ => φ.map_zero
    rw [z x a, Matrix.map_zero _ φ.map_zero]
    exact z _ fun i => ⟨u _ (fun l => ((m i).1 l).1) (a i).1, u _ (fun l => ((m i).1 l).2) (a i).2⟩)
    (fun i => ⟨(w456038 i).1, (w475049 i).1⟩) (fun i x a => ⟨(w456038 i).2 x a, (w475049 i).2 x a⟩) (Pi.single l 1 : w295602 n ℂ) (Algebra.linearMap E ℂ ∘ₗ φ)
  have w087246 : (Algebra.linearMap E ℂ ∘ₗ φ) ∘ (Pi.single l 1 : w295602 n ℂ) = (Pi.single l 1 : w295602 n ℂ) := funext fun j => by
    rw [Function.comp, Pi.single_apply]; split_ifs
    exacts [congrArg Subtype.val (LinearMap.congr_fun hφ 1), map_zero _]
  exact Set.mem_of_eq_of_mem (congrFun₂ ((congrArg ρ w087246).symm.trans this) p q) (φ _).2

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem rep (P : w290982 L J E A ⊤) (w513829 : J ∈ w715738 L) (cm : w296332 E) (w085426 : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ Nonempty (v208099 L J E s) := by
  have : LieAlgebra.IsKilling ℂ (G L) := w881889 L ℂ w513829
  obtain ⟨ϖ, ⟨w579066, w⟩, w731930⟩ := w085426
  have d := w771953 P.w133764.1
  have t := P.w133764.1.two
  obtain ⟨s, a, w785338, w236842⟩ := w679632 d w
  have r' := w280824 t P.w133764.1.neg w785338 w236842
  have top := w369169.top P w513829 cm
  obtain ⟨sf, w072722⟩ : _ ∧ v667774 (L := G L) A P.e P.f := w369169.w072722 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := w072722.v416055 d t ne r' w094302 top
  have o := (a 0).2 .z
  have ne' : ∀ i, w842049 s i ≠ 0 := fun i => (P.w133764.1.con {i | w842049 s i ≠ 0} ((Function.ne_iff.1 w579066).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (w913999 t w785338 w236842 i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have w597002 : ∀ i p q, w842049 s i p q ∈ E := fun i p q => by rw [w842049, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, ⟨0, o⟩, ⟨⟨ρ, _, lie, w112052 (L := G L) top lie val z, w348291 ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (w597002 i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (w597002 i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (w369169.w879939 P cm i))) _, ?_⟩, w313531 (w628957 L) w457624 w533836 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => w128633 w513829 (ext_of_mulVec_single fun l => (w369169.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩⟩⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [w059037, v511422, u, v, w611040, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : w295602 n ℂ) := congrArg (fun w : w295602 n ℂ => σ ∘ w)
      (v569334 (L := G L) top lie val w072722 r' d t ne ne' (b σ.symm) i).1
    rwa [w059512, w445960, v356608] at this
  obtain ⟨q, hq⟩ := v930599 (L := G L) (x := σ.symm ∘ v337716 J) lie val z w072722 d (w913999 t w785338 w236842) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(w223442 (P.w375690 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (w223442 (w369169.v229546 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := w552020 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (w731930 _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (w369169.v458770 P w513829 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((w369169.w072722 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, v431237, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
end w581521.LT.M
