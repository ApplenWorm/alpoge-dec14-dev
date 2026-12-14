import Mathlib
import P.M39599

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix w581521.L Module
open w581521.w209888 (w579530 w831843 w415322 v785893)

section
variable {n : ℕ}

theorem w450250 {L : w148367 n} (K : Type) [Field K] [CharZero K] :
    w825663 L K = (w825663 L ℚ).map (Rat.castHom K) := by
  ext i j
  simp [w825663]

theorem w418040 (D : w063846) (K : Type) [Field K] [CharZero K] : (w825663 D.L K).det ≠ 0 := by
  have hR : (w825663 D.L ℚ).det ≠ 0 := by
    intro h0
    have h1 : (w825663 D.L ℝ).det = 0 := by
      rw [w450250 (L := D.L) ℝ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have := D.mem.2.det_pos
    rw [det_neg, det_mul, h1] at this
    simp at this
  rw [w450250 (L := D.L) K, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hR

theorem w363148 (D : w063846) {K : Type} [Field K] [CharZero K] (u : w295602 D.n K)
    (h : ∀ y, (ad D.L K u * ad D.L K y).trace = 0) : u = 0 := by
  have w573381 : u ᵥ* w825663 D.L K = 0 := by
    ext j
    have := h (Pi.single j 1)
    rw [← w891079, dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this
  exact eq_zero_of_vecMul_eq_zero (w418040 D K) w573381

theorem w113981 {L : w148367 n} {K : Type} [Field K] (μ : w427199 n K) (hμ : ∀ z, μ * ad L K z = ad L K z * μ)
    (x : w295602 n K) : ad L K (μ *ᵥ x) = μ * ad L K x := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  rw [w605519, mulVec_mulVec, ← hμ z, ← mulVec_mulVec, ← mulVec_mulVec, w605519 x z, mulVec_neg]

theorem w262607 (D : w063846) (𝔱 : w508236 D.n) (δ : w427199 D.n ℚ) (hc : D.w481399 𝔱 = 𝔱) (hδ : Lie.v298013 D.L δ)
    (hf : ∀ a ∈ 𝔱, δ *ᵥ a = a) (ω : w427199 D.n ℚ) (hω : ω ∈ W.w137743 D) : δ * ω = ω * δ := by
  have w470608 : ∀ t, t ∈ 𝔱 ↔ ∀ x ∈ 𝔱, ad D.L ℚ x *ᵥ t = 0 := by
    intro t
    conv_lhs => rw [← hc]
    simp [w063846.w481399, Submodule.mem_iInf]
  obtain ⟨δ', e⟩ := hδ.1.exists_right_inv
  have e' : δ' * δ = 1 := mul_eq_one_comm.1 e
  have hm : w954675 D.L δ := hδ.2
  have hm' : w954675 D.L δ' := hm.v308409 e
  have w399353 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set μ := δ * ω * δ' - ω with hμ
  have w125023 : ∀ z, μ * ad D.L ℚ z = ad D.L ℚ z * μ := by
    intro z
    have h1 : δ * ω * δ' * ad D.L ℚ z = ad D.L ℚ z * (δ * ω * δ') := by
      rw [mul_assoc, hm' z, ← mul_assoc, mul_assoc δ, w399353, ← mul_assoc, hm, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
    rw [hμ, sub_mul, mul_sub, h1, w399353]
  have kt : ∀ t ∈ 𝔱, μ *ᵥ t = 0 := by
    intro t ht
    have h1 : ω *ᵥ t ∈ 𝔱 := (w470608 _).2 fun x hx => by
      rw [mulVec_mulVec, ← w399353, ← mulVec_mulVec, (w470608 t).1 ht x hx, mulVec_zero]
    have h2 : δ' *ᵥ t = t := by rw [← hf t ht, mulVec_mulVec, e', one_mulVec, hf t ht]
    rw [hμ, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, hf _ h1, sub_self]
  have sq : ∀ y, μ *ᵥ μ *ᵥ y = 0 := by
    intro y
    apply kt
    refine (w470608 _).2 fun x hx => ?_
    rw [mulVec_mulVec, ← w125023, ← mulVec_mulVec, w605519, mulVec_neg, mulVec_mulVec, w125023, ← mulVec_mulVec, kt x hx,
      mulVec_zero, neg_zero]
  have mm : μ * μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    exact sq y
  have zero : ∀ x, μ *ᵥ x = 0 := by
    intro x
    apply w363148 D
    intro y
    rw [w113981 μ w125023, mul_assoc]
    have c2 : μ * (ad D.L ℚ x * ad D.L ℚ y) = ad D.L ℚ x * ad D.L ℚ y * μ := by
      rw [← mul_assoc, w125023, mul_assoc, w125023, mul_assoc]
    have hn : IsNilpotent (μ * (ad D.L ℚ x * ad D.L ℚ y)) := by
      obtain ⟨B, hB⟩ : ∃ B, B = ad D.L ℚ x * ad D.L ℚ y := ⟨_, rfl⟩
      rw [← hB] at c2 ⊢
      refine ⟨2, ?_⟩
      calc (μ * B) ^ 2 = μ * (B * μ) * B := by rw [pow_two]; simp only [mul_assoc]
        _ = μ * (μ * B) * B := by rw [← c2]
        _ = 0 := by rw [← mul_assoc, mm, zero_mul, zero_mul]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have w310890 : μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simpa using zero y
  have h3 : δ * ω * δ' = ω := sub_eq_zero.1 (hμ ▸ w310890)
  calc δ * ω = δ * ω * δ' * δ := by rw [mul_assoc (δ * ω), e', mul_one]
    _ = ω * δ := by rw [h3]

end

def w926413 {n : ℕ} (_L : w148367 n) : Type := Fin n → ℂ

section
variable {n : ℕ} (L : w148367 n)

theorem w968807 (x y z : Fin n → ℂ) : ad L ℂ (x + y) *ᵥ z = ad L ℂ x *ᵥ z + ad L ℂ y *ᵥ z := by
  rw [w945512, map_add, add_mulVec]
  rfl

theorem w987295 (x y z : Fin n → ℂ) :
    ad L ℂ x *ᵥ ad L ℂ y *ᵥ z = ad L ℂ (ad L ℂ x *ᵥ y) *ᵥ z + ad L ℂ y *ᵥ ad L ℂ x *ᵥ z := by
  rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  abel

instance w775609 : AddCommGroup (w926413 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance w281865 : LieRing (w926413 L) :=
  { (inferInstance : AddCommGroup (w926413 L)) with
    bracket := fun x y => (ad L ℂ x *ᵥ y : Fin n → ℂ)
    add_lie := fun x y z => w968807 L x y z
    lie_add := fun x y z => mulVec_add (ad L ℂ x) y z
    lie_self := fun x => w567354 (L := L) (R := ℂ) x
    leibniz_lie := fun x y z => w987295 L x y z }
instance w940276 : Module ℂ (w926413 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance w195561 : LieAlgebra ℂ (w926413 L) where
  lie_smul := fun c x y => mulVec_smul (ad L ℂ x) c y
instance w702052 : FiniteDimensional ℂ (w926413 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

def w708135 : (Fin n → ℂ) ≃ₗ[ℂ] w926413 L where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem w107369 (x y : Fin n → ℂ) : ⁅w708135 L x, w708135 L y⁆ = w708135 L (ad L ℂ x *ᵥ y) := rfl

theorem w333094 (x y : Fin n → ℂ) :
    killingForm ℂ (w926413 L) (w708135 L x) (w708135 L y) = (ad L ℂ x * ad L ℂ y).trace := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin n)).map (w708135 L))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Pi.basisFun_apply]
  rw [w107369, w107369, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr, mulVec_mulVec,
    mulVec_single_one]
  rfl
end

theorem w868097 (D : w063846) : LieAlgebra.IsKilling ℂ (w926413 D.L) := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  rw [LieIdeal.mem_killingCompl] at hx
  have h0 : (w708135 D.L).symm x = 0 := by
    apply w363148 D (K := ℂ)
    intro y
    have := hx (w708135 D.L y) (LieSubmodule.mem_top _)
    rw [← (w708135 D.L).apply_symm_apply x, w333094, Matrix.trace_mul_comm] at this
    exact this
  simpa using congrArg (w708135 D.L) h0

instance w657770 (D : w063846) : LieAlgebra.IsKilling ℂ (w926413 D.L) := w868097 D

section
variable (D : w063846)
local notation "𝕍" => w926413 D.L

def w363388 : Set (LieIdeal ℂ 𝕍) := {I | IsAtom I}

theorem w505344 : (w363388 D).Finite :=
  WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom

theorem w314549 : sSup (w363388 D) = ⊤ := LieAlgebra.IsSemisimple.sSup_atoms_eq_top

theorem w046401 (I : LieIdeal ℂ 𝕍) : IsCompl (I : Submodule ℂ 𝕍) (I.killingCompl : Submodule ℂ 𝕍) :=
  (LieSubmodule.isCompl_toSubmodule).2 I.isCompl_killingCompl

def w073650 (I : LieIdeal ℂ 𝕍) : 𝕍 →ₗ[ℂ] 𝕍 := Submodule.projection _ _ (w046401 D I)

variable {D}

theorem w531126 {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I) : w073650 D I x = x :=
  Submodule.projection_apply_of_mem_left _ h

theorem w079119 {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I.killingCompl) : w073650 D I x = 0 :=
  Submodule.projection_apply_of_mem_right _ h

theorem w887626 (I : LieIdeal ℂ 𝕍) (x : 𝕍) : w073650 D I x ∈ I := Submodule.projection_apply_mem _ x

theorem w086862 (I : LieIdeal ℂ 𝕍) (x : 𝕍) : x - w073650 D I x ∈ I.killingCompl := Submodule.sub_projection_mem _ x

theorem w457866 (I : LieIdeal ℂ 𝕍) (a x : 𝕍) : w073650 D I ⁅a, x⁆ = ⁅a, w073650 D I x⁆ := by
  have e : x = w073650 D I x + (x - w073650 D I x) := by abel
  conv_lhs => rw [e, lie_add, map_add]
  rw [w531126 (I.lie_mem (w887626 I x)), w079119 (I.killingCompl.lie_mem (w086862 I x)), add_zero]

theorem w036658 {y : 𝕍} (h : ∀ z : 𝕍, ⁅y, z⁆ = 0) : y = 0 := by
  have : y ∈ LieIdeal.killingCompl ℂ 𝕍 ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro z _
    rw [killingForm_apply_apply]
    have : LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun w => by rw [LieAlgebra.ad_apply, h]; rfl
    rw [this, LinearMap.comp_zero, map_zero]
  rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot] at this
  exact (LieSubmodule.mem_bot y).1 this

theorem w738836 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) (w513829 : J ∈ w363388 D) (h : I ≠ J) :
    J ≤ I.killingCompl := by
  have hd : I ⊓ J = ⊥ := disjoint_iff.1 (IsAtom.disjoint_of_ne hI w513829 h)
  intro y hy
  rw [LieIdeal.mem_killingCompl]
  intro x hx
  rw [killingForm_apply_apply]
  have : LieAlgebra.ad ℂ 𝕍 x ∘ₗ LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
    have l1 : ⁅y, z⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hy)
    have w079641 : ⁅x, ⁅y, z⁆⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)
    have h1 : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J := ⟨w079641, J.lie_mem l1⟩
    rw [hd] at h1
    exact (LieSubmodule.mem_bot _).1 h1
  rw [this, map_zero]

theorem w018719 {g h : 𝕍 →ₗ[ℂ] 𝕍} (e : ∀ K ∈ w363388 D, ∀ x ∈ K, g x = h x) : g = h := by
  have : (⊤ : Submodule ℂ 𝕍) ≤ LinearMap.eqLocus g h := by
    rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := 𝕍) (M := 𝕍), ← w314549 D, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨K, hK, rfl⟩ x hx
    exact e K hK x hx
  exact LinearMap.ext fun x => this (Submodule.mem_top (x := x))

theorem w673582 : ∑ I ∈ (w505344 D).toFinset, w073650 D I = LinearMap.id := by
  apply w018719
  intro K hK x hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single K, w531126 hx, LinearMap.id_apply]
  · intro I hI hIK
    exact w079119 (w738836 ((w505344 D).mem_toFinset.1 hI) hK hIK hx)
  · intro h
    exact absurd ((w505344 D).mem_toFinset.2 hK) h

theorem w456514 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) (w513829 : J ∈ w363388 D) (h : I ≠ J) :
    w073650 D I ∘ₗ w073650 D J = 0 :=
  LinearMap.ext fun x => w079119 (w738836 hI w513829 h (w887626 J x))
end

section
variable {D : w063846}
local notation "𝕍" => w926413 D.L
local notation "𝕛" => w708135 D.L

theorem w766956 {A B : w427199 D.n ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

theorem w417543 (a : w295602 D.n ℂ) (v : 𝕍) : (𝕛).symm ⁅𝕛 a, v⁆ = ad D.L ℂ a *ᵥ (𝕛).symm v := rfl

def w441422 (I : LieIdeal ℂ 𝕍) : w427199 D.n ℂ :=
  LinearMap.toMatrix' ((𝕛).symm.toLinearMap ∘ₗ w073650 D I ∘ₗ (𝕛).toLinearMap)

theorem w766913 (I : LieIdeal ℂ 𝕍) (x : w295602 D.n ℂ) : w441422 I *ᵥ x = (𝕛).symm (w073650 D I (𝕛 x)) := by
  rw [w441422, LinearMap.toMatrix'_mulVec]
  rfl

def w333210 (I : LieIdeal ℂ 𝕍) : w579530 D.n ℂ := (I : Submodule ℂ 𝕍).comap (𝕛).toLinearMap

theorem w605318 {I : LieIdeal ℂ 𝕍} {x : w295602 D.n ℂ} : x ∈ w333210 I ↔ 𝕛 x ∈ I := Iff.rfl

theorem w381117 (W : w579530 D.n ℂ) : w831843 D.L W = ⊤ ↔ ∀ b ∈ W, ∀ x, ad D.L ℂ b *ᵥ x ∈ W := by
  rw [Submodule.eq_top_iff']
  simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
  exact ⟨fun h b hb x => h x b hb, fun h x b hb => h b hb x⟩

theorem w456283 (I : LieIdeal ℂ 𝕍) : w831843 D.L (w333210 I) = ⊤ := by
  rw [w381117]
  intro b hb x
  rw [w605318]
  show ⁅𝕛 b, 𝕛 x⁆ ∈ I
  rw [← lie_skew]
  exact I.neg_mem (I.lie_mem hb)

def w955601 (W : w579530 D.n ℂ) (hW : w831843 D.L W = ⊤) : LieIdeal ℂ 𝕍 :=
  { (W.map (𝕛).toLinearMap) with
    lie_mem := fun {x m} hm => by
      obtain ⟨w, hw, rfl⟩ := hm
      refine ⟨ad D.L ℂ ((𝕛).symm x) *ᵥ w, ?_, rfl⟩
      rw [w605519]
      exact W.neg_mem ((w381117 W).1 hW w hw _) }

theorem w452448 {W : w579530 D.n ℂ} {hW : w831843 D.L W = ⊤} {v : 𝕍} : v ∈ w955601 W hW ↔ (𝕛).symm v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, (𝕛).apply_symm_apply v⟩

theorem w350102 (W : w579530 D.n ℂ) (hW : w831843 D.L W = ⊤) : w333210 (w955601 W hW) = W := by
  ext x
  rw [w605318, w452448, LinearEquiv.symm_apply_apply]

theorem w496330 {I : LieIdeal ℂ 𝕍} : w333210 I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v w573381
    have : (𝕛).symm v ∈ w333210 I := by rw [w605318, LinearEquiv.apply_symm_apply]; exact w573381
    rw [h, Submodule.mem_bot] at this
    rw [LieSubmodule.mem_bot, ← (𝕛).apply_symm_apply v, this, map_zero]
  · rintro rfl
    ext x
    simp [w605318]

theorem w099190 {I J : LieIdeal ℂ 𝕍} : w333210 I ≤ w333210 J ↔ I ≤ J := by
  constructor
  · intro h v w573381
    have := h (show (𝕛).symm v ∈ w333210 I by rw [w605318, LinearEquiv.apply_symm_apply]; exact w573381)
    rwa [w605318, LinearEquiv.apply_symm_apply] at this
  · intro h x hx
    exact h hx

theorem w024249 (I : LieIdeal ℂ 𝕍) : IsAtom I ↔ Minimal (fun W => W ≠ ⊥ ∧ w831843 D.L W = ⊤) (w333210 I) := by
  constructor
  · intro hI
    refine ⟨⟨fun h => hI.1 (w496330.1 h), w456283 I⟩, fun W hW hle => ?_⟩
    have w513829 : w955601 W hW.2 ≤ I := by rw [← w099190, w350102]; exact hle
    rcases hI.le_iff.1 w513829 with h | h
    · exact absurd (by rw [← w350102 W hW.2, h, w496330]) hW.1
    · rw [← h, w350102]
  · intro hm
    refine ⟨fun h => hm.1.1 (w496330.2 h), fun J w513829 => ?_⟩
    by_contra h
    have := hm.2 ⟨fun h' => h (w496330.1 h'), w456283 J⟩ (w099190.2 w513829.le)
    exact w513829.not_ge (w099190.1 this)

theorem w499827 (I : LieIdeal ℂ 𝕍) : LinearMap.range (w441422 I).mulVecLin = w333210 I := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, w766913, w605318, LinearEquiv.apply_symm_apply]
    exact w887626 I _
  · intro x hx
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, w766913, w531126 (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply]

theorem w552229 {I : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) : v785893 D (w441422 I) := by
  refine ⟨w766956 fun x => ?_, fun a => w766956 fun x => ?_, ?_⟩
  · rw [← mulVec_mulVec, w766913, w766913, LinearEquiv.apply_symm_apply, w531126 (w887626 I _)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, w766913, w766913, ← w417543]
    congr 1
    rw [← w457866]
    rfl
  · rw [w415322, w499827]
    exact (w024249 I).1 hI
end

section
variable {D : w063846}
local notation "𝕍" => w926413 D.L
local notation "𝕛" => w708135 D.L

theorem w183486 {ε : w427199 D.n ℂ} (h : v785893 D ε) : ∃ I ∈ w363388 D, ε = w441422 I := by
  obtain ⟨w759487, hc, hm⟩ := h
  have hm' : Minimal (fun V => V ≠ ⊥ ∧ w831843 D.L V = ⊤) (LinearMap.range ε.mulVecLin) := hm
  have hW : w831843 D.L (LinearMap.range ε.mulVecLin) = ⊤ := hm'.1.2
  have hI : w955601 _ hW ∈ w363388 D := (w024249 _).2 (by rw [w350102]; exact hm')
  refine ⟨_, hI, ?_⟩
  let f : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' ε ∘ₗ (𝕛).symm.toLinearMap
  have w600593 : ∀ v, f v = 𝕛 (ε *ᵥ (𝕛).symm v) := fun v => rfl
  have fb : ∀ a v : 𝕍, f ⁅a, v⁆ = ⁅a, f v⁆ := by
    intro a v
    show 𝕛 (ε *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (ε *ᵥ (𝕛).symm v))
    rw [mulVec_mulVec, hc, ← mulVec_mulVec]
  have w551588 : ∀ u v : 𝕍, f ⁅u, v⁆ = ⁅f u, v⁆ := by
    intro u v
    rw [← lie_skew, map_neg, fb, lie_skew]
  have w254510 : ∀ v, f v ∈ w955601 _ hW := fun v => by
    rw [w452448, w600593, LinearEquiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  have w511031 : ∀ v, f (f v) = f v := fun v => by
    rw [w600593, w600593, LinearEquiv.symm_apply_apply, mulVec_mulVec, w759487]
  have fix : ∀ v ∈ w955601 _ hW, f v = v := by
    intro v w573381
    rw [w452448] at w573381
    obtain ⟨w, hw⟩ := w573381
    have e1 : (𝕛).symm v = ε *ᵥ w := hw.symm
    rw [w600593, e1, mulVec_mulVec, w759487, ← e1, LinearEquiv.apply_symm_apply]
  have key : f = w073650 D (w955601 _ hW) := by
    apply w018719
    intro K hK x hx
    by_cases hKI : K = w955601 _ hW
    · subst hKI
      rw [fix x hx, w531126 hx]
    · rw [w079119 (w738836 hI hK (Ne.symm hKI) hx)]
      apply w036658
      intro z
      have w337609 : z = f z + (z - f z) := by abel
      rw [w337609, lie_add]
      have h1 : ⁅f x, f z⁆ = 0 := by
        rw [← w551588]
        have m : ⁅x, f z⁆ ∈ K ⊓ w955601 _ hW :=
          ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem hx), (w955601 _ hW).lie_mem (w254510 z)⟩
        rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hK hI hKI)] at m
        rw [(LieSubmodule.mem_bot _).1 m, map_zero]
      have h2 : ⁅f x, z - f z⁆ = 0 := by
        rw [← w551588, fb, map_sub, w511031, sub_self, lie_zero]
      rw [h1, h2, add_zero]
  apply w766956
  intro x
  rw [w766913, ← key, w600593, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem w824810 {I J : LieIdeal ℂ 𝕍} (h : w441422 I = w441422 J) : I = J := by
  have := congrArg (fun A : w427199 D.n ℂ => LinearMap.range A.mulVecLin) h
  simp only [w499827] at this
  exact le_antisymm (w099190.1 this.le) (w099190.1 this.ge)

theorem w970280 : ∑ I ∈ (w505344 D).toFinset, w441422 I = 1 := by
  apply w766956
  intro x
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply, w766913]
  rw [← map_sum, ← LinearMap.sum_apply, w673582, LinearMap.id_apply, LinearEquiv.symm_apply_apply, one_mulVec]

theorem w683995 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) (w513829 : J ∈ w363388 D) (h : I ≠ J) :
    w441422 I * w441422 J = 0 := by
  apply w766956
  intro x
  rw [← mulVec_mulVec, w766913, w766913, LinearEquiv.apply_symm_apply, zero_mulVec]
  have := LinearMap.congr_fun (w456514 hI w513829 h) (𝕛 x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]
end

section
variable {D : w063846}
local notation "𝕍" => w926413 D.L
local notation "𝕛" => w708135 D.L

theorem w607148 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : w295602 D.n R) :
    (ad D.L R x).map φ = ad D.L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem w368847 {ω : w427199 D.n ℚ} (hω : ω ∈ W.w137743 D) (a : w295602 D.n ℂ) :
    w926680.w871141 ω * ad D.L ℂ a = ad D.L ℂ a * w926680.w871141 ω := by
  have hb : ∀ z : w295602 D.n ℚ, w926680.w871141 ω * ad D.L ℂ (fun i => (z i : ℂ)) = ad D.L ℂ (fun i => (z i : ℂ)) * w926680.w871141 ω := by
    intro z
    have e : ad D.L ℂ (fun i => (z i : ℂ)) = (ad D.L ℚ z).map (Rat.castHom ℂ) := by rw [w607148]; rfl
    have em : w926680.w871141 ω = ω.map (Rat.castHom ℂ) := rfl
    rw [e, em, ← Matrix.map_mul, ← Matrix.map_mul, hω z]
  rw [pi_eq_sum_univ a]
  simp only [w945512, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := hb (fun j => if i = j then 1 else 0)
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, w945512] at this
  exact this

def w780230 (X : w427199 D.n ℂ) : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' X ∘ₗ (𝕛).symm.toLinearMap

theorem w517955 (X : w427199 D.n ℂ) (v : 𝕍) : w780230 X v = 𝕛 (X *ᵥ (𝕛).symm v) := rfl

theorem w582441 {X : w427199 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (a v : 𝕍) :
    w780230 X ⁅a, v⁆ = ⁅a, w780230 X v⁆ := by
  show 𝕛 (X *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (X *ᵥ (𝕛).symm v))
  rw [mulVec_mulVec, hX, ← mulVec_mulVec]

theorem w622201 {X : w427199 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (u v : 𝕍) :
    w780230 X ⁅u, v⁆ = ⁅w780230 X u, v⁆ := by
  rw [← lie_skew, map_neg, w582441 hX, lie_skew]

theorem w506609 {K : LieIdeal ℂ 𝕍} {u : 𝕍} (h : ∀ w ∈ K, ⁅u, w⁆ = 0) : w073650 D K u = 0 := by
  apply w036658
  intro z
  have w337609 : z = w073650 D K z + (z - w073650 D K z) := by abel
  rw [w337609, lie_add]
  have h1 : ⁅w073650 D K u, w073650 D K z⁆ = 0 := by
    have w012213 : w073650 D K u = u - (u - w073650 D K u) := by abel
    rw [w012213, sub_lie, h _ (w887626 K z)]
    have m : ⁅u - w073650 D K u, w073650 D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨K.lie_mem (w887626 K z), by rw [← lie_skew]; exact K.killingCompl.neg_mem (K.killingCompl.lie_mem (w086862 K u))⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    rw [(LieSubmodule.mem_bot _).1 m, sub_zero]
  have h2 : ⁅w073650 D K u, z - w073650 D K z⁆ = 0 := by
    have m : ⁅w073650 D K u, z - w073650 D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem (w887626 K u)), K.killingCompl.lie_mem (w086862 K z)⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    exact (LieSubmodule.mem_bot _).1 m
  rw [h1, h2, add_zero]

theorem w536179 {X : w427199 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D)
    {x : 𝕍} (hx : x ∈ I) : w780230 X x ∈ I := by
  have e : w780230 X x = ∑ K ∈ (w505344 D).toFinset, w073650 D K (w780230 X x) := by
    rw [← LinearMap.sum_apply, w673582, LinearMap.id_apply]
  rw [e, Finset.sum_eq_single I]
  · exact w887626 I _
  · intro K hK hKI
    apply w506609
    intro w hw
    rw [← w622201 hX]
    have m : ⁅x, w⁆ ∈ I ⊓ K := ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx), K.lie_mem hw⟩
    rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hI ((w505344 D).mem_toFinset.1 hK) (Ne.symm hKI))] at m
    rw [(LieSubmodule.mem_bot _).1 m, map_zero]
  · intro h
    exact absurd ((w505344 D).mem_toFinset.2 hI) h

theorem w704284 {X : w427199 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ w363388 D) : ∃ c : ℂ, ∀ x ∈ I, w780230 X x = c • x := by
  have hinv : ∀ x ∈ LieSubmodule.toSubmodule I, w780230 X x ∈ LieSubmodule.toSubmodule I := fun x hx => w536179 hX hI hx
  have hnt : Nontrivial (LieSubmodule.toSubmodule I) := by
    rw [Submodule.nontrivial_iff_ne_bot, ne_eq, LieSubmodule.toSubmodule_eq_bot]
    exact hI.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((w780230 X).restrict hinv)
  obtain ⟨v, w573381⟩ := hc.exists_hasEigenvector
  let E : LieIdeal ℂ 𝕍 :=
    { toSubmodule := LieSubmodule.toSubmodule I ⊓ LinearMap.ker (w780230 X - c • LinearMap.id)
      lie_mem := fun {a m} hm => by
        obtain ⟨h1, h2⟩ := hm
        refine ⟨I.lie_mem h1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at h2 ⊢
        rw [w582441 hX, h2, lie_smul] }
  have hE : E ≤ I := fun x hx => hx.1
  have w076856 : E ≠ ⊥ := by
    intro h
    have hm : (v : 𝕍) ∈ E := by
      refine ⟨v.2, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact congrArg Subtype.val w573381.apply_eq_smul
    rw [h, LieSubmodule.mem_bot] at hm
    exact w573381.2 (Subtype.ext hm)
  have w653040 : E = I := (hI.le_iff.1 hE).resolve_left w076856
  refine ⟨c, fun x hx => ?_⟩
  have : x ∈ E := w653040 ▸ hx
  have h2 := this.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h2
  exact h2
end

section
variable {D : w063846}
local notation "𝕍" => w926413 D.L
local notation "𝕛" => w708135 D.L

def w665657 (I : LieIdeal ℂ 𝕍) (X : w427199 D.n ℂ) (c : ℂ) : Prop := ∀ x ∈ w333210 I, X *ᵥ x = c • x

theorem w921246 {X : w427199 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ w363388 D) : ∃ c, w665657 I X c := by
  obtain ⟨c, hc⟩ := w704284 hX hI
  refine ⟨c, fun x hx => ?_⟩
  have h1 := congrArg (𝕛).symm (hc _ (w605318.1 hx))
  rw [w517955, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul,
    LinearEquiv.symm_apply_apply] at h1
  exact h1

theorem w192827 {X Y : w427199 D.n ℂ} (h : ∀ K ∈ w363388 D, ∀ x ∈ w333210 K, X *ᵥ x = Y *ᵥ x) : X = Y := by
  have e : w780230 X = w780230 Y := w018719 fun K hK v w573381 => by
    rw [w517955, w517955, h K hK _ (by rw [w605318, LinearEquiv.apply_symm_apply]; exact w573381)]
  apply w766956
  intro x
  have := LinearMap.congr_fun e (𝕛 x)
  rw [w517955, w517955, LinearEquiv.symm_apply_apply] at this
  exact (𝕛).injective this

theorem w933222 (I : LieIdeal ℂ 𝕍) : w665657 I (w441422 I) 1 := fun x hx => by
  rw [w766913, w531126 (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply, one_smul]

theorem w506838 {I K : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) (hK : K ∈ w363388 D) (h : K ≠ I) : w665657 K (w441422 I) 0 :=
  fun x hx => by
    rw [w766913, w079119 (w738836 hI hK (Ne.symm h) (w605318.1 hx)), map_zero, zero_smul]

theorem w543419 {ι : Type} (s : Finset ι) (A : ι → w427199 D.n ℂ) (x : w295602 D.n ℂ) :
    (∑ i ∈ s, A i) *ᵥ x = ∑ i ∈ s, A i *ᵥ x := by
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  rfl

theorem w380595 {ω : w427199 D.n ℚ} (hω : ω ∈ W.w137743 D) :
    w926680.w871141 ω ∈ Submodule.span ℂ (((w505344 D).toFinset.image w441422 : Finset (w427199 D.n ℂ)) : Set (w427199 D.n ℂ)) := by
  classical
  have hX := w368847 hω
  have ex : ∀ I : LieIdeal ℂ 𝕍, ∃ c, I ∈ w363388 D → w665657 I (w926680.w871141 ω) c := by
    intro I
    by_cases hI : I ∈ w363388 D
    · obtain ⟨c, hc⟩ := w921246 hX hI
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c hc using ex
  have e : w926680.w871141 ω = ∑ I ∈ (w505344 D).toFinset, c I • w441422 I := by
    apply w192827
    intro K hK x hx
    rw [w543419, hc K hK x hx, Finset.sum_eq_single K]
    · rw [smul_mulVec, w933222 K x hx, one_smul]
    · intro I hI hIK
      rw [smul_mulVec, w506838 ((w505344 D).mem_toFinset.1 hI) hK (Ne.symm hIK) x hx, zero_smul, smul_zero]
    · intro h
      exact absurd ((w505344 D).mem_toFinset.2 hK) h
  rw [e]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.coe_image]
  exact ⟨I, hI, rfl⟩

theorem w968168 {X : w427199 D.n ℂ}
    (hX : ∀ z : w295602 D.n ℚ, X * (ad D.L ℚ z).map (Rat.castHom ℂ) = (ad D.L ℚ z).map (Rat.castHom ℂ) * X) :
    X ∈ Submodule.span ℂ (w926680.w871141 '' W.w137743 D) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℂ
  let w786757 : Basis.ofVectorSpaceIndex ℚ ℂ → w427199 D.n ℚ := fun α => Matrix.of fun i j => b.repr (X i j) α
  let S := Finset.univ.biUnion (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support)
  have hS : ∀ i j, (b.repr (X i j)).support ⊆ S := fun i j =>
    Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support) (Finset.mem_univ (i, j))
  have hXe : X = ∑ α ∈ S, b α • w926680.w871141 (w786757 α) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (X i j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hS i j)]
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, w926680.w871141, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, w786757, Rat.smul_def]
      ring
    · intro α _
      exact zero_smul _ _
  rw [hXe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w786757 α, ?_, rfl⟩)
  intro z
  ext i j
  have h1 := congrArg (fun M : w427199 D.n ℂ => b.repr (M i j) α) (hX z)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply, w786757]
  have r1 : ∀ (q : ℚ) (w : ℂ), b.repr (w * Rat.castHom ℂ q) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, mul_comm, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have r2 : ∀ (q : ℚ) (w : ℂ), b.repr (Rat.castHom ℂ q * w) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [r1, r2] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end

section
variable {D : w063846}
local notation "𝕍" => w926413 D.L
local notation "𝕛" => w708135 D.L
local notation "𝔽" => algebraicClosure ℚ ℂ

theorem w324839 {I : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) : w441422 I ∈ Submodule.span ℂ (w926680.w871141 '' W.w137743 D) := by
  apply w968168
  intro z
  rw [w607148]
  exact (w552229 hI).2.1 _

theorem w047183 {I : LieIdeal ℂ 𝕍} {X Y : w427199 D.n ℂ} {c d : ℂ} (h : w665657 I X c) (h' : w665657 I Y d) :
    w665657 I (X + Y) (c + d) := fun x hx => by rw [add_mulVec, h x hx, h' x hx, add_smul]

theorem w356217 {I : LieIdeal ℂ 𝕍} {X : w427199 D.n ℂ} {c : ℂ} (a : ℂ) (h : w665657 I X c) :
    w665657 I (a • X) (a * c) := fun x hx => by rw [smul_mulVec, h x hx, smul_smul]

theorem w147523 {I : LieIdeal ℂ 𝕍} {X Y : w427199 D.n ℂ} {c d : ℂ} (h : w665657 I X c) (h' : w665657 I Y d) :
    w665657 I (X * Y) (c * d) := fun x hx => by
  rw [← mulVec_mulVec, h' x hx, mulVec_smul, h x hx, smul_smul, mul_comm]

theorem w082023 (I : LieIdeal ℂ 𝕍) : w665657 I 1 1 := fun x _ => by rw [one_mulVec, one_smul]

theorem w795332 (I : LieIdeal ℂ 𝕍) : w665657 I 0 0 := fun x _ => by rw [zero_mulVec, zero_smul]

theorem w365828 {I : LieIdeal ℂ 𝕍} {X : w427199 D.n ℂ} {c c' : ℂ} (h : w665657 I X c) (e : c = c') : w665657 I X c' :=
  e ▸ h

theorem w339858 {I : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) : ∃ x ∈ w333210 I, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h => hI.1 (w496330.1 h)

theorem w324106 {I : LieIdeal ℂ 𝕍} {X : w427199 D.n ℂ} {c c' : ℂ} (hI : I ∈ w363388 D) (h : w665657 I X c)
    (h' : w665657 I X c') : c = c' := by
  obtain ⟨x, hx, x0⟩ := w339858 hI
  exact smul_left_injective ℂ x0 ((h x hx).symm.trans (h' x hx))

theorem w129835 {A : w427199 D.n ℂ} {x : w295602 D.n ℂ} {c : ℂ} (h : A *ᵥ x = c • x) (p : Polynomial ℚ) :
    Polynomial.aeval A p *ᵥ x = Polynomial.aeval c p • x := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a hk => ?_)
  · rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
      algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · have e1 : Polynomial.C a * Polynomial.X ^ (k + 1) = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [e1, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval c), Polynomial.aeval_X, Polynomial.aeval_X,
      ← mulVec_mulVec, h, mulVec_smul, hk, smul_smul, mul_comm]

theorem w177962 {ω : w427199 D.n ℚ} {I : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) {c : ℂ} (h : w665657 I (w926680.w871141 ω) c) :
    IsAlgebraic ℚ c := by
  obtain ⟨x, hx, x0⟩ := w339858 hI
  have hcp : Polynomial.aeval (w926680.w871141 ω) ω.charpoly = 0 := by
    have e : w926680.w871141 ω = (Algebra.ofId ℚ ℂ).mapMatrix ω := rfl
    rw [e, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  refine ⟨ω.charpoly, (Matrix.charpoly_monic ω).ne_zero, ?_⟩
  have := w129835 (h x hx) ω.charpoly
  rw [hcp, zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right x0

def w303283 (X : w427199 D.n ℂ) : Prop := ∀ i j, X i j ∈ 𝔽

theorem w106249 {X Y : w427199 D.n ℂ} (hX : w303283 X) (hY : w303283 Y) : w303283 (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

theorem w801010 {X Y : w427199 D.n ℂ} (hX : w303283 X) (hY : w303283 Y) : w303283 (X + Y) := fun i j => by
  rw [Matrix.add_apply]
  exact add_mem (hX i j) (hY i j)

theorem w973141 {X : w427199 D.n ℂ} {c : ℂ} (hc : c ∈ 𝔽) (hX : w303283 X) : w303283 (c • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hc (hX i j)

theorem w512222 : w303283 (1 : w427199 D.n ℂ) := fun i j => by
  rw [one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem w897092 (ω : w427199 D.n ℚ) : w303283 (w926680.w871141 ω) := fun i j => by
  show ((ω i j : ℚ) : ℂ) ∈ 𝔽
  rw [← eq_ratCast (algebraMap ℚ ℂ)]
  exact (algebraicClosure ℚ ℂ).algebraMap_mem _

theorem w884143 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) (w513829 : J ∈ w363388 D) (h : I ≠ J) :
    ∃ ω ∈ W.w137743 D, ∃ c d, w665657 I (w926680.w871141 ω) c ∧ w665657 J (w926680.w871141 ω) d ∧ c ≠ d := by
  by_contra hcon
  push Not at hcon
  have key : ∀ X ∈ Submodule.span ℂ (w926680.w871141 '' W.w137743 D), ∃ c, w665657 I X c ∧ w665657 J X c := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      obtain ⟨c, hc⟩ := w921246 (w368847 hω) hI
      obtain ⟨d, hd⟩ := w921246 (w368847 hω) w513829
      exact ⟨c, hc, w365828 hd (hcon ω hω c d hc hd).symm⟩
    | zero => exact ⟨0, w795332 I, w795332 J⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, w047183 h1 h3, w047183 h2 h4⟩
    | smul a x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨a * c, w356217 a h1, w356217 a h2⟩
  obtain ⟨c, h1, h2⟩ := key _ (w324839 hI)
  have e1 := w324106 hI h1 (w933222 I)
  have e2 := w324106 w513829 h2 (w506838 hI w513829 (Ne.symm h))
  exact one_ne_zero (e1.symm.trans e2)

theorem w793809 {K : LieIdeal ℂ 𝕍} (l : List (w427199 D.n ℂ)) (h : ∀ X ∈ l, ∃ c, w665657 K X c) :
    ∃ c, w665657 K l.prod c := by
  induction l with
  | nil => exact ⟨1, w082023 K⟩
  | cons X l ih =>
    obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
    obtain ⟨d, hd⟩ := ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    rw [List.prod_cons]
    exact ⟨c * d, w147523 hc hd⟩

theorem w695937 {K : LieIdeal ℂ 𝕍} (l : List (w427199 D.n ℂ)) (h : ∀ X ∈ l, w665657 K X 1) : w665657 K l.prod 1 := by
  induction l with
  | nil => exact w082023 K
  | cons X l ih =>
    rw [List.prod_cons]
    exact w365828 (w147523 (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)))
      (mul_one 1)

theorem w461820 {K : LieIdeal ℂ 𝕍} (l : List (w427199 D.n ℂ)) (h : ∀ X ∈ l, ∃ c, w665657 K X c)
    (h0 : ∃ X ∈ l, w665657 K X 0) : w665657 K l.prod 0 := by
  induction l with
  | nil =>
    obtain ⟨X, hX, -⟩ := h0
    simp at hX
  | cons X l ih =>
    rw [List.prod_cons]
    obtain ⟨Y, hY, w597482⟩ := h0
    rcases List.mem_cons.1 hY with rfl | hY'
    · obtain ⟨d, hd⟩ := w793809 l fun Z w512847 => h Z (List.mem_cons_of_mem _ w512847)
      exact w365828 (w147523 w597482 hd) (zero_mul d)
    · obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
      exact w365828 (w147523 hc (ih (fun Z w512847 => h Z (List.mem_cons_of_mem _ w512847)) ⟨Y, hY', w597482⟩)) (mul_zero c)

theorem w999255 (l : List (w427199 D.n ℂ)) (h : ∀ X ∈ l, w303283 X) : w303283 l.prod := by
  induction l with
  | nil => exact w512222
  | cons X l ih =>
    rw [List.prod_cons]
    exact w106249 (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

theorem w832683 {I : LieIdeal ℂ 𝕍} (hI : I ∈ w363388 D) : ∀ i j, IsAlgebraic ℚ (w441422 I i j) := by
  classical
  have ex : ∀ J : LieIdeal ℂ 𝕍, ∃ e : w427199 D.n ℂ, J ∈ w363388 D → J ≠ I →
      w665657 I e 1 ∧ w665657 J e 0 ∧ (∀ K ∈ w363388 D, ∃ c, w665657 K e c) ∧ w303283 e := by
    intro J
    by_cases w513829 : J ∈ w363388 D ∧ J ≠ I
    · obtain ⟨ω, hω, c, d, hc, hd, hcd⟩ := w884143 hI w513829.1 (Ne.symm w513829.2)
      have cd : c - d ≠ 0 := sub_ne_zero.2 hcd
      have mk : ∀ K, ∀ c', w665657 K (w926680.w871141 ω) c' →
          w665657 K ((c - d)⁻¹ • (w926680.w871141 ω + (-d) • 1)) ((c - d)⁻¹ * (c' + -d * 1)) :=
        fun K c' h' => w356217 _ (w047183 h' (w356217 (-d) (w082023 K)))
      refine ⟨(c - d)⁻¹ • (w926680.w871141 ω + (-d) • 1), fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact w365828 (mk I c hc) (by rw [mul_one, ← sub_eq_add_neg, inv_mul_cancel₀ cd])
      · exact w365828 (mk J d hd) (by rw [mul_one, add_neg_cancel, mul_zero])
      · intro K hK
        obtain ⟨c', hc'⟩ := w921246 (w368847 hω) hK
        exact ⟨_, mk K c' hc'⟩
      · have ac : c ∈ 𝔽 := mem_algebraicClosure_iff.2 (w177962 hI hc)
        have w653472 : d ∈ 𝔽 := mem_algebraicClosure_iff.2 (w177962 w513829.1 hd)
        exact w973141 (inv_mem (sub_mem ac w653472)) (w801010 (w897092 ω) (w973141 (neg_mem w653472) w512222))
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ w513829⟩
  choose e he using ex
  have w544183 : ∀ X ∈ ((w505344 D).toFinset.erase I).toList.map e, ∃ J, J ∈ w363388 D ∧ J ≠ I ∧ e J = X := by
    intro X hX
    obtain ⟨J, w513829, rfl⟩ := List.mem_map.1 hX
    rw [Finset.mem_toList, Finset.mem_erase] at w513829
    exact ⟨J, (w505344 D).mem_toFinset.1 w513829.2, w513829.1, rfl⟩
  have hP : w441422 I = (((w505344 D).toFinset.erase I).toList.map e).prod := by
    apply w192827
    intro K hK x hx
    by_cases hKI : K = I
    · subst hKI
      rw [w933222 K x hx]
      refine ((w695937 _ fun X hX => ?_) x hx).symm
      obtain ⟨J, w513829, hJI, rfl⟩ := w544183 X hX
      exact (he J w513829 hJI).1
    · rw [w506838 hI hK hKI x hx]
      refine ((w461820 _ (fun X hX => ?_) ⟨e K, ?_, (he K hK hKI).2.1⟩) x hx).symm
      · obtain ⟨J, w513829, hJI, rfl⟩ := w544183 X hX
        exact (he J w513829 hJI).2.2.1 K hK
      · refine List.mem_map_of_mem ?_
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨hKI, (w505344 D).mem_toFinset.2 hK⟩
  have hF : w303283 (w441422 I) := by
    rw [hP]
    refine w999255 _ fun X hX => ?_
    obtain ⟨J, w513829, hJI, rfl⟩ := w544183 X hX
    exact (he J w513829 hJI).2.2.2
  exact fun i j => mem_algebraicClosure_iff.1 (hF i j)
end

theorem w669914 : w813492 := by
  intro D
  refine ⟨fun 𝔱 δ hc hδ hf ω hω => w262607 D 𝔱 δ hc hδ hf ω hω, (w505344 D).toFinset.image w441422, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact w552229 ((w505344 D).mem_toFinset.1 hI)
    · intro h
      obtain ⟨I, hI, rfl⟩ := w183486 h
      exact ⟨I, (w505344 D).mem_toFinset.2 hI, rfl⟩
  · rw [Finset.sum_image fun I _ J _ h => w824810 h]
    exact w970280
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro ε hε
      rw [Finset.coe_image] at hε
      obtain ⟨I, hI, rfl⟩ := hε
      exact w324839 ((w505344 D).mem_toFinset.1 hI)
    · rw [Submodule.span_le]
      rintro _ ⟨ω, hω, rfl⟩
      exact w380595 hω
  · intro ε hε
    rw [Finset.mem_image] at hε
    obtain ⟨I, hI, rfl⟩ := hε
    refine ⟨w832683 ((w505344 D).mem_toFinset.1 hI), fun ε' hε' w713276 => ?_⟩
    rw [Finset.mem_image] at hε'
    obtain ⟨J, w513829, rfl⟩ := hε'
    exact w683995 ((w505344 D).mem_toFinset.1 hI) ((w505344 D).mem_toFinset.1 w513829) fun h => w713276 (h ▸ rfl)

end w581521.w248003
