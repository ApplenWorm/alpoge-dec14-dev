module
public import P.M48005

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

variable {g M : ℕ}

def w985030 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks γ.toBlocks₂₂ (-γ.toBlocks₂₁) (-γ.toBlocks₁₂) γ.toBlocks₁₁

def w990283 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j)
    fun j => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j

def w340681 (c : w935068 g M) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => ((c.1 j : ℕ) : ℤ)) fun j => ((c.2 j : ℕ) : ℤ)

def w368602 (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

def w057075 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) : w935068 g M :=
  (fun j => w368602 hM (v (Sum.inl j)), fun j => w368602 hM (v (Sum.inr j)))

def w049040 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (c : w935068 g M) : w935068 g M :=
  w057075 hM
    (w985030 γ *ᵥ w340681 c + ((M / 2 : ℕ) : ℤ) • w990283 γ)

theorem w233078 (hM : 0 < M) (x : ℤ) : (((w368602 hM x : Fin M) : ℕ) : ℤ) = x % M := by
  simp only [w368602]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem w205570 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) :
    w340681 (w057075 hM v) = fun i => v i % M := by
  funext i
  rcases i with j | j <;>
    simp only [w340681, w057075, Sum.elim_inl, Sum.elim_inr,
      w233078]

theorem w376966 (c : w935068 g M) (i : Fin g ⊕ Fin g) :
    0 ≤ w340681 c i ∧ w340681 c i < M := by
  rcases i with j | j <;> simp only [w340681, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨by positivity, by exact_mod_cast Fin.isLt _⟩

theorem w664579 :
    Function.Injective (w340681 : w935068 g M → Fin g ⊕ Fin g → ℤ) := by
  intro c₁ c₂ h
  refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · have := congrFun h (Sum.inl j)
    simp only [w340681, Sum.elim_inl] at this
    exact_mod_cast this
  · have := congrFun h (Sum.inr j)
    simp only [w340681, Sum.elim_inr] at this
    exact_mod_cast this

theorem w257738 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    w985030 γ = -(J (Fin g) ℤ * γ * J (Fin g) ℤ) := by
  conv_rhs => rw [← fromBlocks_toBlocks γ]
  simp [w985030, J, fromBlocks_multiply, fromBlocks_neg]

theorem w960885 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : w985030 γ * γᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  calc w985030 γ * γᵀ = -(J (Fin g) ℤ * (γ * J (Fin g) ℤ * γᵀ)) := by
        simp only [w257738, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, J_squared, neg_neg]

theorem w012294 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : γᵀ * w985030 γ = 1 :=
  mul_eq_one_comm.mp (w960885 hγ)

private theorem w372897 {ι : Type*} [Fintype ι] {m : ℤ} (N : Matrix ι ι ℤ)
    {v w : ι → ℤ} (h : ∀ i, v i ≡ w i [ZMOD m]) (i : ι) :
    (N *ᵥ v) i ≡ (N *ᵥ w) i [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h j)) _

private theorem w918026 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {m : ℤ} {v w : Fin g ⊕ Fin g → ℤ}
    (h : ∀ i, (w985030 γ *ᵥ v) i ≡ (w985030 γ *ᵥ w) i [ZMOD m])
    (i : Fin g ⊕ Fin g) : v i ≡ w i [ZMOD m] := by
  have := w372897 γᵀ h i
  rwa [mulVec_mulVec, mulVec_mulVec, w012294 hγ, one_mulVec,
    one_mulVec] at this

theorem w221137 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) :
    Function.Injective (w049040 γ hM) := by
  intro c₁ c₂ h
  apply w664579
  have h' := congrArg w340681 h
  simp only [w049040, w205570] at h'
  funext i
  have w245098 : w340681 c₁ i ≡ w340681 c₂ i [ZMOD M] :=
    w918026 hγ (fun k => Int.ModEq.add_right_cancel' _ (congrFun h' k)) i
  have h₁ := w376966 c₁ i
  have h₂ := w376966 c₂ i
  unfold Int.ModEq at w245098
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at w245098

def w214951 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) : w935068 g M ≃ w935068 g M :=
  Equiv.ofBijective _ (w221137 hγ hM).bijective_of_finite

theorem w073445 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (c : w935068 g M) :
    w214951 hγ hM c = w049040 γ hM c := rfl


def w782663 (w : Fin g ⊕ Fin g → ℤ) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => (w (Sum.inl j)).toNat, fun j => (w (Sum.inr j)).toNat)

def w778485 (e : (Fin g → ℕ) × (Fin g → ℕ)) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (e.1 j : ℤ)) fun j => (e.2 j : ℤ)

def w505006 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (e : (Fin g → ℕ) × (Fin g → ℕ)) : (Fin g → ℕ) × (Fin g → ℕ) :=
  w782663 fun i => (w985030 γ *ᵥ w778485 e) i % 2

private theorem w482053 {w : Fin g ⊕ Fin g → ℤ} (hw : ∀ i, 0 ≤ w i) :
    w778485 (w782663 w) = w := by
  funext i
  rcases i with j | j <;> simp only [w778485, w782663, Sum.elim_inl, Sum.elim_inr] <;>
    exact Int.toNat_of_nonneg (hw _)

private theorem w582086 (e : (Fin g → ℕ) × (Fin g → ℕ)) :
    w782663 (w778485 e) = e := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [w782663, w778485]

private theorem w880961 {e : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (i : Fin g ⊕ Fin g) : 0 ≤ w778485 e i ∧ w778485 e i < 2 := by
  rcases i with j | j
  · simp only [w778485, Sum.elim_inl]
    exact ⟨by positivity, by exact_mod_cast (he j).1⟩
  · simp only [w778485, Sum.elim_inr]
    exact ⟨by positivity, by exact_mod_cast (he j).2⟩

private theorem w018984 {e e' : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (w681963 : e' ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (h : ∀ i, w778485 e i ≡ w778485 e' i [ZMOD 2]) : e = e' := by
  rw [← w582086 e, ← w582086 e']
  congr 1
  funext i
  have h₁ := w880961 he i
  have h₂ := w880961 w681963 i
  have := h i
  unfold Int.ModEq at this
  omega

theorem w679635 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    Set.BijOn (w505006 γ) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}
      {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
  have hmaps : ∀ w : Fin g ⊕ Fin g → ℤ,
      w782663 (fun i => w i % 2) ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
    intro w j
    simp only [w782663]
    constructor <;> omega
  have hnn : ∀ (w : Fin g ⊕ Fin g → ℤ) (i : Fin g ⊕ Fin g), 0 ≤ w i % 2 := fun w i => by omega
  refine ⟨fun e _ => hmaps _, fun e he e' w681963 h => ?_, fun e he => ?_⟩
  · apply w018984 he w681963
    refine w918026 hγ fun i => ?_
    have := congrArg w778485 h
    simp only [w505006, w482053 (hnn _)] at this
    exact congrFun this i
  · refine ⟨w782663 fun i => (γᵀ *ᵥ w778485 e) i % 2, hmaps _, ?_⟩
    apply w018984 (hmaps _) he
    intro i
    simp only [w482053 (hnn _)]
    have h₁ : (w985030 γ *ᵥ fun i => (γᵀ *ᵥ w778485 e) i % 2) i ≡
        (w985030 γ *ᵥ (γᵀ *ᵥ w778485 e)) i [ZMOD 2] :=
      w372897 _ (fun k => Int.mod_modEq _ _) i
    rw [mulVec_mulVec, w960885 hγ, one_mulVec] at h₁
    exact (Int.mod_modEq _ _).trans h₁

def w472361 (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  fun i => 4 * v i / M % 2

theorem w555304 (c : w935068 g M) :
    w581133 M c = w782663 (w472361 M (w340681 c)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [w581133, w782663, w472361, w340681, Sum.elim_inl,
      Sum.elim_inr] <;>
    · rw [← Int.toNat_natCast (_ / M % 2)]
      congr 1

theorem w623666 (c : w935068 g M) :
    w451533 M c ↔ ∀ i, (M : ℤ) ∣ 4 * w340681 c i := by
  simp only [w451533, Sum.forall, w340681, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2⟩
  · intro h j
    exact ⟨by exact_mod_cast h.1 j, by exact_mod_cast h.2 j⟩

theorem w906828 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : 0 < M) (h2 : 2 ∣ M) {c : w935068 g M} (hc : w451533 M c) :
    w451533 M (w049040 γ hM c) ∧
      w581133 M (w049040 γ hM c) = w505006 γ (w581133 M c) := by
  rw [w623666] at hc ⊢
  set v := w340681 c
  set L := w985030 γ
  set s := w990283 γ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have w527116 : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
  set q : Fin g ⊕ Fin g → ℤ := fun i => 4 * v i / M
  have hq : ∀ i, 4 * v i = M * q i := fun i => (Int.mul_ediv_cancel' (hc i)).symm
  have w549564 : ∀ i, 4 * (L *ᵥ v) i = M * (L *ᵥ q) i := by
    intro i
    have h4 : (4 : ℤ) • v = (M : ℤ) • q := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hq k
    have := congrFun (congrArg (L *ᵥ ·) h4) i
    rw [mulVec_smul, mulVec_smul] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hv' : ∀ i, w340681 (w049040 γ hM c) i =
      ((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) % M := by
    intro i
    simp only [w049040, w205570, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, L, v, s]
  have w036682 : ∀ i, 4 * w340681 (w049040 γ hM c) i =
      M * ((L *ᵥ q) i + 2 * s i - 4 * (((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) / M)) := by
    intro i
    rw [hv', Int.emod_def]
    linear_combination w549564 i - 2 * s i * w527116
  refine ⟨fun i => ⟨_, w036682 i⟩, ?_⟩
  rw [w555304, w555304, w505006,
    w482053 (fun i => by simp only [w472361]; omega)]
  congr 1
  funext i
  simp only [w472361]
  rw [w036682 i, Int.mul_ediv_cancel_left _ hM'.ne']
  have h₁ : (L *ᵥ fun i => q i % 2) i ≡ (L *ᵥ q) i [ZMOD 2] :=
    w372897 _ (fun k => Int.mod_modEq _ _) i
  unfold Int.ModEq at h₁
  change _ = (L *ᵥ fun i => q i % 2) i % 2
  omega

theorem w864447 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (h2 : 2 ∣ M)
    (T : Finset (w935068 g M)) (hT : w699993 M T) :
    w699993 M (T.map (w214951 hγ hM).toEmbedding) := by
  obtain ⟨hq, hbij⟩ := hT
  have hΦ := w679635 hγ
  have hact := fun c (hc : c ∈ T) => w906828 (γ := γ) hM h2 (hq c hc)
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hx
    exact (hact c hc).1
  · intro x hx
    rw [Finset.coe_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    simp only [Equiv.coe_toEmbedding, w073445, (hact c hc).2]
    exact hΦ.mapsTo (hbij.mapsTo hc)
  · intro x hx y hy hxy
    rw [Finset.coe_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, w073445, (hact c hc).2,
      (hact d hd).2] at hxy ⊢
    rw [hbij.injOn hc hd (hΦ.injOn (hbij.mapsTo hc) (hbij.mapsTo hd) hxy)]
  · intro e he
    obtain ⟨e', w681963, rfl⟩ := hΦ.surjOn he
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn w681963
    refine ⟨w214951 hγ hM c, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact ⟨c, hc, rfl⟩
    · rw [w073445, (hact c hc).2]

end w439130.w611278
