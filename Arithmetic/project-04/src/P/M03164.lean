module
public import P.M78313
public import P.M70547
public import P.M91751
public import P.M22491
public import P.M58005

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem w463137 [IsGalois ℚ L] (a b : F →+* L) :
    ∃ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b := by
  let χ : a.toRatAlgHom.fieldRange ≃ₐ[ℚ] b.toRatAlgHom.fieldRange :=
    (AlgHom.equivFieldRange a.toRatAlgHom).symm.trans (AlgHom.equivFieldRange b.toRatAlgHom)
  refine ⟨χ.liftNormal L, RingHom.ext fun y => ?_⟩
  have h := χ.liftNormal_commutes L (AlgHom.equivFieldRange a.toRatAlgHom y)
  have hχ : χ (AlgHom.equivFieldRange a.toRatAlgHom y) = AlgHom.equivFieldRange b.toRatAlgHom y := by
    simp [χ]
  rw [hχ] at h
  exact h

omit [NumberField F] in
private theorem w812654 (f : Frame W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    (f.J ((s : L →+* L).comp a)).det = (f.J a).det := by
  have hS := w497469 f s a
  rcases f.w347741 s a with h | h
  · have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul] at h'
    exact mul_left_cancel₀ hS (by linear_combination -h')
  · have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_mul] at h'
    norm_num at h'
    exact mul_left_cancel₀ hS (by linear_combination -h')

private abbrev w886908 : MulAction (L ≃ₐ[ℚ] L) (F →+* L) where
  smul s a := (s : L →+* L).comp a
  one_smul _ := RingHom.ext fun _ => rfl
  mul_smul _ _ _ := RingHom.ext fun _ => rfl

private def w444331 (a b : F →+* L) : Subgroup (L ≃ₐ[ℚ] L) :=
  letI := w886908 (F := F) (L := L)
  MulAction.stabilizer (L ≃ₐ[ℚ] L) (a, b)

omit [NumberField F] in
private theorem w759219 {a b : F →+* L} {s : L ≃ₐ[ℚ] L} :
    s ∈ w444331 a b ↔ (s : L →+* L).comp a = a ∧ (s : L →+* L).comp b = b := by
  let _ := w886908 (F := F) (L := L)
  exact MulAction.mem_stabilizer_iff.trans Prod.ext_iff

private theorem w016029 (a b : F →+* L) {d : ℕ} (hd : finrank ℚ F ≤ d) :
    (w444331 a b).index ≤ d ^ 2 := by
  let _ := w886908 (F := F) (L := L)
  have : Finite (F →+* L) := Finite.of_equiv _ (RingHom.equivRatAlgHom F L).symm
  have hc : Nat.card (F →+* L) ≤ d :=
    (Nat.card_congr (RingHom.equivRatAlgHom F L)).trans_le ((card_algHom_le_finrank ℚ F L).trans hd)
  change (MulAction.stabilizer (L ≃ₐ[ℚ] L) (a, b)).index ≤ d ^ 2
  rw [MulAction.index_stabilizer]
  calc (MulAction.orbit (L ≃ₐ[ℚ] L) (a, b)).ncard ≤ Nat.card ((F →+* L) × (F →+* L)) :=
        Set.ncard_le_card _
    _ = Nat.card (F →+* L) * Nat.card (F →+* L) := Nat.card_prod _ _
    _ ≤ d * d := Nat.mul_le_mul hc hc
    _ = d ^ 2 := (sq d).symm

private theorem w977295 [IsGalois ℚ L] (H : Subgroup (L ≃ₐ[ℚ] L)) :
    finrank ℚ (IntermediateField.fixedField H) = H.index := by
  have h2 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) L
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [IntermediateField.finrank_fixedField_eq_card H, ← IsGalois.card_aut_eq_finrank ℚ L,
    ← H.card_mul_index] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans (mul_comm _ _))

private theorem w250080 (hp : p ≠ 2) {A J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) (w513829 : J.det ≠ 0) (h₁ : A * J = J * A) (h₂ : A * J = -(J * A)) : False := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have h0 : (2 : ZMod p) • (J * A) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h₁]
    rw [h₂, neg_add_cancel]
  have w817069 : J * A = 0 := (smul_eq_zero.mp h0).resolve_left h2
  have h' := congrArg Matrix.det w817069
  rw [Matrix.det_mul, Matrix.det_zero] at h'
  exact mul_ne_zero w513829 hA h'

private theorem w211765 {T Y g J : Matrix (Fin 2) (Fin 2) (ZMod p)} {k : ZMod p}
    (hT : T.det ≠ 0) (hY : Y.det ≠ 0) (h : T * Y = k • (Y * g))
    (hn : T * J = J * T ∨ T * J = -(J * T)) :
    g * (Y⁻¹ * J * Y) = Y⁻¹ * J * Y * g ∨ g * (Y⁻¹ * J * Y) = -(Y⁻¹ * J * Y * g) := by
  have w388665 : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have w413901 : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y w388665
  have w272685 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y w388665
  have hk : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_zero] at h'
    exact mul_ne_zero hT hY h'
  have hg : g = k⁻¹ • (Y⁻¹ * T * Y) := by
    rw [Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, w413901, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hk, one_smul]
  have hc : ∀ X Z : Matrix (Fin 2) (Fin 2) (ZMod p), Y⁻¹ * X * Y * (Y⁻¹ * Z * Y) = Y⁻¹ * (X * Z) * Y := by
    intro X Z
    rw [show Y⁻¹ * X * Y * (Y⁻¹ * Z * Y) = Y⁻¹ * X * (Y * Y⁻¹) * Z * Y by simp only [Matrix.mul_assoc],
      w272685, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hg, Matrix.smul_mul, Matrix.mul_smul, hc, hc]
  rcases hn with hn | hn
  · left
    rw [hn]
  · right
    rw [hn, Matrix.mul_neg, Matrix.neg_mul, smul_neg]

private theorem w451792 (hp : p ≠ 2) {Γ : Type} [Group Γ]
    (g : Γ → Matrix (Fin 2) (Fin 2) (ZMod p)) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (w513829 : J.det ≠ 0)
    (hg : ∀ s, (g s).det ≠ 0)
    (hmul : ∀ s t, ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ g (s * t) = ε • (g s * g t))
    (hn : ∀ s, g s * J = J * g s ∨ g s * J = -(J * g s)) :
    ∃ K : Subgroup Γ, K.index ≤ 2 ∧ ∀ s ∈ K, g s * J = J * g s := by
  have w491196 : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = J * A → C * J = J * C →
      A * C * J = J * (A * C) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hNN : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = -(J * A) → C * J = -(J * C) →
      A * C * J = J * (A * C) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  have w226095 : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = J * A → C * J = -(J * C) →
      A * C * J = -(J * (A * C)) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have w415848 : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = -(J * A) → C * J = J * C →
      A * C * J = -(J * (A * C)) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.neg_mul, Matrix.mul_assoc]
  have hsC : ∀ (ε : ZMod p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)), A * J = J * A →
      ε • A * J = J * (ε • A) := by
    intro ε A hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  have hsN : ∀ (ε : ZMod p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)), A * J = -(J * A) →
      ε • A * J = -(J * (ε • A)) := by
    intro ε A hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_neg]
  have hex : ∀ s, g s * J = J * g s → g s * J = -(J * g s) → False := fun s h₁ h₂ =>
    w250080 hp (hg s) w513829 h₁ h₂
  have w730356 : ∀ s t, (g s * J = J * g s ↔ g t * J = J * g t) → g (s * t) * J = J * g (s * t) := by
    intro s t hst
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    rcases hn s with hs | hs
    · exact hsC ε _ (w491196 _ _ hs (hst.mp hs))
    · rcases hn t with ht | ht
      · exact (hex s (hst.mpr ht) hs).elim
      · exact hsC ε _ (hNN _ _ hs ht)
  have w948489 : ∀ s t, g s * J = J * g s → g t * J = -(J * g t) →
      g (s * t) * J = -(J * g (s * t)) := by
    intro s t hs ht
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    exact hsN ε _ (w226095 _ _ hs ht)
  have w667001 : ∀ s t, g s * J = -(J * g s) → g t * J = J * g t →
      g (s * t) * J = -(J * g (s * t)) := by
    intro s t hs ht
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    exact hsN ε _ (w415848 _ _ hs ht)
  have h1 : g 1 * J = J * g 1 := by
    have h := w730356 1 1 Iff.rfl
    rwa [one_mul] at h
  have hinv : ∀ s, g s⁻¹ * J = J * g s⁻¹ ↔ g s * J = J * g s := by
    intro s
    constructor
    · intro h
      rcases hn s with hs | hs
      · exact hs
      · have h' := w948489 s⁻¹ s h hs
        rw [inv_mul_cancel] at h'
        exact (hex 1 h1 h').elim
    · intro h
      rcases hn s⁻¹ with hs | hs
      · exact hs
      · have h' := w667001 s⁻¹ s hs h
        rw [inv_mul_cancel] at h'
        exact (hex 1 h1 h').elim
  let K : Subgroup Γ :=
    { carrier := {s | g s * J = J * g s}
      mul_mem' := fun {s t} hs ht => w730356 s t (iff_of_true hs ht)
      one_mem' := h1
      inv_mem' := fun {s} hs => (hinv s).mpr hs }
  refine ⟨K, ?_, fun s hs => hs⟩
  by_cases w264725 : ∀ s, g s * J = J * g s
  · rw [show K = ⊤ from eq_top_iff.mpr fun s _ => w264725 s, Subgroup.index_top]
    norm_num
  push Not at w264725
  obtain ⟨x, hx⟩ := w264725
  have hsurj : Function.Surjective fun c : Bool => cond c (x : Γ ⧸ K) ((1 : Γ) : Γ ⧸ K) := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    by_cases hy : g y * J = J * g y
    · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
      show g (1⁻¹ * y) * J = J * g (1⁻¹ * y)
      rw [inv_one, one_mul]
      exact hy
    · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
      exact w730356 _ _ (iff_of_false (fun h => hx ((hinv x).mp h)) hy)
  rw [Subgroup.index_eq_card]
  calc Nat.card (Γ ⧸ K) ≤ Nat.card Bool := Nat.card_le_card_of_surjective _ hsurj
    _ = 2 := by simp

private theorem w847726 {B : ℕ → ℕ} (hB : w873721 B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (hj : w420111 W ≠ 0) (hj' : w420111 W ≠ 1728) (w672386 : w182528 W) {d : ℕ}
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (w386718 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L)
    {Y : Matrix (Fin 2) (Fin 2) (ZMod p)} (hY : Y.det ≠ 0)
    (hrel : ∀ s ∈ w444331 a b, ∃ k : ZMod p, f.S s b * Y = k • (Y * f.S s a)) :
    Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y) := by
  have := f.w196243
  have hp2 : p ≠ 2 := by omega
  have w388665 : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hY)
  have w413901 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY)
  have w492696 : (f.J b).det = (f.J a).det := by
    obtain ⟨s₀, rfl⟩ := w463137 a b
    exact w812654 f s₀ a
  have w513829 : ∀ c, (f.J c).det ≠ 0 := fun c => by simpa using (f.w933886 c).2 0
  have w084432 : (Y⁻¹ * f.J b * Y).det = (f.J a).det := by rw [Matrix.det_conj' w388665, w492696]
  have w193623 : w903213 (Y⁻¹ * f.J b * Y) := by
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, w413901, Matrix.one_mul]
      exact (f.w933886 b).1
    · rw [Matrix.det_conj' w388665]
      exact (f.w933886 b).2 x
  have hG : ∀ s : w444331 a b, (s : L →+* L).comp a = a ∧ (s : L →+* L).comp b = b :=
    fun s => w759219.mp s.2
  have hmul : ∀ s t : w444331 a b, ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S ↑(s * t) a = ε • (f.S s a * f.S t a) := by
    intro s t
    obtain ⟨ε, hε, h⟩ := w865086 f hj hj' hp s t a
    rw [(hG t).1] at h
    exact ⟨ε, hε, h⟩
  obtain ⟨K₁, hK₁, w136891⟩ := w451792 hp2 (fun s : w444331 a b => f.S s a)
    (f.J a) (w513829 a) (fun s => w497469 f s a) hmul fun s => by
      have h := f.w347741 s a
      rwa [(hG s).1] at h
  obtain ⟨K₂, hK₂, w293767⟩ := w451792 hp2 (fun s : w444331 a b => f.S s a)
    (Y⁻¹ * f.J b * Y) (w084432 ▸ w513829 a) (fun s => w497469 f s a) hmul fun s => by
      obtain ⟨k, hk⟩ := hrel s s.2
      have h := f.w347741 s b
      rw [(hG s).2] at h
      exact w211765 (w497469 f s b) hY hk h
  have w916062 : ((K₁ ⊓ K₂).map (w444331 a b).subtype).index ≤ 4 * d ^ 2 := by
    rw [Subgroup.index_map_subtype]
    calc (K₁ ⊓ K₂).index * (w444331 a b).index ≤ (2 * 2) * d ^ 2 :=
          Nat.mul_le_mul (Subgroup.index_inf_le.trans (Nat.mul_le_mul hK₁ hK₂))
            (w016029 a b hd)
      _ = 4 * d ^ 2 := by norm_num
  have w795580 : finrank ℚ (IntermediateField.fixedField ((K₁ ⊓ K₂).map (w444331 a b).subtype)) ≤
      60 * d ^ 2 := by
    rw [w977295]
    omega
  by_cases w890153 : ∀ s ∈ (K₁ ⊓ K₂).map (w444331 a b).subtype, w503992 (f.S s a)
  · exfalso
    have h := w515688 hB f hΔ hj hj' w672386 hp a _
      (fun s hs => ⟨(w759219.mp (Subgroup.map_subtype_le _ hs)).1, w890153 s hs⟩) w795580
    omega
  push Not at w890153
  obtain ⟨_, hs, hns⟩ := w890153
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := Subgroup.mem_map.mp hs
  rcases w358031 hp2 (f.w933886 a) w193623 w084432 (w136891 t ht₁) (w293767 t ht₂)
    hns with h | h
  · left
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w413901, Matrix.one_mul]
  · right
    rw [← neg_neg (f.J a), ← h, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w413901,
      Matrix.one_mul]

theorem w855438 {B : ℕ → ℕ} (hB : w873721 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : w420111 W ≠ 0) (hj' : w420111 W ≠ 1728) (w672386 : w182528 W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (w386718 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (w640087 : w891620 X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, w891620 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0) :
    X₀.map ((↑) : ℤ → ZMod p) * f.J a = f.J b * X₀.map ((↑) : ℤ → ZMod p) ∨ X₀.map ((↑) : ℤ → ZMod p) * f.J a = -(f.J b * X₀.map ((↑) : ℤ → ZMod p)) := by
  refine w847726 hB f hΔ hj hj' w672386 hd hp w386718 a b hY fun s hs => ?_
  obtain ⟨hsa, w718680⟩ := w759219.mp hs
  have hX' : w891620 X₀ (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
    rw [hsa, w718680]
    exact w640087
  obtain ⟨k, hk⟩ := w526476 f hΔ hj hj' hp s a b w640087 (by rw [hsa, w718680]; exact hgen)
  exact ⟨k, hk⟩

end w387988.v622112
