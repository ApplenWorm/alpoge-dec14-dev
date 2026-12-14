module
public import P.M86413
import P.M56140
import P.M69208

@[expose] public section

noncomputable section
namespace w387988.w430892.w840643
open MvPolynomial w439130.V.w618655

private theorem w910200 {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 0 :=
  ⟨X none, X_ne_zero _, w721313 _, by simp⟩

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 1 := by
  have hX : w526300 (X none : MvPolynomial (Option τ) ℤ) = 1 := w289370 _ _
  have h1 : w526300 (1 : MvPolynomial (Option τ) ℤ) = 1 := by
    simpa using w289370 (0 : Option τ →₀ ℕ) (1 : ℤ)
  refine ⟨X none - 1, fun h => ?_, (w712935).2 ⟨(totalDegree_sub _ _).trans ?_, ?_⟩, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · simp
  · rw [sub_eq_add_neg]
    refine (w187810 _ _).trans ?_
    rw [w423254, hX, h1]
    norm_num

theorem w904254 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (S : w192698) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.w778601 g θ P o ξ C) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (σ : Fin n → Fin S.ω.g) (w107972 : ∀ i j, S.w911943 (D i) P (σ j) = if i = j then 1 else 0)
    (w575570 : ∀ i j, D i (algebraMap C Ω (Γ.u j)) = 0)
    (w477261 : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      D' = ∑ s, S.w911943 D' P (σ s) • D s) (i : Fin n) (l : Fin (S.r + 1)) :
    w854558 (G^[3] g) (Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t) (D i (ξ l)) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨-, w890316, -, -, -, -, -, w188932, -⟩ := hT.1
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t
  let E : w198150 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := y, indep := Γ.basis.1 }
  have w839725 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have w840286 : S.r + 1 ≤ g := hD.2.2.2.1
  have w351038 : Fintype.card Γ.T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using Finset.card_le_univ Γ.T
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ g := by
    have h1 := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hg1 : 1 ≤ g := by omega
  have hθ : w854558 g y (algebraMap S.k Ω θ) := by
    obtain ⟨μ, hμ0, w611074, w741145⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, w611074.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k Ω).toIntAlgHom μ
      rw [w741145, map_zero] at h
      exact h.symm
  have : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have w998288 : ∀ f : S.E, IsAlgebraic ℚ (algebraMap S.E Ω f) := fun f =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
  have hb : ∀ t : Γ.T, ∃ v : Derivation S.E Ω Ω,
      ∀ s, v (y s) = Sum.elim (fun _ => (0 : Ω)) (fun t' : Γ.T => if t' = t then 1 else 0) s := by
    intro t
    obtain ⟨D₀, w341762⟩ := w671996.v682046 (E := ℚ) (C := Ω) (K := Ω) Γ.basis.1
      (Sum.elim (fun _ => (0 : Ω)) fun t' : Γ.T => if t' = t then 1 else 0)
    obtain ⟨v, w573381⟩ := w671996.w141057 (E := ℚ) (C := S.E) (K := Ω) D₀ fun f =>
      w671996.w787316 D₀ (w998288 f)
    exact ⟨v, fun s => (w573381 _).trans (w341762 s)⟩
  choose b hb using hb
  have hbu : ∀ t j, b t (algebraMap C Ω (Γ.u j)) = 0 := fun t j => hb t (Sum.inl j)
  have w990943 : ∀ t t' : Γ.T, b t (ξ t') = if t' = t then 1 else 0 := fun t t' => hb t (Sum.inr t')
  have w670132 : ∀ (t : Γ.T) (l : Fin (S.r + 1)), w854558 (G g) y (b t (ξ l)) := by
    intro t l
    refine w188932 E g ((b t).restrictScalars ℚ) (ξ l) ⟨hcard, hcard, fun s => ?_⟩ (Γ.size l)
    change w854558 g y (b t (y s))
    rw [hb t s]
    rcases s with j | t'
    · exact (w568469 y).mono hg1
    · simp only [Sum.elim_inr]
      split_ifs
      · exact (w354289 y).mono hg1
      · exact (w568469 y).mono hg1
  have w354342 : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      ∀ x, D' x = ∑ t : Γ.T, D' (ξ t) * b t x := by
    intro D' hD' x
    let D'' : Derivation S.E Ω Ω := D' - ∑ t : Γ.T, D' (ξ t) • b t
    have w431364 : ∀ z, D'' z = D' z - ∑ t : Γ.T, D' (ξ t) * b t z := fun z => by
      simp only [D'', Derivation.sub_apply, w910200, Derivation.smul_apply, smul_eq_mul]
    have h0 : D'' x = 0 := by
      refine w671996.w715105 (D''.restrictScalars ℚ) (S := Set.range y) ?_
        (Γ.basis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j | t', rfl⟩
      · change D'' (algebraMap C Ω (Γ.u j)) = 0
        rw [w431364, hD' j, Finset.sum_eq_zero fun t _ => by rw [hbu t j, mul_zero], sub_zero]
      · change D'' (ξ t') = 0
        rw [w431364, Finset.sum_eq_single t' (fun t _ ht => by rw [w990943 t t', if_neg (Ne.symm ht), mul_zero])
          (by simp), w990943, if_pos rfl, mul_one, sub_self]
    rw [w431364] at h0
    exact sub_eq_zero.1 h0
  have w863052 : ∀ (D' : Derivation S.E Ω Ω) a, S.w911943 D' P a = ∑ l, aeval ξ (S.ω.c a o l) * D' (ξ l) :=
    fun D' a => w120989 S Γ.w821796 Γ.w994966 D' a
  let M : Matrix (Fin n) Γ.T Ω := fun s t => S.w911943 (b t) P (σ s)
  let N : Matrix Γ.T (Fin n) Ω := fun t i => D i (ξ t)
  have hNM : N * M = 1 := by
    ext t' t
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := DFunLike.congr_fun (w477261 (b t) (hbu t)) (ξ t')
    rw [w910200, w990943] at h
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    simp only [N, M]
    rw [h]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hMN : M * N = 1 := by
    ext s i'
    have h1 : (if s = i' then (1 : Ω) else 0) = S.w911943 (D i') P (σ s) := by
      rw [w107972 i' s]
      by_cases h : s = i'
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [Matrix.mul_apply, Matrix.one_apply, h1]
    simp only [M, N, w863052, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w354342 (D i') (w575570 i') (ξ l), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have w990578 : Fintype.card Γ.T = n := by
    let f : (Γ.T → Ω) ≃ₗ[Ω] (Fin n → Ω) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  have hn : n ≤ g := by omega
  let e : Fin n ≃ Γ.T := (Fintype.equivFinOfCardEq w990578).symm
  let M' : Matrix (Fin n) (Fin n) Ω := M.submatrix id e
  have w495075 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have w557112 : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse w495075
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv w495075, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  choose q hq hqc using fun s l => hD.2.2.2.2.2.2.2 (σ s) o l
  let w191565 : Option (Fin (S.r + 1)) → Ω := fun o' => o'.elim (algebraMap S.k Ω θ) ξ
  have hc : ∀ s l, aeval ξ (S.ω.c (σ s) o l) = aeval w191565 (q s l) := fun s l => by
    rw [w607049.w294349 θ (q s l) w191565 rfl, hqc s l]
    rfl
  let w : Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1)) → Ω := Sum.elim w191565 fun p => b p.1 (ξ p.2)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ) :=
    fun s s' => ∑ l, rename Sum.inl (q s l) * X (Sum.inr (e s', l))
  have hA : A.map (aeval w) = M' := by
    ext s s'
    change aeval w (A s s') = S.w911943 (b (e s')) P (σ s)
    rw [w863052]
    simp only [A, map_sum, map_mul, aeval_rename, aeval_X]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc s l]
    rfl
  have w914168 : ∀ s s', v992012 (2 * g + 1) (A s s') := by
    intro s s'
    have h := v992012.v078602 Finset.univ (fun l => rename Sum.inl (q s l) *
      (X (Sum.inr (e s', l)) : MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ))
      (fun l _ => ((hq s l).rename Sum.inl).mul (w721313 _))
    refine h.mono ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have w873591 : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      (∀ s s', v992012 (2 * g + 1) (B s s')) → v992012 (G g) B.det := by
    intro B hB
    refine (v992012.det B hB).mono ?_
    rw [Fintype.card_fin]
    calc n * (2 * g + 1 + n) ≤ (g + 2) * (3 * (g + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) * (g + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have w428092 : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      aeval w B.det = (B.map (aeval w)).det := fun B => RingHom.map_det (aeval w).toRingHom B
  have w854262 : ∀ t, w913216 (G g) w (N t i) := by
    intro t
    let B := A.updateRow i (Pi.single (e.symm t) 1)
    have hB : B.map (aeval w) = M'.updateRow i (Pi.single (e.symm t) 1) := by
      ext s s'
      simp only [B, Matrix.map_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      · exact congrFun (congrFun hA s) s'
    have w287275 : ∀ s s', v992012 (2 * g + 1) (B s s') := by
      intro s s'
      simp only [B, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact w002415 _
        · exact w231464 _
      · exact w914168 s s'
    refine ⟨B.det, A.det, w873591 B w287275, w873591 A w914168, ?_, ?_⟩
    · rw [w428092, hA]
      exact w557112
    · rw [w428092, w428092, hA, hB, hN t, mul_inv_cancel_left₀ w557112]
  have hw : ∀ v, w854558 (G g) y (w v) := by
    rintro ((_ | l) | ⟨t, l⟩)
    · exact hθ.mono (w839725 g)
    · exact (Γ.size l).mono (w839725 g)
    · exact w670132 t l
  have w679712 : ∀ t, w854558 (G (G g)) y (N t i) := fun t => (w890316 E (G g) _).1 w (N t i) hw (w854262 t)
  have w521540 : g ≤ G (G g) := (w839725 g).trans (w839725 (G g))
  show w854558 (G (G (G g))) y (D i (ξ l))
  refine w188932 E (G (G g)) ((D i).restrictScalars ℚ) (ξ l) ⟨hcard.trans w521540, hcard.trans w521540, fun v => ?_⟩
    ((Γ.size l).mono w521540)
  rcases v with j | t
  · change w854558 (G (G g)) y (D i (algebraMap C Ω (Γ.u j)))
    rw [w575570 i j]
    exact (w568469 y).mono (hg1.trans w521540)
  · exact w679712 t

end w387988.w430892.w840643
