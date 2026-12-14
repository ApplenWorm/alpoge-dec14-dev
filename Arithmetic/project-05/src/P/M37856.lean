module
public import P.M11172
public import P.M44924
import P.M56140
import P.M69208

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w367575
open MvPolynomial w439130.V.w618655

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (w424165 hG) d _

theorem w310582 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h1 : 2 * b + 2 ≤ (b + 2) ^ 2 := by nlinarith
  exact h1.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ b + 2)).trans (hG.2 b))

private theorem v964026 {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem w688653 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.w126505 o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.v080867 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [v964026, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.w164313, w473788.v080867, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) : w854558 2 y 1 := by
  refine ⟨X none - 1, fun h => ?_, (w721313 _).v121055 (w002415 1), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 0 :=
  ⟨X none, X_ne_zero _, w721313 _, by simp⟩

theorem w904254 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) {g m : ℕ} {k : Type} [Field k] [NumberField k]
    {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
    (hD : w605312 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.w126505 o ξ) {a : Fin Φ.n → Fin ω.g}
    (ha : ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) {T : Finset (Fin (r + 1))}
    (hT : IsTranscendenceBasis ℚ (fun t : T => ξ t)) (hm : g ≤ m) (hξ : ∀ l, w854558 m (fun t : T => ξ t) (ξ l))
    (i : Fin Φ.n) (l : Fin (r + 1)) : w854558 (G^[10] m) (fun t : T => ξ t) (Φ.D i (ξ l)) := by
  classical
  obtain ⟨w571516, w890316, -, -, -, -, -, w188932, -⟩ := hL
  set y : T → K := fun t => ξ t with hy
  let E : w198150 := { K := K, τ := T, y := y, indep := hT.1 }
  have w974735 : ∀ {i j : ℕ} {x : K}, i ≤ j → w854558 (G^[i] m) y x → w854558 (G^[j] m) y x :=
    fun hij h => h.mono (w496146 hG hij m)
  have w424931 : ∀ {i : ℕ} {x : K}, w854558 (G (G^[i] m)) y x → w854558 (G^[i + 1] m) y x := fun h => by
    rwa [Function.iterate_succ_apply']
  have w840286 : r + 1 ≤ g := hD.2.2.2.1
  have w990578 : Fintype.card T ≤ m := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    rw [Fintype.card_coe]
    omega
  have w763151 : ∀ i, m ≤ G^[i] m := fun i => Function.id_le_iterate_of_id_le (w424165 hG) i m
  have h2 : 2 ≤ G m := le_trans (by omega) (w310582 hG m)
  have hθ : w854558 g y (algebraMap k K θ) := by
    obtain ⟨μ, hμ0, w611074, w741145⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, w611074.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
      rw [w741145, map_zero] at h
      exact h.symm
  obtain ⟨b, hb⟩ := w671996.w996701 (E := ℚ) (C := K) (K := K) hT
  have w354342 : ∀ (D : Derivation ℚ K K) x, D x = ∑ t, D (y t) * b t x := by
    intro D x
    have hr : ∀ s, b.repr D s = D (y s) := by
      intro s
      have h := congrArg (fun D' : Derivation ℚ K K => D' (y s)) (b.sum_repr D)
      simp only [v964026, Derivation.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    conv_lhs => rw [← b.sum_repr D]
    simp only [v964026, Derivation.smul_apply, smul_eq_mul, hr]
  have w670132 : ∀ t l, w854558 (G^[2] m) y (b t (ξ l)) := by
    intro t l
    refine w424931 (w188932 E (G m) (b t) (ξ l) ⟨(w990578.trans (w763151 1)), (w990578.trans (w763151 1)), fun s => ?_⟩
      ((hξ l).mono (w763151 1)))
    change w854558 (G m) y (b t (y s))
    rw [hb]
    split_ifs
    · exact (w354289 y).mono h2
    · exact (w568469 y).mono (by omega)
  let M : Matrix (Fin Φ.n) T K := fun j t => ω.v080867 (a j) o ξ (b t)
  have hM : ∀ j t, w854558 (G^[3] m) y (M j t) := by
    intro j t
    choose q hq hqc using fun l => hD.2.2.2.2.2.2.2 (a j) o l
    let w191565 : Option (Fin (r + 1)) → K := fun o' => o'.elim (algebraMap k K θ) ξ
    have hc : ∀ l, aeval ξ (ω.c (a j) o l) = aeval w191565 (q l) := fun l => by
      rw [w607049.w294349 θ (q l) w191565 rfl, hqc l]
      rfl
    let w : Option (Fin (r + 1)) ⊕ Fin (r + 1) → K := Sum.elim w191565 fun l => b t (ξ l)
    let P : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ := ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
    have hP : v992012 (G^[2] m) P := by
      have h := v992012.v078602 Finset.univ (fun l => rename Sum.inl (q l) *
        (X (Sum.inr l) : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ))
        (fun l _ => ((hq l).rename Sum.inl).mul (w721313 _))
      refine h.mono ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have w417284 : G m ≤ G^[2] m := by simpa using w496146 hG (by omega : 1 ≤ 2) m
      have := w310582 hG m
      omega
    have hx : M j t = aeval w P := by
      simp only [M, P, w473788.v080867, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc l]
      rfl
    refine w424931 ((w890316 E (G^[2] m) _).1 w (M j t) (fun v => ?_)
      ⟨P, 1, hP, w002415 _, by simp, by rw [map_one, one_mul, hx]⟩)
    rcases v with (_ | l) | l
    · exact hθ.mono (hm.trans (w763151 2))
    · exact (hξ l).mono (w763151 2)
    · exact w670132 t l
  let N : Matrix T (Fin Φ.n) K := fun t i => Φ.D i (ξ t)
  have w107972 : ∀ (D : Derivation k K K) j, ω.v080867 (a j) o ξ D = ∑ t, M j t * D (y t) := by
    intro D j
    have hx : ∀ x, D x = ∑ t, D (y t) * b t x := fun x => w354342 (D.restrictScalars ℚ) x
    calc ω.v080867 (a j) o ξ D = ∑ l', aeval ξ (ω.c (a j) o l') * ∑ t, D (y t) * b t (ξ l') :=
          Finset.sum_congr rfl fun l' _ => by rw [hx (ξ l')]
      _ = ∑ t, M j t * D (y t) := by
          simp only [M, w473788.v080867, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l' _ => by ring
  have hMN : M * N = 1 := by
    ext j i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := w107972 (Φ.D i') j
    rw [Φ.w164313, ha] at h
    rw [← h]
    by_cases hij : i' = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hNM : N * M = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨v, w573381⟩ := w671996.w141057 (E := ℚ) (C := k) (K := K) (b t) fun f =>
      w671996.w787316 (b t) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
    have hvb : (⇑v : K → K) = ⇑(b t) := funext w573381
    have hrep : ∀ j, Φ.D.repr v j = M j t := by
      intro j
      have h := w688653 Φ v (a j)
      simp only [ha, apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h
      rw [← h]
      change ω.v080867 (a j) o ξ v = ω.v080867 (a j) o ξ (b t)
      rw [hvb]
    have hvx : v (ξ s) = ∑ j, M j t * Φ.D j (ξ s) := by
      conv_lhs => rw [← Φ.D.sum_repr v]
      simp only [v964026, Derivation.smul_apply, smul_eq_mul, hrep]
    rw [w573381] at hvx
    change b t (y s) = _ at hvx
    rw [hb] at hvx
    simp only [N]
    rw [show (∑ j, Φ.D j (ξ s) * M j t) = ∑ j, M j t * Φ.D j (ξ s) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, ← hvx]
    by_cases hst : s = t
    · subst hst
      simp
    · simp [hst, Ne.symm hst]
  have hcard : Fintype.card T = Φ.n := by
    let f : (T → K) ≃ₗ[K] (Fin Φ.n → K) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one]) (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  let e : Fin Φ.n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin Φ.n) (Fin Φ.n) K := M.submatrix id e
  have w495075 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have w557112 : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse w495075
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv w495075, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  have w203073 : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin, ← hcard]
    exact w990578.trans (w763151 3)
  have h3 : 2 ≤ G^[3] m := h2.trans (by simpa using w496146 hG (by omega : 1 ≤ 3) m)
  have hM' : ∀ (A : Matrix (Fin Φ.n) (Fin Φ.n) K), (∀ j j', A j j' = M' j j' ∨ A j j' = 0 ∨ A j j' = 1) →
      w854558 (G^[4] m) y A.det := by
    intro A hA
    refine w424931 ((w890316 E (G^[3] m) (Fin Φ.n)).2 A w203073 fun j j' => ?_)
    rcases hA j j' with h | h | h <;> rw [h]
    · exact hM j (e j')
    · exact (w568469 y).mono (by omega)
    · exact (w354289 y).mono h3
  have w958389 : ∀ t, w854558 (G^[6] m) y (N t i) := by
    intro t
    rw [hN t]
    have hd := hM' M' fun j j' => Or.inl rfl
    have hu := hM' (M'.updateRow i (Pi.single (e.symm t) 1)) fun j j' => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have hinv := w424931 (w571516 E (G^[4] m) _ _ hd hd).2.2.2.1
    exact w424931 (w571516 E (G^[5] m) _ _ hinv (w974735 (by omega) hu)).2.1
  refine w974735 (by omega : 7 ≤ 10) (w424931 (w188932 E (G^[6] m) ((Φ.D i).restrictScalars ℚ) (ξ l)
    ⟨w990578.trans (w763151 6), w990578.trans (w763151 6), fun s => w958389 s⟩ ((hξ l).mono (w763151 6))))

end w367575
end w387988.w430892
