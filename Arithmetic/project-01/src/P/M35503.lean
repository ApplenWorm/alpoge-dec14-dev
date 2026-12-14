module
public import P.M90199
public import P.M35996
public import P.M72534

@[expose] public section

noncomputable section
namespace w439130.w364882
namespace w112699

open w439130.V.w618655 w439130.w077964
open scoped Nat

section Main

theorem w917919 {G G' : ℕ → ℕ} (hL : Lift G G') (hN : w319901 G) {g : ℕ} {τ κ : Type} [Fintype
    τ]
    [Fintype κ] (f : κ → MvPolynomial τ ℤ) (hc : Fintype.card τ + Fintype.card κ ≤ G^[6] g)
    (hb : ∀ j, v992012 (G^[6] g) (f j)) (hz : ∀ x : τ → ℂ, ∃ j,
        MvPolynomial.aeval x (f j) ≠ 0) {k : Type}
    [Field k] (hk : ((G' g)! : k) ≠ 0) (y : τ → k) : ∃ j, MvPolynomial.aeval y (f j) ≠ 0 := by
  by_contra hy
  push Not at hy
  have hmem := hN (G^[6] g) τ κ f hc hb hz
  have w441061 : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)
  have h0 : ((G (G^[6] g))! : k) = 0 := by
    have := w441061 hmem
    rw [RingHom.mem_ker] at this
    simpa using this
  have hle : G (G^[6] g) ≤ G' g := Lift.le hL (i := 7) (Function.iterate_succ_apply' G 6 g).symm.le
      (by norm_num)
  obtain ⟨c, hc'⟩ := Nat.factorial_dvd_factorial hle
  exact hk (by rw [hc', Nat.cast_mul, h0, zero_mul])

theorem w169921 {G : ℕ → ℕ} (hG : w767388 G) {g c a b : ℕ} (hc : c ≤ g) (ha : a ≤ g) (hb : b ≤ g) :
    a * ((g + 1) * g + 1) ^ c + b * ((g + 1) * g + 1) ^ c + 1 + ((g + 1) * 2 ^ g +
      (1 + a * ((g + 1) * g + 1) ^ c) * (1 + b * ((g + 1) * g + 1) ^ c) + 1) ≤ G^[6] g ∧ g + 2 ≤
          G^[6] g := by
  generalize hM : ((g + 1) * g + 1) ^ c = M
  have h0 : (g + 1) * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hG.2 g))
    nlinarith
  have hM2 : M ≤ G^[2] g := hM ▸ w767388.v049081 hG h0 (hc.trans (w767388.w016201 hG 1 g))
  have hg2 : g ≤ G^[2] g := w767388.w016201 hG 2 g
  have w998494 : g * M ≤ G^[3] g := w767388.v904578 hG hg2 hM2
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (w767388.up hG (w767388.w397981 hG g) (by norm_num
      : 2 ≤ 3))
  have w221869 : 1 + g * M ≤ G^[4] g := w767388.v707039 hG h1 w998494
  have hsq : (1 + g * M) * (1 + g * M) ≤ G^[5] g := w767388.v904578 hG w221869 w221869
  have h2g : 2 ^ g ≤ G^[1] g := w767388.w089393 hG (i := 0) le_rfl
  have hg1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; have := w767388.w188650 hG g; omega
  have hP : (g + 1) * 2 ^ g ≤ G^[2] g := w767388.v904578 hG hg1 h2g
  have hab : (1 + a * M) * (1 + b * M) ≤ (1 + g * M) * (1 + g * M) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have haM : a * M ≤ g * M := Nat.mul_le_mul_right _ ha
  have w774095 : b * M ≤ g * M := Nat.mul_le_mul_right _ hb
  have w754179 : 10 ≤ G^[5] g := le_trans (by norm_num) (w767388.up hG (w767388.w397981 hG g) (by
      norm_num : 2 ≤ 5))
  have w713293 : 10 * G^[5] g ≤ G^[6] g := w767388.v904578 hG w754179 le_rfl
  have e1 : g * M ≤ G^[5] g := w767388.up hG w998494 (by norm_num)
  have e2 : (g + 1) * 2 ^ g ≤ G^[5] g := w767388.up hG hP (by norm_num)
  have w694113 : g ≤ G^[5] g := w767388.up hG hg2 (by norm_num)
  constructor <;> linarith

theorem w798276 {σ : Type*} {k : Type*} [Field k] (ω : k) (P : MvPolynomial (Option σ)
    ℤ) :
    (spec σ ω P).totalDegree ≤ P.totalDegree := by
  refine w695807.w380315 _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (MvPolynomial.totalDegree_C ω).le.trans (Nat.zero_le _)
    | some s => exact (MvPolynomial.totalDegree_X s).le
  · rw [eq_intCast, show ((c : MvPolynomial σ k)) = MvPolynomial.C (c : k) by simp,
      MvPolynomial.totalDegree_C]

theorem w598824 {G G' : ℕ → ℕ} (hL : Lift G G') (hN : w319901 G) {g : ℕ} {σ : Type}
    [Fintype σ]
    {Φ : Polynomial ℤ} {W : Polynomial (MvPolynomial (Option σ) ℤ)} (hσ : Fintype.card σ ≤ g)
    (w469143 : Φ.natDegree ≤ g) (w140745 : ∀ i,
        (Φ.coeff i).natAbs ≤ 2 ^ g) (w939007 : W.Monic) (w703229 : w596923 g W)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → Irreducible (W.map (spec σ ω)))
    {k : Type} [Field k] {ω : k} (hk : ((G' g)! : k) ≠ 0) (w977743 : Polynomial.aeval ω Φ = 0)
    {A B : Polynomial (MvPolynomial σ k)} (hA : A.Monic) (hB : B.Monic) (hAB : A * B = W.map (spec
        σ ω))
    (w353262 : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0)
    (hAD : ∀ j, (A.coeff j).totalDegree ≤ (g + 1) * g) (hBD : ∀ j,
        (B.coeff j).totalDegree ≤ (g + 1) * g) :
    False := by
  classical
  have hab : A.natDegree + B.natDegree = W.natDegree := by
    rw [← w939007.natDegree_map (spec σ ω), ← hAB, hA.natDegree_mul hB]
  have w948687 := w703229.1
  have w535100 : A.natDegree ≤ g := by omega
  have hbg : B.natDegree ≤ g := by omega
  let y : w791034 σ ((g + 1) * g) A.natDegree B.natDegree → k := fun u => match u with
    | none => ω
    | some (Sum.inl (j, e)) => (A.coeff j).coeff (mono e)
    | some (Sum.inr (j, e)) => (B.coeff j).coeff (mono e)
  have w026327 : ∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0 := by
    refine (w914028 Φ W y).2 ⟨w977743, ?_⟩
    rw [← hAB]
    exact congrArg₂ (· * ·) (w984354 hA hAD) (w984354 hB hBD)
  have hz : ∀ x : w791034 σ ((g + 1) * g) A.natDegree B.natDegree → ℂ,
      ∃ j, MvPolynomial.aeval x (eqns Φ W j) ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨w609280, hWx⟩ := (w914028 Φ W x).1 hx
    obtain ⟨hgA, w143579⟩ := w589900 (D := (g + 1) * g) A.natDegree fun j e => x (some (Sum.inl
        (j, e)))
    obtain ⟨hgB, w600512⟩ := w589900 (D := (g + 1) * g) B.natDegree fun j e => x (some (Sum.inr
        (j, e)))
    exact w199918 hgA hgB hWx.symm (by rw [w143579, w600512]; exact w353262) (hC _ w609280)
  obtain ⟨hs1, w344415⟩ := w169921 hL.1 hσ w535100 hbg
  have w390048 : (W.natDegree + 1) * 2 ^ g ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  have hb : ∀ j, v992012 (G^[6] g) (eqns Φ W j) := fun j => by
    obtain ⟨h1, h2⟩ := w358081 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) Φ W
        w703229 w469143 w140745 j
    refine ⟨h1.trans w344415, h2.trans (le_trans ?_ Nat.lt_two_pow_self.le)⟩
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  have hcard : Fintype.card (w791034 σ ((g + 1) * g) A.natDegree B.natDegree) +
      Fintype.card (Option (w474416 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree)
          W)) ≤ G^[6] g := by
    have h1 := w005985 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W
    have h2 := w551880 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W w703229
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun,
      Fintype.card_coe]
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  obtain ⟨j, hj⟩ := w917919 hL hN (eqns Φ W) hcard hb hz hk y
  exact hj (w026327 j)

end Main

end w112699

open w112699 in
theorem w917086 : w325337 := by
  intro G G' hL hN g σ _ Φ W hσ w469143 w140745 w939007 w703229 hC k _ ω hk w977743
  classical
  by_contra hirr
  have w284395 : (W.map (spec σ ω)).Monic := w939007.map _
  obtain ⟨A, B, hA, hB, hAB, w353262⟩ := w662458 w284395 hirr
  have hn : (W.map (spec σ ω)).natDegree = W.natDegree := w939007.natDegree_map _
  have w000035 : ∀ i ≤ (W.map (spec σ ω)).natDegree,
      ((W.map (spec σ ω)).coeff i).totalDegree + (g + 1) * i ≤
      (g + 1) * (W.map (spec σ ω)).natDegree := by
    intro i hi
    rw [hn] at hi ⊢
    rw [Polynomial.coeff_map]
    rcases hi.lt_or_eq with hi | rfl
    · have h1 := (w798276 ω (W.coeff i)).trans (w703229.2 i).1
      have h2 := Nat.mul_le_mul_left (g + 1) (Nat.succ_le_of_lt hi)
      nlinarith
    · rw [w939007.coeff_natDegree, map_one, MvPolynomial.totalDegree_one]
      omega
  have hAD := w145695 (Nat.succ_pos g) hA hB hAB w000035
  have hBD := w145695 (Nat.succ_pos g) hB hA (by rw [mul_comm, hAB]) w000035
  have hab : A.natDegree + B.natDegree = W.natDegree := by rw [← hn, ← hAB, hA.natDegree_mul hB]
  have w948687 := w703229.1
  exact w598824 hL hN hσ w469143 w140745 w939007 w703229 hC hk w977743 hA hB hAB w353262
    (fun j => (hAD j).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun j => (hBD j).trans (Nat.mul_le_mul_left _ (by omega)))

end w439130.w364882
