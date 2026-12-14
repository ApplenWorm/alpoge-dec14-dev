module
public import P.M63656

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

private theorem w752376 {R : Type} [CommRing R] {f : PowerSeries R} {L : ℕ}
    (h : PowerSeries.X ^ L ∣ f) : PowerSeries.X ^ (L - 1) ∣ PowerSeries.derivative (R := R) f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [PowerSeries.coeff_derivative, h (k + 1) (by omega), zero_mul]

private theorem w694040 {k : Type} [Field k] {W : k[X][X]} {a b : ℕ} (h : w027929 W a)
    (hab : a ≤ b) : w027929 W b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

private theorem w642139 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {t y f : K} {g i : ℕ} {H : ℝ} (hf : v208099 F t y g H f) (hi : i ≤ g) :
    v208099 F t y (g + g) H (t ^ i * f) := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, heq⟩ := hf
  have h0 : ht (0 : F) ≤ H := by
    have := w081617 (B.natDegree + 1)
    rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at this
  refine ⟨Polynomial.C (Polynomial.X ^ i) * A, B, hB, ⟨?_, fun k => ?_⟩, by omega, fun k j => ?_,
    w081617, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := hA.2 k
    omega
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact w318764 _ _
    · exact h0
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← mul_assoc, mul_comm (aeval t B), mul_assoc, heq]
    simp

private theorem w990536 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : x + 2 ≤ G x :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 x)

private theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) : ∀ k x, x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (w016201 hG k x).trans ((Nat.le_add_right _ 2).trans (w990536 hG _))

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    G^[k] x ≤ G^[l] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact hG.1.iterate k (w016201 hG d x)

private theorem w434738 {G G' : ℕ → ℕ} (hL : Lift G G') (g D₀ m : ℕ)
    (hm : m ≤ (g + 1) * (D₀ + 1)) : G (G^[3] (g + g + m)) + 2 ≤ G' (g + D₀) := by
  have hG := hL.1
  have h1 : g + g + m ≤ G (g + D₀) := by
    refine le_trans ?_ (hG.2 (g + D₀))
    calc g + g + m ≤ (g + D₀ + 2) ^ 2 := by nlinarith
      _ ≤ (g + D₀ + 2) ^ (g + D₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G^[4] (g + g + m) ≤ G^[5] (g + D₀) := by
    rw [Function.iterate_succ_apply G 4 (g + D₀)]
    exact hG.1.iterate 4 h1
  calc G (G^[3] (g + g + m)) + 2 = G^[4] (g + g + m) + 2 := by
        rw [Function.iterate_succ_apply' G 3]
    _ ≤ G (G^[4] (g + g + m)) := w990536 hG _
    _ ≤ G (G^[5] (g + D₀)) := hG.1 h2
    _ = G^[6] (g + D₀) := (Function.iterate_succ_apply' G 5 _).symm
    _ ≤ G^[99] (g + D₀) := w496146 hG (by norm_num) _
    _ ≤ G' (g + D₀) := hL.2 _

public theorem w308917 : w885514 := by
  intro w511009 w831082 w155938 w164660 w732015 w926984 w829275 hAlg _ w762939 w403742 G G' w922230 _ w991390 F K
    _ _ _ _ 𝓑 P₀ y g D₀ H q P z w406222 w193656 w851784 w606282 v w626674
  classical
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hG := w922230.1
  set n := Fintype.card 𝓑.v185394 with hn
  set D₁ := G' (g + D₀) with w731726
  have w341762 : D₀ ≤ D₁ :=
    (by omega : D₀ ≤ g + D₀).trans ((w016201 hG 99 _).trans (w922230.2 _))
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((w193656 j).2.2 𝓑.t (Or.inl rfl)).1
  have hy : ∀ j, y ∈ (q j).1 := fun j => ((w193656 j).2.2 y (Or.inr (Or.inl rfl))).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _) ((w193656 j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  obtain ⟨S, hSc, hSd⟩ := w511009 w762939 F K 𝓑 y H q P z w193656 w851784 w606282 v
  obtain ⟨ψ, u, φ, w032352, w774950, w831456, hψs, hφ, w186671⟩ :=
    w831082 F K 𝓑 y H q P z v S w193656 w851784 w606282 hSc hSd
  have hu0 : ∀ j, PowerSeries.constantCoeff (u j) =
      algebraMap F (AlgebraicClosure F) (v080867 (q j) 𝓑.t) := by
    intro j
    have := w774950 j ⟨_, ht j⟩
    rw [w032352 j (ht j)] at this
    exact this
  have hK : ∀ e, ∃ p r : (AlgebraicClosure F)[X], e ≤ n → r.coeff 0 = 1 ∧ p.natDegree ≤ D₀ ∧
      r.natDegree ≤ D₀ ∧ PowerSeries.X ^ D₁ ∣ (r : PowerSeries _) * φ e - (p : PowerSeries _) := by
    intro e
    by_cases he : e ≤ n
    · obtain ⟨p, r, h⟩ := w829275 _ (φ e) D₀ D₁ w341762 fun D h1 h2 => by
        have := w186671 e he D
        rw [w626674 e he D h1 h2] at this
        exact this.symm
      exact ⟨p, r, fun _ => h⟩
    · exact ⟨0, 1, fun h => absurd h he⟩
  choose p r hpr using hK
  obtain ⟨σ, hσ⟩ := w155938 (AlgebraicClosure F) 𝓑.v185394 u D₀ D₁ p r
    (fun i j h => by
      simp only [hu0] at h
      exact w851784.1 ((algebraMap F (AlgebraicClosure F)).injective h))
    (fun j e he h => by
      rw [hu0] at h
      apply w851784.2.1 j e he
      apply (algebraMap F (AlgebraicClosure F)).injective
      rw [h, map_natCast])
    (fun e he => by
      obtain ⟨hr0, hp, hr, hd⟩ := hpr e he
      refine ⟨hr0, hp, hr, ?_⟩
      rw [show (r e : PowerSeries _) * ∏ j, ((e : PowerSeries _) - u j) - (p e : PowerSeries _) *
          ∏ j, -u j = ((r e : PowerSeries _) * φ e - (p e : PowerSeries _)) *
          ∏ j, -u j by rw [← hφ e he]; ring]
      exact dvd_mul_of_dvd_left hd _)
  choose W hW using fun j => (hσ j).2.2
  have hT := fun j => w164660 w403742 F K 𝓑 (q j) (AlgebraicClosure F) (ht j) (σ j) (w193656 j).1
    (by rw [(hσ j).2.1, hu0])
  choose χ w358694 w549795 w430986 w380964 w043854 w494665 using hT
  have w763468 : ∀ j f, PowerSeries.X ^ D₁ ∣ ψ j f - χ j f := fun j =>
    w494665 j (ψ j) D₁ (w774950 j) (fun f h => by rw [w032352 j (ht j)]; exact w831456 j f h)
      (by rw [w032352 j (ht j)]; exact dvd_sub_comm.mp (hσ j).1)
  set m := (n + 1) * (D₀ + 1) with hm
  have w575453 : m ≤ (g + 1) * (D₀ + 1) := Nat.mul_le_mul_right _ (by have := w406222.card_le; omega)
  set N := G^[3] (g + g + m) with hN
  have w254376 : g + g + m ≤ N := w016201 hG 3 _
  have w287166 : 2 ≤ N := by
    have w694113 : G^[3] (g + g + m) = G (G^[2] (g + g + m)) := Function.iterate_succ_apply' G 2 _
    have := w990536 hG (G^[2] (g + g + m))
    omega
  have w831592 : G m ≤ N :=
    (hG.1 (by omega : m ≤ g + g + m)).trans (w496146 hG (by norm_num : 1 ≤ 3) _)
  have hSA := w732015 G hG w991390
  have hβ : ∀ b, ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) =
      PowerSeries.C (v b) := by
    intro b
    set β := ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) -
      PowerSeries.C (v b) with w499597
    suffices β = 0 from sub_eq_zero.mp this
    have hdvd : PowerSeries.X ^ (D₁ - 1) ∣ β := by
      have : β = ∑ j, ((χ j ⟨_, hs j b⟩ - ψ j ⟨_, hs j b⟩) *
          PowerSeries.derivative (R := AlgebraicClosure F) (σ j) +
          ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j - u j)) := by
        rw [w499597, ← hψs b (fun j => hs j b), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub]
        ring
      rw [this]
      refine Finset.dvd_sum fun j _ => dvd_add (dvd_mul_of_dvd_left ?_ _)
        ((w752376 (hσ j).1).mul_left _)
      exact (pow_dvd_pow _ (Nat.sub_le D₁ 1)).trans (dvd_sub_comm.mp (w763468 j _))
    obtain ⟨-, -, h3⟩ := w991390 (AlgebraicClosure F) N
    obtain ⟨-, h2, -⟩ := w991390 (AlgebraicClosure F) m
    obtain ⟨h1, -, -⟩ := w991390 (AlgebraicClosure F) (G N)
    let c : 𝓑.v185394 → PowerSeries (AlgebraicClosure F) := fun j =>
      if PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0 then 0 else χ j ⟨_, hs j b⟩
    let d : 𝓑.v185394 → PowerSeries (AlgebraicClosure F) := fun j =>
      PowerSeries.derivative (R := AlgebraicClosure F) (σ j)
    have hcd : ∑ j, c j * d j = ∑ j, χ j ⟨_, hs j b⟩ *
        PowerSeries.derivative (R := AlgebraicClosure F) (σ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
      · simp [c, d, hz]
      · simp [c, d, hz]
    have hA : ∀ x : 𝓑.v185394 ⊕ 𝓑.v185394, ∃ V : (AlgebraicClosure F)[X][X], V ≠ 0 ∧ w027929 V N ∧
        V.eval₂ Polynomial.coeToPowerSeries.ringHom (Sum.elim c d x) = 0 := by
      rintro (j | j)
      · by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
        · refine ⟨Polynomial.X, Polynomial.X_ne_zero, ⟨by rw [Polynomial.natDegree_X]; omega,
            fun i => ?_⟩, by simp [c, hz]⟩
          rw [Polynomial.coeff_X]
          split_ifs <;> simp
        · have := hSA F K P₀ 𝓑.t y (q j) (AlgebraicClosure F) (χ j) (g + g) m H (𝓑.s b) (ht j)
            (hs j b) (hy j) w406222.model (w694040 w406222.degree (by omega))
            (w642139 (w406222.basis b.1).2 (by have := b.2.isLt; have := w406222.w119525 b.1; omega))
            (w430986 j) (w043854 j hz) ⟨W j, (hW j).1, (hW j).2.1, by rw [w358694 j]; exact (hW j).2.2⟩
          simp only [Sum.elim_inl, c, hz, ↓reduceIte]
          exact this
      · obtain ⟨V, hV0, w165578, w790689⟩ := h2 (σ j) ⟨W j, (hW j).1, (hW j).2.1, (hW j).2.2⟩
        exact ⟨V, hV0, w694040 w165578 w831592, w790689⟩
    let eqv := Fintype.equivFin (𝓑.v185394 ⊕ 𝓑.v185394)
    let a : Fin (Fintype.card (𝓑.v185394 ⊕ 𝓑.v185394)) → PowerSeries (AlgebraicClosure F) :=
      fun i => Sum.elim c d (eqv.symm i)
    let p₀ : MvPolynomial (Fin (Fintype.card (𝓑.v185394 ⊕ 𝓑.v185394))) (AlgebraicClosure F) :=
      ∑ j, MvPolynomial.X (eqv (.inl j)) * MvPolynomial.X (eqv (.inr j)) - MvPolynomial.C (v b)
    have hp₀ : MvPolynomial.aeval a p₀ = ∑ j, c j * d j - PowerSeries.C (v b) := by
      simp [p₀, a]
    have w589940 : p₀.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    have w393177 := h3 _ a (Polynomial.X - Polynomial.C p₀) β
      (by have := w406222.card_le; rw [Fintype.card_sum]; omega) (fun i => hA (eqv.symm i))
      (by rw [Polynomial.natDegree_X_sub_C]; omega)
      (fun k => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · split_ifs <;> simp
        · split_ifs
          · exact w589940.trans w287166
          · simp)
      (by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _)
      (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change β - MvPolynomial.aeval a p₀ = 0
        rw [hp₀, hcd, sub_self])
    refine h1 β w393177 ((pow_dvd_pow _ ?_).trans hdvd)
    have := w434738 w922230 g D₀ m w575453
    rw [← hN, ← w731726] at this
    omega
  exact w926984 hAlg F K 𝓑 (AlgebraicClosure F) (fun j => (q j).1) χ v ht hs (fun j => (w193656 j).1)
    w406222.smooth w430986 (fun j f => by rw [w358694 j]; exact w380964 j f _)
    (fun j => by rw [w358694 j]; exact w043854 j)
    (fun j => ⟨W j, (hW j).1, by rw [w358694 j]; exact (hW j).2.2⟩)
    (fun b => by simp only [w358694]; exact hβ b)

end w387988.w897473
