import Mathlib
import P.M41171
import P.M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace w733392.w556726.w221342

open w733392.w556726 w733392.w556726.A w733392.G MvPolynomial

noncomputable section

lemma w117332 {σ : Type} (s : σ) : w061632 (X s : MvPolynomial σ ℤ) = 1 := by
  rw [X, w688363.w594352]; rfl

lemma w676315 {σ : Type} (a b c : MvPolynomial σ ℤ) : w061632 (a * b * c) ≤ w061632 a * w061632 b * w061632 c :=
  (w688363.w311333 _ _).trans (Nat.mul_le_mul_right _ (w688363.w311333 _ _))

lemma w965708 (i : Fin 4) : w061632 (w001209 i) ≤ 6 := by
  have h1 : w061632 (C 3 * w526532 i ^ 2) ≤ 3 := by
    refine (w688363.w311333 _ _).trans ?_
    rw [w688363.w249352]
    have := w688363.w711681 (w526532 i) 2
    rw [w526532, w117332, one_pow] at this
    rw [w526532]; simpa using Nat.mul_le_mul_left 3 this
  have h2 : w061632 (C 2 * w084578 (w325014 i) * w526532 i) ≤ 2 := by
    refine (w676315 _ _ _).trans ?_
    rw [w688363.w249352, w084578, w526532, w117332, w117332]; simp
  have h3 : w061632 (w084578 (w672854 i)) ≤ 1 := by rw [w084578, w117332]
  unfold w001209
  refine (w688363.w932969 _ _).trans ?_
  refine (Nat.add_le_add_right (w688363.w932969 _ _) _).trans ?_
  omega

lemma w076851 (i : Fin 4) : (w001209 i).totalDegree ≤ 2 := by
  unfold w001209 w526532 w084578
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    refine (Nat.zero_add _).le.trans ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [totalDegree_C, totalDegree_X, totalDegree_X]
  · rw [totalDegree_X]; omega

lemma w012523 (v : Fin 4 → ℤ) (P : w254209) :
    w579783 v P = ∑ i, C (v i) * (C 2 * w328238 i * pderiv (Sum.inl (Fin.castAdd 4 i)) P +
      w001209 i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) := by
  simp only [w579783, w799296, Derivation.smul_apply, w517678, Derivation.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]

lemma w400461 (v : Fin 4 → ℤ) (P : w254209) :
    w061632 (w579783 v P) ≤ 8 * (∑ i, (v i).natAbs) * P.totalDegree * w061632 P ∧
      (w579783 v P).totalDegree ≤ P.totalDegree + 2 := by
  have hp := w733392.G.w338205
  rw [w012523]
  constructor
  · refine (w688363.w746574 _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (w688363.w311333 _ _).trans ?_
    rw [w688363.w249352]
    have ha : w061632 (C 2 * w328238 i * pderiv (Sum.inl (Fin.castAdd 4 i)) P) ≤
        2 * (P.totalDegree * w061632 P) := by
      refine (w676315 _ _ _).trans ?_
      rw [w688363.w249352, w328238, w117332]
      simpa using Nat.mul_le_mul_left 2 (hp _ (Sum.inl (Fin.castAdd 4 i)) P).1
    have hb : w061632 (w001209 i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) ≤
        6 * (P.totalDegree * w061632 P) :=
      (w688363.w311333 _ _).trans
        (Nat.mul_le_mul (w965708 i) (hp _ (Sum.inl (Fin.natAdd 4 i)) P).1)
    have := Nat.mul_le_mul_left (v i).natAbs ((w688363.w932969 _ _).trans (Nat.add_le_add ha hb))
    calc (v i).natAbs * w061632 _ ≤ (v i).natAbs * (2 * (P.totalDegree * w061632 P) +
          6 * (P.totalDegree * w061632 P)) := this
      _ = 8 * (v i).natAbs * P.totalDegree * w061632 P := by ring
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, w328238, totalDegree_X]
      have := (hp _ (Sum.inl (Fin.castAdd 4 i)) P).2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := (hp _ (Sum.inl (Fin.natAdd 4 i)) P).2
      have := w076851 i
      omega

lemma w709372 (v : Fin 4 → ℤ) (P : w254209) (j : ℕ) :
    ((⇑(w579783 v))^[j] P).totalDegree ≤ P.totalDegree + 2 * j ∧
      w061632 ((⇑(w579783 v))^[j] P) ≤
        w061632 P * (8 * (∑ i, (v i).natAbs) * (P.totalDegree + 2 * j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := w400461 v ((⇑(w579783 v))^[j] P)
    refine ⟨by omega, h1.trans ?_⟩
    set S := 8 * ∑ i, (v i).natAbs
    set Q := (⇑(w579783 v))^[j] P
    have hc : S * (P.totalDegree + 2 * j) ≤ S * (P.totalDegree + 2 * (j + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc S * Q.totalDegree * w061632 Q
        ≤ S * (P.totalDegree + 2 * j) * (w061632 P * (S * (P.totalDegree + 2 * j)) ^ j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = w061632 P * (S * (P.totalDegree + 2 * j)) ^ (j + 1) := by ring
      _ ≤ w061632 P * (S * (P.totalDegree + 2 * (j + 1))) ^ (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

lemma w436341 {s : MvPolynomial (Fin 9) ℤ} (h : w976102 s) : w061632 s ≤ 1 ∧ s.totalDegree ≤ 1 := by
  rcases h with rfl | ⟨j, rfl⟩
  · simp [w061632]
  · rw [w117332, totalDegree_X]; simp

lemma w197493 {σ τ : Type} (lam : σ → MvPolynomial τ ℤ)
    (hl : ∀ s, w061632 (lam s) ≤ 1 ∧ (lam s).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    w061632 (bind₁ lam P) ≤ w061632 P ∧ (bind₁ lam P).totalDegree ≤ P.totalDegree := by
  obtain ⟨h1, h2⟩ := w733392.G.w836432 σ τ P lam
  refine ⟨?_, h2 fun i => (hl i).2⟩
  simpa using h1 1 le_rfl fun i => (hl i).1

lemma w657230 (D T : ℕ) (F : MvPolynomial (Fin 4) ℤ) (w795580 : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) :
    (rename w247689 F).totalDegree ≤ 4 * D ∧ w061632 (rename w247689 F) ≤ D ^ 4 * 2 ^ T := by
  have hr : rename w247689 F = bind₁ (fun i => X (w247689 i)) F := by
    have := bind₁_rename (X : Fin 8 ⊕ Fin 9 → w254209) w247689 F
    rw [bind₁_X_left, AlgHom.id_apply] at this
    exact this
  obtain ⟨hn, hd⟩ := w197493 (fun i => (X (w247689 i) : w254209))
    (fun s => by rw [w117332, totalDegree_X]; simp) F
  rw [hr]
  have hm : ∀ m ∈ F.support, ∀ i, m i < D := fun m hm i =>
    lt_of_le_of_lt (monomial_le_degreeOf i hm) (w795580 i)
  constructor
  · refine hd.trans ?_
    unfold totalDegree
    refine Finset.sup_le fun m hmem => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have := hm m hmem
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    omega
  · refine hn.trans ?_
    unfold w061632
    have hsub : F.support ⊆ (Fintype.piFinset fun _ : Fin 4 => Finset.range D).map
        Finsupp.equivFunOnFinite.symm.toEmbedding := by
      intro m hmem
      rw [Finset.mem_map]
      refine ⟨Finsupp.equivFunOnFinite m, ?_, by simp⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa using hm m hmem i
    have hcard : F.support.card ≤ D ^ 4 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map, Fintype.card_piFinset]
      simp
    calc ∑ m ∈ F.support, (F.coeff m).natAbs ≤ ∑ _m ∈ F.support, 2 ^ T := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := hc m
          have h' : ((F.coeff m).natAbs : ℤ) ≤ 2 ^ T := by rw [Int.natCast_natAbs]; exact this
          exact_mod_cast h'
      _ = F.support.card * 2 ^ T := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D ^ 4 * 2 ^ T := Nat.mul_le_mul_right _ hcard

theorem w004589 (D T k : ℕ) (F : MvPolynomial (Fin 4) ℤ) (w795580 : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) (v : Fin 4 → ℤ) (lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ)
    (hl : ∀ s, w976102 (lam s)) :
    (bind₁ lam ((⇑(w579783 v))^[k] (rename w247689 F))).totalDegree ≤ 4 * D + 2 * k ∧
      w061632 (bind₁ lam ((⇑(w579783 v))^[k] (rename w247689 F))) ≤
        D ^ 4 * 2 ^ T * (8 * (∑ i, (v i).natAbs) * (4 * D + 2 * k)) ^ k := by
  obtain ⟨w579870, w143865⟩ := w657230 D T F w795580 hc
  obtain ⟨w110546, hn1⟩ := w709372 v (rename w247689 F) k
  obtain ⟨hn2, w469865⟩ := w197493 lam (fun s => w436341 (hl s)) ((⇑(w579783 v))^[k] (rename w247689 F))
  refine ⟨w469865.trans (by omega), hn2.trans (hn1.trans (Nat.mul_le_mul w143865 (Nat.pow_le_pow_left ?_ _)))⟩
  exact Nat.mul_le_mul_left _ (by omega)

end

end w733392.w556726.w221342
