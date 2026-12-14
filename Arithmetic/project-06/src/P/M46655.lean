import P.M53534
import P.M95559
import P.M88644

noncomputable section
namespace w439130.w197636
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.w534333 w439130.w056610

private def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w572046 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : w661807 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem w983077 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 (support_add (p := P) (q := Q)),
    w572046 (Finset.subset_union_left (s₂ := Q.support)),
    w572046 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem w502933 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    w661807 (monomial m c) = c.natAbs := by
  classical
  unfold w661807
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem w991755 {σ : Type} : w661807 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, w502933]; rfl

private theorem w542820 {σ : Type} (a : σ) : w661807 (X a : MvPolynomial σ ℤ) = 1 := by
  rw [show (X a : MvPolynomial σ ℤ) = monomial (Finsupp.single a 1) 1 from rfl, w502933]; rfl

private theorem w396325 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w661807]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

private theorem w366653 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  calc w661807 (P * Q)
      = w661807 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, w661807 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := w396325 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (w396325 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => w502933 _ _))
    _ = w661807 P * w661807 Q := by
        unfold w661807
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem w370471 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) :
    w661807 (P ^ k) ≤ w661807 P ^ k := by
  induction k with
  | zero => simp [w991755]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w366653 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem w705428 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, w661807 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w991755]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (w366653 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem w302445 {σ τ R : Type} [CommRing R] (P : MvPolynomial σ ℤ)
    (s : σ → MvPolynomial τ R) (hs : ∀ i, (s i).totalDegree ≤ 1) :
    (aeval s P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m i) (hs i)))
    (le_trans (le_of_eq ?_) (le_totalDegree hm))
  simp only [mul_one]
  rfl

private theorem w504579 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (s : σ → MvPolynomial τ ℤ) (hs : ∀ i, (s i).totalDegree ≤ 1 ∧ w661807 (s i) ≤ 1) :
    v992012 g (aeval s P) := by
  refine ⟨(w302445 P s fun i => (hs i).1).trans hP.1, ?_⟩
  show w661807 _ ≤ _
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w396325 _ _).trans (le_trans (Finset.sum_le_sum fun m _ => ?_) hP.2)
  rw [aeval_monomial, algebraMap_eq]
  refine (w366653 _ _).trans ?_
  rw [C_apply, w502933]
  refine le_trans (Nat.mul_le_mul_left _ ((w705428 _ _).trans ?_)) (le_of_eq (mul_one _))
  calc ∏ i ∈ m.support, w661807 (s i ^ m i) ≤ ∏ i ∈ m.support, 1 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ =>
          (w370471 _ _).trans ((Nat.pow_le_pow_left (hs i).2 _).trans (le_of_eq (one_pow _)))
    _ = 1 := Finset.prod_const_one

private theorem w364256 {σ τ R L : Type} [CommRing R] [CommRing L] (ρ : R →+* L) (v : τ → L)
    (s : σ → MvPolynomial τ R) (f : MvPolynomial σ ℤ) :
    eval₂ ρ v (aeval s f) = aeval (fun i => eval₂ ρ v (s i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact map_intCast (eval₂Hom ρ v) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w387885 {σ τ L : Type} [CommRing L] (w : τ → L) (s : σ → MvPolynomial τ ℤ)
    (f : MvPolynomial σ ℤ) : aeval w (aeval s f) = aeval (fun i => aeval w (s i)) f :=
  w364256 (algebraMap ℤ L) w s f

private theorem w291260 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (v : σ → R)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (v i)) H = φ (aeval v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w492357 {σ R : Type} [CommRing R] [DecidableEq σ] (θ : R) (i : σ)
    (Φ : MvPolynomial (Option σ) ℤ) :
    pderiv i (aeval (fun o : Option σ => o.elim (C θ) X) Φ : MvPolynomial σ R) =
      aeval (fun o : Option σ => o.elim (C θ) X) (pderiv (some i) Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp]
    | some j => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply]; split_ifs <;> simp

private def w226800 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : Fin (n + 2) → L :=
  Fin.cons (α := fun _ => L) 1 (Fin.snoc (α := fun _ => L) (fun j => v (some j)) (v none))

private theorem w995991 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : w226800 v 0 = 1 := by
  simp [w226800]

private theorem w888695 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) :
    w226800 v (Fin.last _) = v none := by
  rw [← Fin.succ_last]; simp [w226800]

private theorem w125395 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    w226800 v j.succ.castSucc = v (some j) := by
  rw [← Fin.succ_castSucc]; simp [w226800]

private theorem w647012 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    w226800 v j.castSucc.succ = v (some j) := by
  simp [w226800]

private theorem w960241 {n : ℕ} {p : Fin (n + 2) → Prop} (h0 : p 0) (hl : p (Fin.last _))
    (hs : ∀ j : Fin n, p j.succ.castSucc) (i : Fin (n + 2)) : p i := by
  refine Fin.cases h0 (fun k => ?_) i
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.succ_last]; exact hl
  · rw [Fin.succ_castSucc]; exact hs j

private theorem w654031 {L : Type} [One L] {n : ℕ} (u : Fin (n + 2) → L) (hu : u 0 = 1) :
    w226800 (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc) = u := by
  funext i
  refine w960241 (p := fun i => w226800 _ i = u i) ?_ ?_ (fun j => ?_) i
  · rw [w995991, hu]
  · rw [w888695]; rfl
  · rw [w125395]; rfl

private def w019116 (n : ℕ) : Option (Fin (n + 2)) → MvPolynomial (Option (Option (Fin n))) ℤ :=
  fun o => o.elim (X none) (w226800 fun o' => X (some o'))

private theorem w290985 (n : ℕ) (o : Option (Fin (n + 2))) :
    (w019116 n o).totalDegree ≤ 1 ∧ w661807 (w019116 n o) ≤ 1 := by
  cases o with
  | none => exact ⟨(totalDegree_X _).le, (w542820 _).le⟩
  | some i =>
    refine w960241 (p := fun i => (w019116 n (some i)).totalDegree ≤ 1 ∧
      w661807 (w019116 n (some i)) ≤ 1) ?_ ?_ (fun j => ?_) i
    · simp only [w019116, Option.elim, w995991, totalDegree_one, w991755]; omega
    · simp only [w019116, Option.elim, w888695]
      exact ⟨(totalDegree_X _).le, (w542820 _).le⟩
    · simp only [w019116, Option.elim, w125395]
      exact ⟨(totalDegree_X _).le, (w542820 _).le⟩

private theorem w488995 {k L : Type} [Field k] [CommRing L] {n : ℕ} (θ : k)
    (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ) (ρ : k →+* L) (v : Option (Fin n) → L) :
    eval₂ ρ v (aeval (fun o : Option (Option (Fin n)) => o.elim (C θ) X) (aeval (w019116 n) Φ)) =
      eval₂ ρ (w226800 v) (aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ) := by
  rw [w364256, w387885, w364256]
  refine congrArg (fun w => aeval w Φ) (funext fun o => ?_)
  cases o with
  | none => simp [w019116]
  | some i =>
    refine w960241 (p := fun i => aeval (fun o => eval₂ ρ v (Option.elim o (C θ) X))
      (w019116 n (some i)) = eval₂ ρ (w226800 v) (Option.elim (some i) (C θ) X)) ?_ ?_ (fun j => ?_) i
    · simp [w019116, w995991]
    · simp [w019116, w888695]
    · simp [w019116, w125395, w647012]

private theorem w276409 {k : Type} [Field k] [Infinite k] {n N : ℕ}
    {Ψ : MvPolynomial (Fin (n + 2)) k} (hΨ : Ψ.IsHomogeneous N)
    (h : ∀ u : Fin (n + 2) → k, u 0 = 1 → eval u Ψ = 0) : Ψ = 0 := by
  have hX : X 0 * Ψ = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, eval_X, map_zero]
    by_cases hw : w 0 = 0
    · rw [hw, zero_mul]
    have hu : w = w 0 • fun i => w i / w 0 := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := w874488.w756502 hΨ (RingHom.id k) (w 0) fun i => w i / w 0
    rw [← hu] at h2
    have h3 : eval (fun i => w i / w 0) Ψ = 0 := h _ (div_self hw)
    change w 0 * eval₂ (RingHom.id k) w Ψ = 0
    rw [h2]
    change w 0 * (w 0 ^ N * eval (fun i => w i / w 0) Ψ) = 0
    rw [h3, mul_zero, mul_zero]
  exact (mul_eq_zero.1 hX).resolve_left (X_ne_zero _)

private theorem w195610 {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n + 2)) k) :
    ∃ (D : ℕ) (H : MvPolynomial (Fin (n + 2)) k), H.IsHomogeneous D ∧
      ∀ (L : Type) [CommRing L] (ρ : k →+* L) (u : Fin (n + 2) → L), u 0 = 1 →
        eval₂ ρ u H = eval₂ ρ u p := by
  refine ⟨p.totalDegree, ∑ d ∈ Finset.range (p.totalDegree + 1),
    X 0 ^ (p.totalDegree - d) * homogeneousComponent d p, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hd' : d ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have := (isHomogeneous_X_pow (R := k) (0 : Fin (n + 2)) (p.totalDegree - d)).mul
      (homogeneousComponent_isHomogeneous d p)
    rwa [Nat.sub_add_cancel hd'] at this
  · intro L _ ρ u hu
    conv_rhs => rw [← sum_homogeneousComponent p]
    simp [hu]

private theorem w045564 {K : Type} [Field K] {m : ℕ} (O : ValuationSubring K) (x : Fin (m + 1) → K)
    (hx : ∀ b, x b ≠ 0) : ∃ b, ∀ i, x i / x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (x i)) ⟨0, Finset.mem_univ _⟩
  refine ⟨b, fun i => ?_⟩
  have hvb : O.valuation (x b) ≠ 0 := (Valuation.ne_zero_iff _).2 (hx b)
  rw [← ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x i) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        by gcongr ?_ * _; exact hb i (Finset.mem_univ _)
    _ = 1 := mul_inv_cancel₀ hvb

private theorem w814784 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (h : g ≤ g') :
    v992012 g' P := (w951798 σ σ g g' P P).1 h hP

private theorem w713215 {σ : Type} (a : σ) : v992012 1 (X a : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.2.1 a

private theorem w359892 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  have := (w951798 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at this

private theorem w327469 {σ : Type} (a : σ) {Q : MvPolynomial σ ℤ} (hQ : v992012 1 Q) :
    v992012 2 (X a - Q) := by
  rw [sub_eq_add_neg]
  exact (w951798 σ σ 1 1 (X a) (-Q)).2.2.2.2.2.1 (w713215 a) ((w951798 σ σ 1 1 Q Q).2.2.2.2.1 hQ)

private theorem w558296 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w721162 {σ : Type} {n : ℕ} (t : Fin n → σ) :
    v992012 n (∏ l, (X (t l) : MvPolynomial σ ℤ)) := by
  have := ((w951798 σ (Fin n) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun l => X (t l))
    fun l _ => w713215 (t l)).2
  simpa using this

private theorem w730172 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) := (w951798 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem w302300 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → τ) :
    v992012 g (rename f P) := (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private def w831083 (P : Pair) (z : Fin (P.n + 2) → P.K) (t : P.K) (w333658 : z 0 = 1) (hz : ∀ i, z i ≠ 0)
    (ht : t ≠ 0) (hadj : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) z t)) = ⊤) :
    Pair where
  K := P.K
  M := P.n + 2
  x := Fin.snoc (α := fun _ => P.K) z t
  x_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact w333658
  x_ne b := by
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [Fin.snoc_last]; exact ht
    · rw [Fin.snoc_castSucc]; exact hz i
  w501751 := hadj
  n := P.n
  w107538 := P.w107538
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem w795726 : w088241 := by
  unfold w088241 w616480
  intro prime model residue w494304 w110700 A e err lang g k _ _ θ n N Φ Ψ hadj w965683 hθ hΦ hn hnN hhom w387345
    F _ _ _ x hx hx0
  have hΨ : Ψ = aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ := rfl
  clear_value Ψ
  beta_reduce
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have w444282 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have w182119 : 2 * g ≤ (g + 2) ^ 6 :=
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w358223 : Ψ ≠ 0 := by
    rintro rfl
    have := w387345 (fun _ => 1) fun i => by simp
    exact one_ne_zero (congrFun this 0)
  have hN2 : 2 ≤ N := by omega
  have w762611 : N ≤ g := by
    rw [← hhom.totalDegree w358223, hΨ]
    refine (w302445 Φ _ fun o => ?_).trans hΦ.1
    cases o with
    | none => simp
    | some i => exact (totalDegree_X _).le
  have hprime : Prime Ψ := prime k (n + 2) N Ψ (by omega) (by omega) hhom w387345
  have hlast : pderiv (Fin.last _) Ψ ≠ 0 := w874488.w212506 hhom hN2 w387345 _
  obtain ⟨P, h, ⟨W⟩⟩ := model k n N Ψ hN2 hhom hprime hlast
  subst h
  have w994600 : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) Ψ = Ψ := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply Ψ
  rw [w994600] at W
  have w434555 : eval₂ W.ι W.z Ψ = 0 := (W.w630204 N Ψ hhom).2 dvd_rfl
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.w630204 (N - 1) _ hhom.pderiv).1 h0
    have w190203 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hhom.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero w190203, hhom.totalDegree hprime.ne_zero] at h1
    omega
  have hz : ∀ i, W.z i ≠ 0 := by
    intro i
    obtain ⟨b, hb⟩ := W.w069986 i
    have := P.x_ne b
    rw [W.w734224, hb] at this
    exact right_ne_zero_of_mul this
  have w875141 : W.ι θ ≠ 0 := (map_ne_zero W.ι).2 w965683
  have w322553 : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))) = ⊤ := by
    rw [eq_top_iff, ← P.w501751, IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    rw [W.w734224 b]
    refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨(W.e b).castSucc, by simp⟩)
    have hγ : W.γ b ∈ IntermediateField.adjoin ℚ {θ} := by rw [hadj]; trivial
    have h1 : W.ι.toRatAlgHom (W.γ b) ∈ (IntermediateField.adjoin ℚ {θ}).map W.ι.toRatAlgHom :=
      (IntermediateField.mem_map _).2 ⟨_, hγ, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
    refine IntermediateField.adjoin_le_iff.2 ?_ h1
    rw [Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin _ _ ⟨Fin.last _, by rw [Fin.snoc_last]; rfl⟩
  set D := eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) with hD
  obtain ⟨f, hf⟩ : ∃ f : Fin (P.n + 1) → P.K, ∀ i, f i = W.z i.castSucc / D := ⟨_, fun _ => rfl⟩
  have w944885 : ∀ i, w287141 P 1 0 (f i) := fun i => by
    rw [hf]; exact w110700 P _ (residue k P N Ψ W hnN hhom w387345 (Fin.castSucc i))
  set P' := w831083 P W.z (W.ι θ) W.z_zero hz w875141 w322553
  obtain ⟨T, hT⟩ : ∃ T : Fin P.n → Fin (P.n + 2 + 1), ∀ l, T l = l.succ.castSucc.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hxc : ∀ i, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have w996984 : ∀ i : Fin P'.M, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have hxl : P'.x (Fin.last _) = W.ι θ := Fin.snoc_last (α := fun _ => P.K) _ _
  have w254762 : P'.x ∘ T = fun l => W.z l.succ.castSucc := by funext l; show P'.x (T l) = _; rw [hT, hxc]
  have hv1 : ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)),
      ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1 := fun O b => by
    obtain ⟨j, -⟩ := P.proper; exact ⟨j, by rw [W.empty j, map_one, Valuation.map_one]⟩
  have w157548 : ∀ i, w287141 P' 1 0 (f i) := by
    intro i O b' hO _
    obtain ⟨b, hb⟩ := w045564 O P.x P.x_ne
    obtain ⟨u, hu0, hfu, hunit⟩ := w944885 i O b hO hb
    refine ⟨u, hu0, ?_, fun _ => hunit (hv1 O b)⟩
    rw [pow_zero, one_mul, pow_one] at hfu ⊢
    exact hfu
  have w518745 : AlgebraicIndependent ℚ (fun l : Fin P.n => W.z l.succ.castSucc) :=
    w874488.w309186 _ (fun j => P.w107538 j) fun i j => W.dual i j
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) := by
    have : (fun i : Fin P.n => f i.succ / f 0) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [hf, hf, Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]; exact w518745
  have w763155 : v992012 g (aeval (w019116 P.n) Φ) := w504579 hΦ _ (w290985 P.n)
  have w710348 : aeval (fun o : Option (Option (Fin P.n)) => o.elim (C θ) X) (aeval (w019116 P.n) Φ) ≠ 0 := by
    intro h0
    apply w358223
    refine w276409 hhom fun u hu => ?_
    have := w488995 θ Φ (RingHom.id k) (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc)
    rw [h0, eval₂_zero, w654031 u hu, ← hΨ] at this
    exact this.symm
  obtain ⟨H, w152520, w954584, hdvd⟩ := w494304 g k (Option (Fin P.n)) θ _ hθ w763155 w710348
  have w387121 : aeval (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc) H = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    have h1 := congrArg
      (eval₂ W.ι (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc)) hr
    rw [eval₂_mul, w488995, w654031 _ W.z_zero, ← hΨ, w434555, zero_mul, eval₂_map] at h1
    rw [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom k) from Subsingleton.elim _ _]
    exact h1
  have hrel : ∀ b, w854558 ((g + 2) ^ 6) (P'.x ∘ T) (P'.x b) := by
    rw [w254762]
    intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [hxl]
      obtain ⟨H, w152520, w954584, w247058⟩ := hθ
      unfold w854558 w536890
      refine ⟨rename (fun _ => none) H, fun h0 => w152520 (rename_injective _ (fun a b _ => Subsingleton.elim a b)
        (by rw [h0, map_zero])), w814784 (w302300 w954584 _) (by omega), ?_⟩
      rw [aeval_rename]
      have h1 := w291260 W.ι (fun _ => θ) H
      rw [w247058, map_zero] at h1
      exact h1
    · rw [w996984]
      refine w960241 (p := fun i => w854558 ((g + 2) ^ 6) (fun l : Fin P.n => W.z l.succ.castSucc) (W.z i))
        ?_ ?_ (fun j => ?_) i
      · rw [W.z_zero]
        unfold w854558 w536890
        exact ⟨X none - 1, fun h0 => by simpa using congrArg (eval fun _ => (0 : ℤ)) h0,
          w814784 (w327469 none (w359892 1)) (by omega), by simp⟩
      · unfold w854558 w536890
        exact ⟨H, w152520, w814784 w954584 le_rfl, w387121⟩
      · unfold w854558 w536890
        exact ⟨X none - X (some j), fun h0 => by simpa using congrArg (eval fun o => o.elim (1 : ℤ) fun _ => 0) h0,
          w814784 (w327469 none (w713215 (some j))) (by omega), by simp⟩
  have w632629 : P.w965591 (fun l => W.z l.succ.castSucc) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ := by
    show (Matrix.of fun a b => P.w107538 b (W.z a.succ.castSucc) / W.z a.succ.castSucc).det = _
    rw [← Matrix.det_diagonal]
    congr 1
    ext a b
    rw [Matrix.of_apply, W.dual, Matrix.diagonal_apply]
    split_ifs <;> simp
  have w513829 : P'.w965591 (P'.x ∘ T) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ :=
    (congrArg P.w965591 w254762).trans w632629
  obtain ⟨bp, w539633⟩ : ∃ bp : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, bp = rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ) :=
    ⟨_, rfl⟩
  have hb : aeval P'.x bp = D := by
    rw [w539633]
    show aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ)) = D
    have hpd : pderiv (Fin.last _) Ψ =
        aeval (fun o : Option (Fin (P.n + 2)) => o.elim (C θ) X) (pderiv (some (Fin.last _)) Φ) := by
      rw [hΨ, w492357]
    rw [aeval_rename, hD, hpd, w364256]
    refine congrArg (fun w => aeval w _) (funext fun o => ?_)
    cases o with
    | none => simp
    | some j => simp
  have w768197 : w906782 ((g + 2) ^ 6) P' T 1 0 f := by
    unfold w906782 w260337
    refine ⟨⟨?_, ?_, hrel, fun _ => w359892 _⟩, ?_, fun i => ?_⟩
    · show P.n + 2 + 1 ≤ _; omega
    · have h := w518745; rw [← w254762] at h; exact h
    · show 1 + 0 + (P.n + 1) ≤ _; omega
    · unfold w913216
      refine ⟨X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l), bp,
        w814784 (w558296 (w713215 _) (w721162 T)) (by omega),
        by rw [w539633]; exact w814784 (w302300 (w730172 hΦ _) _) w182119, by rw [hb]; exact hD0, ?_⟩
      rw [hb, pow_one, hf]
      erw [w513829]
      show D * (W.z i.castSucc / D / ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹) =
        aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))
          (X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ)
      have hA : aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (X (Fin.castSucc (n := P.n + 2) i.castSucc) *
          ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ) =
          W.z i.castSucc * ∏ l : Fin P.n, W.z l.succ.castSucc := by
        simp only [map_mul, map_prod, aeval_X, hT, Fin.snoc_castSucc]
      refine Eq.trans ?_ hA.symm
      rw [Finset.prod_inv_distrib]
      have w728137 : ∏ l : Fin P.n, W.z l.succ.castSucc ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hz _
      field_simp
  set y : Fin (P.n + 2 + 1) → F := Fin.snoc (α := fun _ => F) (fun i => x i / x 0) (algebraMap k F θ) with hy
  have hspec : w440010 P'.x y := by
    show ∀ p : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) p = 0 →
      aeval y p = 0
    intro p hp
    obtain ⟨Dg, H, hH, w285364⟩ := w195610
      (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p)
    have hq : ∀ (L : Type) [CommRing L] (ρ : k →+* L) (v : Fin (P.n + 2) → L),
        eval₂ ρ v (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p) =
          aeval (Fin.snoc (α := fun _ => L) v (ρ θ)) p := by
      intro L _ ρ v
      rw [w364256]
      refine congrArg (fun w => aeval w p) (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    have w787437 : eval₂ W.ι W.z H = 0 := by
      rw [w285364 _ W.ι W.z W.z_zero, hq]
      exact hp
    obtain ⟨r, hr⟩ := (W.w630204 Dg H hH).1 w787437
    have hxH : aeval x H = 0 := by rw [hr, map_mul, hx, zero_mul]
    have hu0 : (fun i => x i / x 0) 0 = 1 := div_self hx0
    have hxu : (x 0 • fun i => x i / x 0) = x := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := w874488.w756502 hH (algebraMap k F) (x 0) fun i => x i / x 0
    rw [hxu, ← aeval_def, hxH, w285364 F (algebraMap k F) (fun i => x i / x 0) hu0,
      hq F (algebraMap k F) (fun i => x i / x 0)] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hx0)
  have hyT : y ∘ T = fun l => x l.succ.castSucc / x 0 := by
    funext l; show y (T l) = _; rw [hT, hy, Fin.snoc_castSucc]
  have htc : P'.w372658 y = 0 := by
    unfold Pair.w372658
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro w573381
    obtain ⟨b, hb⟩ := w573381 ⟨0, Nat.one_pos⟩
    rw [show P'.g ⟨0, Nat.one_pos⟩ = 1 from rfl, show P'.deg ⟨0, Nat.one_pos⟩ = 0 from rfl, map_one, map_one,
      pow_zero] at hb
    exact absurd hb (lt_irrefl _)
  have hxy : Height.logHeight x ≤ Height.logHeight y := by
    have h1 : x = x 0 • (y ∘ Fin.castSucc) := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hy, Fin.snoc_castSucc]
      field_simp
    calc Height.logHeight x = Height.logHeight (y ∘ Fin.castSucc) := by
          conv_lhs => rw [h1]
          exact Height.logHeight_smul_eq_logHeight _ hx0
      _ ≤ Height.logHeight y := Height.logHeight_comp_le _ _
  rcases lang ((g + 2) ^ 6) P' T 1 f w768197 w157548 hind F y hspec with hex | hle
  · left
    exact (congrArg (fun w : Fin P.n → F => w536890 (e ((g + 2) ^ 6) (Module.finrank ℚ F)) w) hyT).mp hex
  · right
    rw [htc, mul_zero, zero_add] at hle
    exact (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg _)).trans hle

end w439130.w197636
