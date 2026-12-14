module
public import P.M90199

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) {x y b : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y ≤ G b ∧ x ^ y ≤ G b ∧ x + y + 1 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  calc x ^ y ≤ (b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w453411 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (w453411 hG) h b

private def specialize {γ F : Type} [CommRing F] (a : γ → F) :
    MvPolynomial (γ ⊕ Unit) ℤ →ₐ[ℤ] Polynomial F :=
  aeval (Sum.elim (fun j => Polynomial.C (a j)) fun _ => Polynomial.X)

private theorem w962492 {γ F : Type} [CommRing F] (a : γ → F)
    (P : MvPolynomial (γ ⊕ Unit) ℤ) :
    Polynomial.derivative (specialize a P) = specialize a (pderiv (Sum.inr ()) P) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with j | _ <;> simp [specialize, Derivation.leibniz, hp] at * <;> ring

private theorem w954716 {γ F : Type} [CommRing F] (a : γ → F)
    (P : MvPolynomial (γ ⊕ Unit) ℤ) : (specialize a P).natDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [specialize, aeval_monomial]
  refine (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_intCast _).le
    (Polynomial.natDegree_prod_le _ _)).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  rw [zero_add, Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans ?_
  rcases i with j | _
  · simp
  · exact (Nat.mul_le_mul_left _ Polynomial.natDegree_X_le).trans (by simp)

private theorem w599202 {γ F K : Type} [Field F] [Field K] [Algebra F K] (a : γ → F)
    (x : K) (P : MvPolynomial (γ ⊕ Unit) ℤ) :
    Polynomial.aeval x (specialize a P) =
      aeval (Sum.elim (fun j => algebraMap F K (a j)) fun _ => x) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with j | _ <;> simp_all [specialize]

private theorem w372673 {G : ℕ → ℕ} (hD : v074912.w016549 G) (E : w198150) (g : ℕ)
    {γ : Type} [Fintype γ] (c : γ → E.K) (hc : E.w889322 g c) (x : E.K) (hτ : Fintype.card E.τ ≤ g)
    (hg : 1 ≤ g) (hx : w854558 g E.y x) (halg : IsAlgebraic (gen c) x) :
    (minpoly (gen c) x).natDegree ≤ G g := by
  obtain ⟨P, hPb, hP0, ⟨⟩, w513159⟩ := hD E g γ Unit c (fun _ => x) hc ⟨hτ, by simpa using hg,
    fun _ => hx⟩ fun hind => hind.transcendental () halg
  let a : γ → gen c := fun j => ⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have w000881 : ∀ Q, Polynomial.aeval x (specialize a Q) = aeval (Sum.elim c fun _ => x) Q :=
    fun Q => w599202 a x Q
  have w713276 : specialize a P ≠ 0 := fun h => w513159 <| by
    rw [← w000881, ← w962492, h, Polynomial.derivative_zero, map_zero]
  calc (minpoly (gen c) x).natDegree ≤ (specialize a P).natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ w713276 (by rw [w000881, hP0]))
    _ ≤ P.totalDegree := w954716 a P
    _ ≤ G g := hPb.1

private theorem w313299 {F L A ι : Type} [Field F] [Field L] [Algebra F L] [Field A]
    [Algebra F A] [Fintype ι] [FiniteDimensional F L] (w : ι → L)
    (w855606 : ∀ φ ψ : L →ₐ[F] A, (∀ l, φ (w l) = ψ (w l)) → φ = ψ) (d : ℕ)
    (hd : ∀ l, (minpoly F (w l)).natDegree ≤ d) :
    Nat.card (L →ₐ[F] A) ≤ d ^ Fintype.card ι := by
  classical
  let r : ι → Finset A := fun l => ((minpoly F (w l)).aroots A).toFinset
  have hr : ∀ (φ : L →ₐ[F] A) l, φ (w l) ∈ r l := fun φ l => by
    simp [r, Polynomial.aeval_algHom_apply, minpoly.ne_zero (IsIntegral.of_finite F (w l))]
  calc Nat.card (L →ₐ[F] A) ≤ Nat.card (∀ l, r l) := Nat.card_le_card_of_injective
        (fun φ l => ⟨φ (w l), hr φ l⟩) fun φ ψ h => w855606 φ ψ fun l => by
          simpa using congrFun h l
    _ = ∏ l, (r l).card := by simp
    _ ≤ ∏ _l : ι, d := Finset.prod_le_prod fun l _ =>
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
          (Polynomial.natDegree_map_le.trans (hd l)))
    _ = d ^ Fintype.card ι := by simp

private theorem w746669 {F L A ι : Type} [Field F] [Field L] [Algebra F L] [Field A]
    [CharZero A] [Algebra F A] [Fintype ι] [Finite (L →ₐ[F] A)] (w : ι → L)
    (w855606 : ∀ φ ψ : L →ₐ[F] A, (∀ l, φ (w l) = ψ (w l)) → φ = ψ) :
    ∃ n : ι → ℕ, (∀ l, n l ≤ (Nat.card (L →ₐ[F] A) ^ 2 * Fintype.card ι + 1) ^ Fintype.card ι) ∧
      Function.Injective fun φ : L →ₐ[F] A => φ (∑ l, (n l : L) * w l) := by
  classical
  have := Fintype.ofFinite (L →ₐ[F] A)
  set D := Nat.card (L →ₐ[F] A)
  set k := Fintype.card ι
  let e : ι → ℕ := fun l => Fintype.equivFin ι l
  let f : (L →ₐ[F] A) × (L →ₐ[F] A) → Polynomial A := fun p =>
    ∑ l, Polynomial.C (p.1 (w l) - p.2 (w l)) * Polynomial.X ^ e l
  let S := Finset.univ.filter fun p : (L →ₐ[F] A) × (L →ₐ[F] A) => p.1 ≠ p.2
  have hf : ∀ p ∈ S, f p ≠ 0 := by
    intro p hp h
    obtain ⟨l, hl⟩ : ∃ l, p.1 (w l) ≠ p.2 (w l) := by
      by_contra! h'
      exact (Finset.mem_filter.1 hp).2 (w855606 _ _ h')
    apply hl
    have := congrArg (Polynomial.coeff · (e l)) h
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single l (fun b _ hb => ite_eq_right fun h =>
      hb ((Fintype.equivFin ι).injective (Fin.ext h)).symm) (by simp), ite_eq_left rfl] at this
    exact sub_eq_zero.1 this
  have w795580 : (∏ p ∈ S, f p).natDegree ≤ D ^ 2 * k := by
    refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ k fun p _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Fin.is_lt _).le).trans ?_)
    rw [smul_eq_mul, sq, ← Nat.card_prod]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
  obtain ⟨t, ht, hft⟩ : ∃ t < D ^ 2 * k + 1, (∏ p ∈ S, f p).eval (t : A) ≠ 0 := by
    by_contra! h
    refine Finset.prod_ne_zero_iff.2 hf (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      ((Finset.range (D ^ 2 * k + 1)).image (Nat.cast : ℕ → A)) ?_ ?_)
    · simpa using h
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
  refine ⟨fun l => t ^ e l, fun l => (Nat.pow_le_pow_left ht.le _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Fin.is_lt _).le), fun φ ψ h => ?_⟩
  replace h : φ (∑ l, ((t ^ e l : ℕ) : L) * w l) = ψ (∑ l, ((t ^ e l : ℕ) : L) * w l) := h
  by_contra w713276
  have hχ : ∀ χ : L →ₐ[F] A, χ (∑ l, ((t ^ e l : ℕ) : L) * w l) = ∑ l, (t : A) ^ e l * χ (w l) :=
    fun χ => by simp only [map_sum, map_mul, map_pow, map_natCast, Nat.cast_pow]
  have w000881 : (f (φ, ψ)).eval (t : A) = 0 := by
    rw [← sub_eq_zero.2 h, hχ, hχ, ← Finset.sum_sub_distrib]
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun l _ => by ring
  apply hft
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, w713276⟩) w000881

private theorem w201336 {G : ℕ → ℕ} (hG : w767388 G) {g k D : ℕ} (hk : k ≤ g)
    (hD : D ≤ G g ^ k) : (D ^ 2 * k + 1) ^ k ≤ G^[6] g := by
  have hi : ∀ i, k ≤ G^[i] g := fun i => hk.trans (w496146 hG (Nat.zero_le i) g)
  have h2 : D ≤ G^[2] g := hD.trans (w424165 hG le_rfl (hi 1)).2.1
  have h3 : D ^ 2 ≤ G^[3] g := by
    rw [sq]; exact (w424165 hG h2 h2).1
  have h4 : D ^ 2 * k ≤ G^[4] g := (w424165 hG h3 (hi 3)).1
  have h5 : D ^ 2 * k + 1 ≤ G^[5] g := by simpa using (w424165 hG h4 (Nat.zero_le _)).2.2
  exact (w424165 hG h5 (hi 5)).2.1

theorem w567622 : w867586 := by
  classical
  intro G G' hL _ hD E g γ ι _ _ c w hc hw halg
  have hG := hL.1
  let F := gen c
  let L := IntermediateField.adjoin F (Set.range w)
  let A := AlgebraicClosure F
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨l, rfl⟩; exact (halg l).isIntegral)
  let w' : ι → L := fun l => ⟨w l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have w855606 : ∀ φ ψ : L →ₐ[F] A, (∀ l, φ (w' l) = ψ (w' l)) → φ = ψ := fun φ ψ h =>
    IntermediateField.adjoin_algHom_ext F fun _ ⟨l, hl⟩ => hl ▸ h l
  have hcard := w313299 (A := A) w' w855606 (G g) fun l => by
    rw [← minpoly.algHom_eq L.val Subtype.val_injective (w' l)]
    exact w372673 hD E g c hc (w l) hw.1
      ((Fintype.card_pos_iff.2 ⟨l⟩).trans_le hw.2.1) (hw.2.2 l) (halg l)
  have w911673 := w201336 hG hw.2.1 hcard
  obtain ⟨n, hn, hinj⟩ := w746669 (A := A) w' w855606
  set θ : L := ∑ l, (n l : L) * w' l
  have htop : IntermediateField.adjoin F {θ} = ⊤ :=
    (Field.primitive_element_iff_algHom_eq_of_eval' F A (fun _ => IsAlgClosed.splits _) θ).2 hinj
  have hθ : (θ : E.K) = ∑ i, ((n i : ℤ) : E.K) * w i := by simp [θ, w']
  refine ⟨fun l => n l, fun l => ?_, fun l => ?_⟩
  · rw [Int.natAbs_natCast]
    calc n l ≤ G^[6] g := (hn l).trans w911673
      _ ≤ G^[99] g := w496146 hG (by norm_num) g
      _ ≤ G' g := hL.2 g
  · have hl : w' l ∈ IntermediateField.adjoin F {θ} := htop ▸ IntermediateField.mem_top
    have := (IntermediateField.mem_map _ (f := L.val)).2 ⟨w' l, hl, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at this
    rw [← hθ]
    exact this

end w439130.w364882
