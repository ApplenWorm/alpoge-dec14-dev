module
public import P.M75717

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w586498 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (hab : a ≤ b) (hp : v992012 a p) :
    v992012 b p :=
  ⟨hp.1.trans hab, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem w768199 {σ : Type} (w : σ → ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : v992012 b p) (d : ℕ) : v992012 b (weightedHomogeneousComponent w d p) := by
  have hsub : (weightedHomogeneousComponent w d p).support ⊆ p.support := by
    intro a ha
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
    rw [mem_support_iff]
    split_ifs at ha
    · exact ha
    · exact absurd rfl ha
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hp.1, le_trans ?_ hp.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w d p).support, ((weightedHomogeneousComponent w d p).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent w d p).support, (p.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
        rw [coeff_weightedHomogeneousComponent]
        split_ifs at ha ⊢ <;> simp_all
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem w983389 {σ ι : Type} (w : σ → ℕ) (e : ι → MvPolynomial σ ℤ)
    (he : ∀ i, ∃ n, (e i).IsWeightedHomogeneous w n) {F : MvPolynomial σ ℤ}
    (hF : F ∈ Ideal.span (Set.range e)) (n : ℕ) :
    weightedHomogeneousComponent w n F ∈ Ideal.span (Set.range e) := by
  let _ := weightedGradedAlgebra ℤ w
  have hI : (Ideal.span (Set.range e)).IsHomogeneous (weightedHomogeneousSubmodule ℤ w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := he i
    exact ⟨m, hm⟩
  have key : (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) F n : MvPolynomial σ ℤ) =
      weightedHomogeneousComponent w n F := decompose'_apply ℤ w F n
  rw [← key]
  exact hI.mem_iff.1 hF n

private theorem w561861 {σ : Type} (w : σ → ℕ) (p : MvPolynomial σ ℤ)
    {q : MvPolynomial σ ℤ} {e : ℕ} (hq : q.IsWeightedHomogeneous w e) (n : ℕ) :
    weightedHomogeneousComponent w (n + e) (p * q) = weightedHomogeneousComponent w n p * q := by
  let _ := weightedGradedAlgebra ℤ w
  have key : ∀ (u : MvPolynomial σ ℤ) (m : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) u m : MvPolynomial σ ℤ) =
        weightedHomogeneousComponent w m u := fun u m => decompose'_apply ℤ w u m
  have h := DirectSum.coe_decompose_mul_add_of_right_mem (weightedHomogeneousSubmodule ℤ w) (a := p) (i := n)
    (show q ∈ weightedHomogeneousSubmodule ℤ w e from hq)
  rwa [key, key] at h

theorem w424313 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {P : w466598 g M}
    {s B : ℕ} (hP : w340785 P s) (hsB : s ≤ B) (w926297 : w131898 g M)
    (f : Fin B → MvPolynomial P.v185394 ℤ)
    (hf : ∀ j, f j ∈ P.v714870 ∧ v992012 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.v668546 e)
    (w577065 : ∀ F ∈ P.v714870, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    (w703229 : ∀ f, v992012 B (W f)) (D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ)
    (hD : ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E))
    (w826361 : ∀ E, v992012 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.v185394 ℤ)
    (hch : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ, (∀ σ, n σ ≠ 0 → w908040 σ) ∧
      aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n))
    (w437142 : ∀ k, v992012 B (ch k))
    (w380926 : ∀ f, (W f).IsWeightedHomogeneous P.v668546 (w277345 g))
    (w706330 : ∀ E, (D E).IsWeightedHomogeneous P.v668546 (g + 2))
    (w967557 : ∀ k, (ch k).IsWeightedHomogeneous P.v668546 (4 ^ g))
    (x : P.v185394 → ℂ) (hx : ∀ F ∈ P.v714870, aeval x F = 0) {k : Fin r} {fr : Frame g M}
    {E : Fin g → w935068 g M} (w713276 : aeval x (ch k * D E * W fr) ≠ 0) :
    ∃ (k' : Fin r) (fr' : Frame g M) (E' : Fin g → w935068 g M) (w996693 : w110054 P fr' → Fin B)
      (h : MvPolynomial P.v185394 ℤ), W fr' ∉ P.v714870 ∧ D E' ∉ P.v714870 ∧ aeval x (ch k' * D E' * W fr') ≠ 0 ∧
      v992012 (G^[2] B) h ∧ (∃ e, h.IsWeightedHomogeneous P.v668546 e) ∧
      (∀ F ∈ Ideal.span (Set.range f), h * F ∈ Ideal.span (Set.range (f ∘ w996693))) ∧
      aeval x (h * (Matrix.of fun i j : w110054 P fr' => pderiv (j : P.v185394) (f (w996693 i))).det) ≠ 0 := by
  obtain ⟨-, -, -, hfin, w592256, -, -, w062432, -⟩ := w926297
  obtain ⟨a, m, w667821, eqn, Δ, ha, w572590, -, w118582, w477261, hdvd, w306385, -⟩ :=
    P.w465219 hfin w592256 w062432 hc W w380926 hW D w706330 hD ch w967557 hch
  obtain ⟨α, hα⟩ : ∃ α, aeval x (Δ α) ≠ 0 := by
    by_contra w264725
    push Not at w264725
    have hle : P.v714870 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker (aeval x : MvPolynomial P.v185394 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun F hF => RingHom.mem_ker.2 (hx F hF)) ?_
      rw [Ideal.span_le]
      rintro _ ⟨β, rfl⟩
      exact RingHom.mem_ker.2 (w264725 β)
    have hmem := Ideal.radical_mono hle (w306385 k fr E)
    rw [(RingHom.ker_isPrime _).radical] at hmem
    have h0 := RingHom.mem_ker.1 hmem
    rw [map_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact ha (by simpa using h0)
    · exact w713276 h0
  change ∀ α, (Matrix.of fun i j : w110054 P (w667821 α).2.1 =>
    pderiv (j : P.v185394) (eqn α i)).det ∣ Δ α at w118582
  obtain ⟨w841485, w202556, w808290⟩ := hdvd α
  have w728137 : aeval x (ch (w667821 α).1 * D (w667821 α).2.2 * W (w667821 α).2.1) ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) w808290
    rw [map_mul, h0, mul_zero, zero_dvd_iff] at this
    exact this
  have w090100 : aeval x (Matrix.of fun i j : w110054 P (w667821 α).2.1 =>
      pderiv (j : P.v185394) (eqn α i)).det ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) (w118582 α)
    rw [h0, zero_dvd_iff] at this
    exact this
  choose w465623 hai using fun i : w110054 P (w667821 α).2.1 => w577065 (eqn α i) (w572590 α i)
  set A := ∑ i, w465623 i with w948971
  set K : MvPolynomial P.v185394 ℤ := ((B ! ^ A : ℕ) : MvPolynomial P.v185394 ℤ) with w423438
  have hKx : aeval x K ≠ 0 := by
    simp only [K, map_natCast]
    exact_mod_cast (pow_pos (Nat.factorial_pos B) A).ne'
  let e : w110054 P (w667821 α).2.1 → MvPolynomial P.v185394 ℤ := fun i => K * eqn α i
  have he : ∀ i, e i ∈ Ideal.span (Set.range f) := by
    intro i
    have hsplit : B ! ^ A = B ! ^ (A - w465623 i) * B ! ^ w465623 i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
    have : (B ! ^ A) • eqn α i ∈ Ideal.span (Set.range f) := by
      rw [hsplit, mul_smul]
      exact nsmul_mem (hai i) _
    simpa only [e, K, nsmul_eq_mul] using this
  have hfI : Ideal.span (Set.range f) ≤ P.v714870 := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hf j).1
  have w735597 : ∀ F ∈ Ideal.span (Set.range f), K * Δ α * F ∈ Ideal.span (Set.range e) := by
    intro F hF
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (w477261 α F (hfI hF))
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨c, ?_⟩
    rw [mul_assoc, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    ring
  have hpd : ∀ (j : P.v185394) (p : MvPolynomial P.v185394 ℤ), pderiv j (K * p) = K * pderiv j p := by
    intro j p
    simp [K, Derivation.leibniz]
  have w863748 : (Matrix.of fun i j : w110054 P (w667821 α).2.1 => pderiv (j : P.v185394) (e i)).det =
      K ^ card (w110054 P (w667821 α).2.1) *
        (Matrix.of fun i j : w110054 P (w667821 α).2.1 => pderiv (j : P.v185394) (eqn α i)).det := by
    have : (Matrix.of fun i j : w110054 P (w667821 α).2.1 => pderiv (j : P.v185394) (e i)) =
        Matrix.of fun i j => (fun _ => K) i *
          (Matrix.of fun i j : w110054 P (w667821 α).2.1 => pderiv (j : P.v185394) (eqn α i)) i j := by
      ext i j
      simp only [Matrix.of_apply, e, hpd]
    rw [this, Matrix.det_mul_column, Finset.prod_const, Finset.card_univ]
  have w003287 : w549447 (Ideal.span (Set.range f)) (w110054 P (w667821 α).2.1) e (K * Δ α) x := by
    refine ⟨he, w735597, ?_⟩
    rw [w863748, map_mul, map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero hKx hα) (mul_ne_zero (pow_ne_zero _ hKx) w090100)
  have w349006 : card P.v185394 ≤ B := by
    obtain ⟨τ, _, y, hy, w887369⟩ := hP.sized
    have := w887369.2.1
    rw [Fintype.card_sum] at this
    omega
  have hgB : card P.v185394 + B ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  obtain ⟨w996693, h, w513270, -, w256063, w657890⟩ := hT.2.1.2.2.2.2.2.2.2.2 (card P.v185394 + B) P.v185394 (Fin B) f
    (w110054 P (w667821 α).2.1) x (by simp) (fun j => w586498 (by omega) (hf j).2.1)
    (fun j => hx _ (hf j).1) ⟨e, K * Δ α, w003287⟩
  have w659220 : v992012 (G^[2] B) h := w586498 (hG.1 hgB) w513270
  rw [map_mul] at w657890
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul w657890
  have hdx := right_ne_zero_of_mul w657890
  obtain ⟨d, hd⟩ : ∃ d, aeval x (weightedHomogeneousComponent P.v668546 d h) ≠ 0 := by
    by_contra w264725
    push Not at w264725
    apply hhx
    rw [← sum_weightedHomogeneousComponent P.v668546 h, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp h),
      map_sum]
    exact Finset.sum_eq_zero fun d _ => w264725 d
  have hfh : ∀ i, ∃ n, ((f ∘ w996693) i).IsWeightedHomogeneous P.v668546 n := fun i => (hf (w996693 i)).2.2
  refine ⟨(w667821 α).1, (w667821 α).2.1, (w667821 α).2.2, w996693, weightedHomogeneousComponent P.v668546 d h, w841485, w202556,
    w728137, w768199 _ w659220 d,
    ⟨d, weightedHomogeneousComponent_isWeightedHomogeneous d h⟩, ?_, ?_⟩
  · intro F hF
    have hsum := sum_weightedHomogeneousComponent P.v668546 F
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F)] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun n _ => ?_
    have hFn := w983389 P.v668546 f (fun j => (hf j).2.2) hF n
    have hmem := w983389 P.v668546 (f ∘ w996693) hfh (w256063 _ hFn) (d + n)
    rwa [w561861 P.v668546 h
      (weightedHomogeneousComponent_isWeightedHomogeneous n F) d] at hmem
  · rw [map_mul]
    exact mul_ne_zero hd hdx

end w439130.w611278.w808686
