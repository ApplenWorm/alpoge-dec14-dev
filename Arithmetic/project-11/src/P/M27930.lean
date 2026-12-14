import P.M50277
import P.M57367

section

noncomputable section
namespace w403962.w820376.w057328
open MvPolynomial w357961.w560388.w846893

private theorem w207973 {R S σ : Type} [CommRing R] [CommRing S]
    [DecidableEq σ] (f : R →+* S) (x : σ → S) (l : σ) {d : S} (hd : d * d = 0)
    (F : MvPolynomial σ R) :
    eval₂ f (fun v => x v + if v = l then d else 0) F =
      eval₂ f x F + d * eval₂ f x (pderiv l F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]; ring
  | mul_X a v ha =>
    simp only [eval₂_mul, eval₂_X, ha, Derivation.leibniz, smul_eq_mul, eval₂_add, pderiv_X]
    by_cases h : v = l
    · subst h
      simp only [ite_true, Pi.single_eq_same, eval₂_one, mul_one]
      linear_combination (eval₂ f x (pderiv v a)) * hd
    · simp only [h, ite_false, Pi.single_apply, eval₂_zero, mul_zero, add_zero]
      ring

private theorem w912049 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (c e : WittVector p R) (j : ℕ) :
    WittVector.verschiebung^[j] (c + e) =
      WittVector.verschiebung^[j] c + WittVector.verschiebung^[j] e := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem w149545 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (z w : WittVector p R) (j : ℕ) :
    (∀ k < j, (z + WittVector.verschiebung^[j] w).coeff k = z.coeff k) ∧
      (z + WittVector.verschiebung^[j] w).coeff j = z.coeff j + w.coeff 0 := by
  classical
  set a : WittVector p R := WittVector.mk p fun k => if k < j then z.coeff k else 0
  set b : WittVector p R := WittVector.mk p fun k => z.coeff (k + j)
  have hdis : ∀ c : WittVector p R, ∀ n,
      a.coeff n = 0 ∨ (WittVector.verschiebung^[j] c).coeff n = 0 := by
    intro c n
    by_cases hn : n < j
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero c hn)
    · left; simp [a, hn]
  have hcoeff : ∀ c : WittVector p R, ∀ n, (a + WittVector.verschiebung^[j] c).coeff n =
      a.coeff n + (WittVector.verschiebung^[j] c).coeff n :=
    fun c n => WittVector.coeff_add_of_disjoint n _ _ (hdis c)
  have hz : z = a + WittVector.verschiebung^[j] b := by
    ext n
    rw [hcoeff]
    by_cases hn : n < j
    · simp [a, hn, WittVector.iterate_verschiebung_coeff_eq_zero b hn]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff]
      simp [a, b, hn]
  have hsum : z + WittVector.verschiebung^[j] w = a + WittVector.verschiebung^[j] (b + w) := by
    rw [w912049, ← add_assoc, ← hz]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
    conv_rhs => rw [hz, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
  · rw [hsum, hcoeff]
    have h0 := WittVector.iterate_verschiebung_coeff (b + w) j 0
    rw [zero_add] at h0
    rw [h0, WittVector.add_coeff_zero]
    simp [a, b]

private theorem w101709 {p : ℕ} [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] (x : w300491 p ι Ω) (G : MvPolynomial ι (WittVector p K)) :
    (w759676.w092630 p K x G).coeff 0 =
      aeval (fun l => (x l).coeff 0) (G.map WittVector.constantCoeff) := by
  have h1 : (w759676.w092630 p K x G).coeff 0 = WittVector.constantCoeff (w759676.w092630 p K
      x G) := rfl
  rw [h1, w759676.w092630, coe_eval₂Hom, eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

theorem w136804 : w618064 := by
  intro p _ m K Ω ι _ _ _ _ ρ x i l j hj
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP (DualNumber Ω) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom Ω Ω) TrivSqZeroExt.inl_injective p
  set w994948 : Ω →ₐ[K] DualNumber Ω := TrivSqZeroExt.inlAlgHom K Ω Ω with w886568
  set F := ρ i with hF
  set v0 : v973332 (fun _ : ι => m + 1) := ⟨(l, j), hj⟩ with w961853
  set P := w433003 (m := m) ρ i j with hP
  set b : v973332 (fun _ : ι => m + 1) → Ω := fun v => (x v.1.1).coeff v.1.2 with hb
  set x' : w300491 p ι (DualNumber Ω) := fun l' => WittVector.map (w994948 : Ω →+* DualNumber Ω) (x l')
  set d : WittVector p (DualNumber Ω) :=
    WittVector.verschiebung^[j] (WittVector.teichmuller p DualNumber.eps) with hd
  set y : w300491 p ι (DualNumber Ω) := fun l' => x' l' + if l' = l then d else 0 with hy
  set y2 : w300491 p ι (DualNumber Ω) := fun l' => WittVector.mk p fun k =>
    w994948 ((x l').coeff k) + if l' = l ∧ k = j then DualNumber.eps else 0 with hy2
  have hι : ∀ Q : v129527 K (fun _ : ι => m + 1), aeval (fun v => w994948 (b v)) Q = w994948 (aeval b Q) := by
    intro Q
    rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : ev K (fun _ : ι => m + 1) y2 P =
      w994948 (ev K (fun _ : ι => m + 1) x P) +
        DualNumber.eps * w994948 (ev K (fun _ : ι => m + 1) x (pderiv v0 P)) := by
    have w167635 : (fun v : v973332 (fun _ : ι => m + 1) => (y2 v.1.1).coeff v.1.2) =
        fun v => w994948 (b v) + if v = v0 then DualNumber.eps else 0 := by
      funext v
      have hiff : v = v0 ↔ (v.1.1 = l ∧ v.1.2 = j) := by
        constructor
        · rintro rfl
          simp [w961853]
        · rintro ⟨e1, e2⟩
          exact Subtype.ext (Prod.ext e1 e2)
      simp only [hy2, WittVector.coeff_mk, hb]
      by_cases h : v.1.1 = l ∧ v.1.2 = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.1 h))]
    have e1 : ev K (fun _ : ι => m + 1) y2 P =
        eval₂ (algebraMap K (DualNumber Ω)) (fun v => w994948 (b v) + if v = v0 then DualNumber.eps
          else 0) P := by
      rw [← w167635]; rfl
    rw [e1, w207973 _ _ _ DualNumber.eps_mul_eps, ← aeval_def, ← aeval_def,
      hι, hι]
    rfl
  have h2 : ev K (fun _ : ι => m + 1) y2 P = (w759676.w092630 p K y2 F).coeff j :=
    w694892.w038720 y2 F hj
  have ht : ∀ l', WittVector.truncate (j + 1) (y2 l') = WittVector.truncate (j + 1) (y l') := by
    intro l'
    refine TruncatedWittVector.ext fun k => ?_
    simp only [WittVector.coeff_truncate, hy2, hy, WittVector.coeff_mk]
    by_cases hl : l' = l
    · subst hl
      have hc := w149545 (x' l') (WittVector.teichmuller p DualNumber.eps) j
      simp only [ite_true, true_and]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hk)), add_zero, hc.1 _ hk]
        simp [x', WittVector.map_coeff]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hc.2, WittVector.teichmuller_coeff_zero]
        simp [x', WittVector.map_coeff]
    · simp [hl, x', WittVector.map_coeff]
  have h3 : (w759676.w092630 p K y2 F).coeff j = (w759676.w092630 p K y F).coeff j := by
    have key : WittVector.truncate (j + 1) (w759676.w092630 p K y2 F) =
        WittVector.truncate (j + 1) (w759676.w092630 p K y F) := by
      simp only [w759676.w092630, coe_eval₂Hom]
      rw [eval₂_comp_left, eval₂_comp_left]
      congr 1
      funext l'
      exact ht l'
    have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using this
  have w223204 : d * d = 0 := by
    rw [hd, WittVector.iterate_verschiebung_mul, ← iterate_map_mul, ← map_mul,
      DualNumber.eps_mul_eps, WittVector.teichmuller_zero, iterate_map_zero, iterate_map_zero]
  have h4 : w759676.w092630 p K y F = w759676.w092630 p K x' F + d * w759676.w092630 p K x'
      (pderiv l F) := by
    simp only [w759676.w092630, coe_eval₂Hom]
    exact w207973 _ x' l w223204 F
  have h5 : ∀ G, w759676.w092630 p K x' G =
      WittVector.map (w994948 : Ω →+* DualNumber Ω) (w759676.w092630 p K x G) := by
    intro G
    simp only [w759676.w092630, coe_eval₂Hom]
    rw [eval₂_comp_left]
    congr 1
  set w492572 := w759676.w092630 p K x F
  set w352017 := w759676.w092630 p K x (pderiv l F)
  have w911673 : (w759676.w092630 p K y F).coeff j =
      w994948 (w492572.coeff j) + DualNumber.eps * w994948 (w352017.coeff 0 ^ p ^ j) := by
    rw [h4, h5, h5, hd, WittVector.iterate_verschiebung_mul_left,
      (w149545 _ _ j).2, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.iterate_frobenius_coeff,
      WittVector.map_coeff, WittVector.map_coeff, map_pow]
    rfl
  have h7 := congrArg TrivSqZeroExt.snd (h1.symm.trans (h2.trans (h3.trans w911673)))
  simp only [w886568, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
    DualNumber.snd_eps] at h7
  simp only [smul_eq_mul, mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul,
    zero_add, MulOpposite.op_pow, MulOpposite.unop_pow] at h7
  rw [pderiv_map, ← w101709]
  exact h7

end w403962.w820376.w057328
