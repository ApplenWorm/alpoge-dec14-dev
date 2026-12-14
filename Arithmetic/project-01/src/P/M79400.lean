import P.M48709
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial Filter E291425 Matrix w384949
open w901613.w885523 (w231743 w366016 w703009)
noncomputable section
variable {κ : Type} [Field κ]

theorem w384949.w712618 {m : ℕ} {ι : Fin 3 → w704041 κ 1} {q : w704041 κ 2} (h : w682678 m ι q) : 0 < m := Nat.pos_of_ne_zero fun e =>
  h.prime.not_unit (w626910.2 ⟨h.prime.ne_zero, (h.hom.2.totalDegree h.prime.ne_zero).trans e⟩)
theorem w384949.w234670 {f : v838904 κ 2} {b m ι q} {φ : ℕ → v838904 κ 1} (h : w947295 f b m ι q φ) (j : ℕ) : (φ j).d ≤ b * f.d := by
  obtain ⟨c, hc⟩ := h.step j
  have p := (h.pr (j + 1)).2
  obtain ⟨i, hi⟩ : ∃ i, (φ j).pull (ι (j + 1) i) ≠ 0 := by
    by_contra! n
    refine one_ne_zero ((φ j).w721993 1 (congrFun (p.nz (fun l => eval 1 ((φ j).F l)) fun i => ?_)))
    rw [← w979088]
    exact (congrArg (eval 1) (n i)).trans (map_zero _)
  have h1 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous ((φ j).d * m (j + 1)) := (p.hom.1 i).aeval _ (φ j).hom
  have h2 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous (m j * f.d) := by
    rw [hc]; exact (((f.hom i).map _).aeval _ (h.pr j).2.hom.1).C_mul _
  exact ((Nat.le_mul_of_pos_right _ (w712618 p)).trans_eq (h1.inj_right h2 hi)).trans (Nat.mul_le_mul_right _ (h.pr j).1)
theorem w384949.w798689 {φ : ℕ → v838904 κ 1} {b : ℕ} (h : ∀ n, (φ n).d ≤ b) :
    ∃ φ' : v838904 (w650785 κ) 1, ∀ i, w977758 (fun n => (φ n).F i) (φ'.F i) := by
  obtain ⟨d, -, hd⟩ := w046667 (.of_forall h)
  choose F a using fun i => w645728 (.of_forall fun n => ((φ n).hom i).totalDegree_le.trans (h n))
  exact ⟨⟨F, d, let ⟨n, e⟩ := hd.exists; e ▸ (φ n).d_pos, fun i => ((a i).hom d).2 (hd.mono fun n e => e ▸ (φ n).hom i),
    (w849465 a).2 (.of_forall fun n => (φ n).w721993)⟩, a⟩
def w384949.w304660 (kt : Subfield κ) : Subfield (w650785 κ) :=
  { (π.comp (kt.subtype.compLeft ℕ)).range with
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨s⁻¹, Germ.coe_inv (fun n => (s n : κ))⟩ }
theorem w384949.w148159 {kt : Subfield κ} {s : ℕ → κ} (h : ∀ᶠ n in v691239, s n ∈ kt) : π s ∈ w304660 kt := by
  obtain ⟨r, hr⟩ := (h.mono fun n e => (⟨⟨s n, e⟩, rfl⟩ : ∃ r : kt, (r : κ) = s n)).choice
  exact ⟨r, w970327.2 hr⟩
theorem w384949.w628913 {kt : Subfield κ} (h : w366016 kt) : w366016 (w304660 kt) := by
  rintro c ⟨p, p0, p1⟩
  obtain ⟨s, rfl⟩ := w036962 c
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := π.comp (kt.subtype.compLeft ℕ))
    (p.map (algebraMap _ (w650785 κ)))).2 fun i => by rw [Polynomial.coeff_map]; exact (p.coeff i).2)
  have a : π (kt.subtype.compLeft ℕ (P.coeff p.natDegree)) ≠ 0 := fun e => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext (by
    have := congrArg (fun r : Polynomial (w650785 κ) => r.coeff p.natDegree) hP
    simp only [Polynomial.coeff_map] at this
    exact this.symm.trans e))
  have b : π (P.eval₂ (kt.subtype.compLeft ℕ) s) = 0 := by
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, hP, Polynomial.eval_map_algebraMap, p1]
  refine w148159 (((w200714.1 a).and (w153485.1 b)).mono fun n e => h _ ⟨P.map (ev kt n), fun z => e.1 ?_, ?_⟩)
  · have := congrArg (fun r : Polynomial kt => ((r.coeff p.natDegree : kt) : κ)) z
    simp only [Polynomial.coeff_map] at this
    exact this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (ev κ n) s).symm.trans e.2
theorem w384949.w971033 (ι : Fin 3 → w704041 κ 1) (t : Fin 2 → κ) : v749107 ι t = fun i => eval t (ι i) := by
  funext i
  rw [v749107, aeval_eq_eval]
theorem w384949.w351916 [IsAlgClosed κ] [CharZero κ] (w448229 : w157879) {f : v838904 κ 2} {m} {ι : Fin 3 → w704041 κ 1} {q} {Y : Set (w248617 → κ)}
    (p : w682678 m ι q) (w223984 : ∀ z ∈ Y, z ∘ .inl = v749107 ι (z ∘ .inr)) (y2 : ∀ G : w704041 κ 1, w042895 G → ∃ z ∈ Y, eval (z ∘ .inr) G ≠ 0)
    (fx : w693383 f Y) {l : ℕ} {ψ : v838904 κ 1} {R : Finset (MvPolynomial w248617 κ)} {M : Matrix (Fin 2) (Fin 2) κ}
    (hc : w129986 f l ψ R) (hM : M.det ≠ 0) (h : ∀ t, w430761 R (v749107 ι t) (M *ᵥ t)) {P : MvPolynomial w248617 κ} (hP : P ∈ R)
    {G : w704041 κ 2} (g1 : w042895 G) {s : Fin 2 → κ} (g2 : ∀ y, eval y G = eval (Sum.elim y s) P) : q ∣ G := by
  obtain ⟨A, hA, eA⟩ : ∃ A : Fin 2 → MvPolynomial w248617 κ, (∀ i, w888657 (A i) (0, 1)) ∧
      ∀ (z : w248617 → κ) i, eval z (A i) = (M *ᵥ (z ∘ .inr)) i := by
    refine ⟨fun i => ∑ k : Fin 2, C (M i k) * X (.inr k), fun i => ?_, fun z i => by simp [mulVec, dotProduct]⟩
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => IsWeightedHomogeneous.C_mul ?_ _
    exact isWeightedHomogeneous_X κ _ (Sum.inr k : w248617)
  have h3 : ∀ z ∈ Y, w430761 R (z ∘ .inl) fun i => eval z (A i) := fun z hz => by
    rw [show (fun i => eval z (A i)) = M *ᵥ (z ∘ .inr) from funext (eA z), w223984 z hz]
    exact h _
  rcases fx l ψ R A (0, 1) hc hA h3 with a | ⟨c, c0, a⟩
  · refine ((w448229 κ m ι q p).1 G g1).1 (by_contra fun ne => ?_)
    have hh : (bind₁ ι G).IsHomogeneous (m * G.totalDegree) := g1.2.aeval ι p.hom.1
    obtain ⟨z, hz, u⟩ := y2 _ (w042895.w647353 hh ne).1
    have w := a z hz s P hP
    rw [w223984 z hz, w971033, aeval_eq_eval] at w
    rw [w979088, g2] at u
    exact u w
  · obtain ⟨H, hH, w239445⟩ : ∃ H : w704041 κ 1, H.IsHomogeneous 1 ∧ ∀ t : Fin 2 → κ, eval t H = (c ᵥ* M) ⬝ᵥ t := by
      generalize c ᵥ* M = v
      exact ⟨∑ k : Fin 2, C (v k) * X k, IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X (v k) k,
        fun t => by simp [dotProduct]⟩
    have H0 : H ≠ 0 := fun z => c0 (eq_zero_of_vecMul_eq_zero hM (dotProduct_eq_zero _ fun t => by rw [← w239445, z, map_zero]))
    obtain ⟨z, hz, u⟩ := y2 H (w042895.w647353 hH H0).1
    have w := a z hz
    simp only [eA] at w
    rw [w239445, ← dotProduct_mulVec] at u
    exact (u w).elim

theorem w839729 : w240160 := by
  intro w448229 κ _ _ _ f _ kt b m ι q φ Y hc h
  let _ : Algebra κ (w650785 κ) := (π.comp (Pi.constRingHom ℕ κ)).toAlgebra
  have w220534 : ∀ {τ : Type} (G : MvPolynomial τ κ), w977758 (fun _ => G) (map (algebraMap κ (w650785 κ)) G) := w977758.const
  have w468006 : ∀ {τ : Type} (y : ℕ → τ → κ) (G : MvPolynomial τ κ),
      aeval (fun i => π fun n => y n i) G = π fun n => eval (y n) G := fun y G => by
    rw [aeval_def, ← eval_map]; exact (w220534 G).eval y
  choose m' m1 w066881 using fun j => w046667 (m := fun n => m (n + j)) (.of_forall fun n => (h.w102136.pr _).1)
  choose ι' q' p1 p2 w042049 using fun j => w442019 (m := m' j) (ι := fun n => ι (n + j)) (q := fun n => q (n + j))
    ((w066881 j).mono fun n e => e ▸ (h.w102136.pr _).2)
  choose φ' f1 using fun j => w798689 (φ := fun n => φ (n + j)) fun n => w234670 h.w102136 _
  have fin : ∀ G : w704041 κ 2, (∀ᶠ n in v691239, q n ∣ G) → G = 0 := fun G d => by_contra fun ne =>
    notMem_hyperfilter_of_finite (w375778 (fun n => (h.w102136.pr n).2.prime) h.ne ne) d
  have w094809 : ∀ t : ℕ → Fin 2 → κ, v749107 (ι' 0) (fun i => π fun n => t n i) = fun i => π fun n => v749107 (ι n) (t n) i :=
    fun t => by simp only [w971033]; exact funext fun i => (p2 0 i).eval t
  refine ⟨w650785 κ, _, v417229, _, w304660 kt, m', ι', q', φ', ⟨fun j => ⟨m1 j, p1 j⟩, fun j => ?_⟩, w628913 hc,
    fun j i α => ?_, fun P Q a c => ?_, fun G d => fin G ((w042049 0).v375454 (w220534 G) d), fun l Z w702372 z0 w617143 w020316 t t' t0 a => ?_,
    fun l ψ R M w784771 hM a P hP => by_contra fun ne => ?_⟩
  · choose c hc using h.w102136.step
    exact ⟨π fun n => c (n + j), fun i => ((w977758.v011456 (f1 j) (p2 (j + 1) i)).eq ((w977758.C _).mul (w977758.v011456 (p2 j)
      (w220534 (f.F i))))).2 (.of_forall fun n => (hc (n + j) i).trans (by rw [Algebra.algebraMap_self, MvPolynomial.map_id]))⟩
  · rw [(f1 j i).coeff]
    exact w148159 (.of_forall fun n => h.w350050 _ i α)
  · choose r hr using fun x : w304660 kt => x.2
    rw [show (Subtype.val : w304660 kt → w650785 κ) = fun x => π fun n => (r x n : κ) from funext fun x => (hr x).symm,
      w468006 fun n x => (r x n : κ)] at a c
    obtain ⟨n, u⟩ := ((w153485.1 a).and (w200714.1 c)).exists
    exact ⟨_, fun x => (r x n).2, u⟩
  · obtain ⟨t, rfl⟩ := w530065 t
    obtain ⟨t', rfl⟩ := w530065 t'
    simp only [w094809, w468006, w153485, ← eventually_and, ← eventually_all_finset] at a
    obtain ⟨c, hc⟩ := ((a.and (Ultrafilter.eventually_not.2 (v343910.not.1 t0))).mono fun n u =>
      h.one n l Z w702372 z0 w617143 w020316 (t n) (t' n) u.2 (by simpa only [aeval_eq_eval] using u.1)).choice
    exact ⟨π c, funext fun i => (w970327.2 (hc.mono fun n e => congrFun e i)).trans (map_mul π c fun n => t n i)⟩
  · obtain ⟨e, hR⟩ := w784771.w921870 P hP
    choose N hN using fun i k => w036962 (M i k)
    obtain rfl : π.mapMatrix (Matrix.of N) = M := Matrix.ext hN
    generalize Matrix.of N = N at hM a
    rw [← RingHom.map_det, w200714] at hM
    obtain ⟨z, hz⟩ : ∃ z, eval z P ≠ 0 := not_forall.1 fun u => ne (MvPolynomial.funext fun z => (u z).trans (map_zero _).symm)
    have g2 : ∀ y : Fin 3 → κ, eval y (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : w704041 κ 2) =
        eval (Sum.elim y (z ∘ .inr)) P := fun y => by
      rw [w979088]
      congr 2
      funext i
      cases i <;> simp
    have w586492 : (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : w704041 κ 2) ≠ 0 := fun u => hz (by
      rw [← Sum.elim_comp_inl_inr z, ← g2, u, map_zero])
    have g1 := (w042895.w647353 (w748111 hR (AddMonoidHom.fst ℕ ℕ) (by
      rintro (i | k)
      exacts [isHomogeneous_X κ i, isHomogeneous_C _ _])) w586492).1
    have a' : ∀ᶠ n in v691239, ∀ t, ∀ P' ∈ R, eval (Sum.elim (v749107 (ι n) t) ((ev κ n).mapMatrix N *ᵥ t)) P' = 0 :=
      w931821 fun t => (eventually_all_finset R).2 fun P' hP' => by
      rw [← w153485, ← w468006 fun n => Sum.elim (v749107 (ι n) (t n)) ((ev κ n).mapMatrix N *ᵥ t n),
        ← a (fun i => π fun n => t n i) P' hP', w094809]
      congr 2
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        refine Eq.trans (congrArg π (funext fun n => ?_)) (π.map_mulVec N (fun i n => t n i) i)
        exact ((ev κ n).map_mulVec N (fun i n => t n i) i).symm
    exact w586492 (fin _ ((hM.and a').mono fun n u => w351916 w448229 (h.w102136.pr n).2 (h.w978293 n).1 (h.w978293 n).2 (h.fx n) w784771
      (fun w => u.1 (((ev κ n).map_det N).trans w)) (fun t P' hP' => by simpa only [aeval_eq_eval] using u.2 t P' hP')
      hP g1 g2))

end
end w901613.w546555
