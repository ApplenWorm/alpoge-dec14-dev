module
public import P.M19796
public import P.M28137
public import P.M58801

@[expose] public section

noncomputable section

namespace w439130.w611278.w264068

open w357961 w357961.w560388.w846893 MvPolynomial w439130

section w090445

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]

def v545052 (l : ι) : v973332 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def w476218 (l : ι) : v973332 (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def w853298 : MvPolynomial ι ℤ →+* v129527 (w080701.w702044 p) (fun _ : ι => 2) :=
  eval₂Hom (Int.castRingHom _) fun l => X (v545052 l)

def w868583 (l : ι) :
    Derivation (w080701.w702044 p) (v129527 (w080701.w702044 p) (fun _ : ι => 2))
      (v129527 (w080701.w702044 p) (fun _ : ι => 2)) :=
  pderiv (v545052 l) - (X (v545052 l) ^ (p - 1) : v129527 (w080701.w702044 p) (fun _ : ι => 2)) •
    pderiv (w476218 l)

theorem w900127 (V : v897773 ι) (i : V.dependent) :
    (V.v064536 p i).coeff 0 = w853298 p (V.eqn i) := by
  have h : (WittVector.constantCoeff (p := p)
      (R := v129527 (w080701.w702044 p) (fun _ : ι => 2))).comp
      (aeval (w317477 p (fun _ : ι => 2) (w080701.w702044 p))).toRingHom = w853298 p := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [w853298, v545052, w317477]
  exact DFunLike.congr_fun h (V.eqn i)

omit [DecidableEq ι] in
theorem w099123 {l m : ι} : v545052 m = v545052 l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : v973332 (fun _ : ι => 2) => v.1.1) h
    simpa [v545052] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem w068513 {l m : ι} : w476218 m = w476218 l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : v973332 (fun _ : ι => 2) => v.1.1) h
    simpa [w476218] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem w461251 (l m : ι) : w476218 m ≠ v545052 l := by
  intro h
  have := congrArg (fun v : v973332 (fun _ : ι => 2) => v.1.2) h
  simp [v545052, w476218] at this

def w639929 (l : ι) :
    Derivation ℤ (v129527 ℤ (fun _ : ι => 2)) (v129527 ℤ (fun _ : ι => 2)) :=
  pderiv (v545052 l) - (X (v545052 l) ^ (p - 1) : v129527 ℤ (fun _ : ι => 2)) • pderiv (w476218 l)

omit [DecidableEq ι] in
theorem w175665 (l : ι) :
    w317477 p (fun _ : ι => 2) (w080701.w702044 p) l =
      WittVector.map (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)))
        (w317477 p (fun _ : ι => 2) ℤ l) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  unfold w317477
  rw [WittVector.coeff_mk, WittVector.coeff_mk]
  split_ifs
  · exact (map_X _ _).symm
  · exact (map_zero _).symm

theorem w291260 {σ R S : Type} [CommRing R] [CommRing S] (k : R →+* S)
    (x : σ → R) (f : MvPolynomial σ ℤ) : k (aeval x f) = aeval (fun s => k (x s)) f := by
  have := MvPolynomial.comp_aeval (R := ℤ) x k.toIntAlgHom
  exact DFunLike.congr_fun this f

theorem w937007 (V : v897773 ι) (i : V.dependent) :
    V.v064536 p i = WittVector.map (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)))
      (aeval (w317477 p (fun _ : ι => 2) ℤ) (V.eqn i)) := by
  unfold v897773.v064536
  rw [w291260]
  exact congrArg (fun x => aeval x (V.eqn i)) (funext (w175665 p))

theorem w099239 {R : Type} [CommRing R] (w : WittVector p R) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : R) * w.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp
  ring

omit [DecidableEq ι] [Fact p.Prime] in
theorem w932007 (l m : ι) :
    w639929 p l (X (v545052 m) ^ p + (p : v129527 ℤ (fun _ : ι => 2)) * X (w476218 m)) = 0 := by
  classical
  by_cases h : m = l
  · subst h
    simp [w639929, Derivation.leibniz_pow, pderiv_X, w461251]
    ring
  · simp [w639929, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, w099123, h,
      w461251]
    intro hmn
    exact absurd (w068513.1 hmn) h

omit [DecidableEq ι] [Fact p.Prime] in
theorem w886428 (l : ι) (f : MvPolynomial ι ℤ) :
    w639929 p l (aeval (fun m => X (v545052 m) ^ p +
      (p : v129527 ℤ (fun _ : ι => 2)) * X (w476218 m)) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f m hf =>
    rw [map_mul, Derivation.leibniz, hf, aeval_X, w932007]
    simp

omit [DecidableEq ι] in
theorem w176226 (l : ι) (f : MvPolynomial ι ℤ) :
    w639929 p l ((aeval (w317477 p (fun _ : ι => 2) ℤ) f).coeff 1) =
      -((aeval (w317477 p (fun _ : ι => 2) ℤ) f).coeff 0 ^ (p - 1) *
        w639929 p l ((aeval (w317477 p (fun _ : ι => 2) ℤ) f).coeff 0)) := by
  set w := aeval (w317477 p (fun _ : ι => 2) ℤ) f
  have hg : WittVector.ghostComponent 1 w = aeval (fun m => X (v545052 m) ^ p +
      (p : v129527 ℤ (fun _ : ι => 2)) * X (w476218 m)) f := by
    rw [w291260]
    refine congrArg (fun x => aeval x f) (funext fun m => ?_)
    rw [w099239]
    unfold w317477
    rw [WittVector.coeff_mk]
    simp [v545052, w476218]
  rw [w099239] at hg
  have h0 := congrArg (w639929 p l) hg
  rw [w886428, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast] at h0
  have hp : (p : v129527 ℤ (fun _ : ι => 2)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : (p : v129527 ℤ (fun _ : ι => 2)) * (w.coeff 0 ^ (p - 1) * w639929 p l (w.coeff 0) +
      w639929 p l (w.coeff 1)) = 0 := by
    rw [← h0]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_left hp
  linear_combination h2

omit [DecidableEq ι] in
theorem w824470 (l : ι) (c : v129527 ℤ (fun _ : ι => 2)) :
    w868583 p l (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) c) =
      MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) (w639929 p l c) := by
  simp [w868583, w639929, pderiv_map]

theorem w069282 (V : v897773 ι) (i : V.dependent) (l : ι) :
    w868583 p l ((V.v064536 p i).coeff 1) =
      -((V.v064536 p i).coeff 0 ^ (p - 1) * w868583 p l ((V.v064536 p i).coeff 0)) := by
  rw [w937007, WittVector.map_coeff, WittVector.map_coeff, w824470, w824470,
    w176226]
  simp

omit [DecidableEq ι] in
theorem w793371 : Function.Injective (v545052 (ι := ι)) := by
  intro a b h
  simpa [v545052] using congrArg (fun v : v973332 (fun _ : ι => 2) => v.1.1) h

omit [DecidableEq ι] in
theorem w632313 (f : MvPolynomial ι ℤ) :
    w853298 p f = rename v545052 (map (Int.castRingHom (w080701.w702044 p)) f) := by
  have h : (w853298 p : MvPolynomial ι ℤ →+* v129527 (w080701.w702044 p) (fun _ : ι => 2)) =
      (rename v545052 : MvPolynomial ι (w080701.w702044 p) →ₐ[w080701.w702044 p]
        v129527 (w080701.w702044 p) (fun _ : ι => 2)).toRingHom.comp
                (map (Int.castRingHom (w080701.w702044 p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w853298]
    · intro i
      simp [w853298]
  exact RingHom.congr_fun h f

omit [DecidableEq ι] in
theorem w985798 (l : ι) (f : MvPolynomial ι ℤ) :
    w868583 p l (w853298 p f) = w853298 p (pderiv l f) := by
  classical
  rw [w632313, w632313]
  simp only [w868583, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  rw [pderiv_rename w793371, pderiv_map]
  have h : pderiv (w476218 l)
      (rename v545052 (map (Int.castRingHom (w080701.w702044 p)) f)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro w573381
    obtain ⟨m, _, hm⟩ := Finset.mem_image.1 (vars_rename _ _ w573381)
    have := congrArg (fun v : v973332 (fun _ : ι => 2) => v.1.2) hm
    simp [v545052, w476218] at this
  rw [h, mul_zero, sub_zero]

theorem w382182 (V : v897773 ι) : V.w647281 p = w853298 p V.Δ ^ p := by
  have h : (w199037 p (fun _ : ι => 2) (w080701.w702044 p)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom (w080701.w702044 p))) =
      (frobenius (v129527 (w080701.w702044 p) (fun _ : ι => 2)) p).comp (w853298 p) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [w853298, v545052, w199037, w317477, frobenius_def]
  exact DFunLike.congr_fun h V.Δ

omit [DecidableEq ι] in
theorem w744804 (u : ι) :
    w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) = X (v545052 u) ^ p := by
  simp [w199037, w317477, v545052]

omit [DecidableEq ι] in
theorem w826330 (z : ι → ℤ) (f : MvPolynomial ι ℤ) :
    ev (w080701.w702044 p) (fun _ : ι => 2) (w664217 p (w080701.w702044 p) z) (w853298 p f) =
      (eval z f : w080701.w702044 p) := by
  have h : (ev (w080701.w702044 p) (fun _ : ι => 2) (w664217 p (w080701.w702044 p) z)).toRingHom.comp
      (w853298 p) = (Int.castRingHom (w080701.w702044 p)).comp (MvPolynomial.eval z) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, w853298, coe_eval₂Hom, eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, aeval_X, eval_X, eq_intCast]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) (z l)
  exact DFunLike.congr_fun h f

omit [DecidableEq ι] in
theorem w910014 (l : ι) : w269440 p (v545052 l) = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w269440, v545052]
  field_simp
  ring

omit [DecidableEq ι] in
theorem w357181 (l : ι) : w269440 p (w476218 l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w269440, w476218]
  field_simp

omit [DecidableEq ι] in
theorem w318620 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1)
    (f : MvPolynomial ι ℤ) :
    w853298 p f ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω (f.totalDegree / p) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [w632313, w606670]
  intro a ha
  rw [support_rename_of_injective w793371] at ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
  have w446516 := le_totalDegree (support_map_subset _ _ hm)
  rw [v957260, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  calc (m.sum fun l c => c • (ω (v545052 l).1.1 * w269440 p (v545052 l)))
      ≤ m.sum fun _ c => (c : ℝ) / p := by
        unfold Finsupp.sum
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only
        rw [w910014, nsmul_eq_mul]
        have h1 : ω (v545052 l).1.1 * (1 / (p : ℝ)) ≤ 1 / p :=
          mul_le_of_le_one_left (by positivity) (hω l).2
        calc (m l : ℝ) * (ω (v545052 l).1.1 * (1 / p)) ≤ (m l : ℝ) * (1 / p) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (m l : ℝ) / p := by ring
    _ = ((m.sum fun _ c => c : ℕ) : ℝ) / p := by
        unfold Finsupp.sum
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ f.totalDegree / p := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast w446516) hp.le

omit [DecidableEq ι] in
theorem w282860 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ')
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (hF : F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω γ) :
    F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω γ' :=
  w606670.2 fun a ha => (w606670.1 hF a ha).trans h

omit [DecidableEq ι] in
theorem w900728 {ω : ι → ℝ} {γ : ℝ} (s : v174850 (fun _ : ι => 2))
    (c : w080701.w702044 p) (h : v957260 p ω s ≤ γ) :
    monomial s c ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω γ := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact h

omit [DecidableEq ι] in
theorem w825008 {ω : ι → ℝ} (v : v973332 (fun _ : ι => 2)) :
    (X v : v129527 (w080701.w702044 p) (fun _ : ι => 2)) ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω (ω v.1.1 * w269440 p v) :=
  w900728 p _ _ (by simp [v957260, Finsupp.weight_single])

omit [DecidableEq ι] in
theorem w788563 {ω : ι → ℝ} (v : v973332 (fun _ : ι => 2))
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω d) :
    pderiv v F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω (d - ω v.1.1 * w269440 p v) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases w401429 : s v = 0
  · simp [w401429]
  · apply w900728
    have h1 : Finsupp.single v 1 ≤ s := by
      simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 w401429
    have h2 := w763942 (p := p) ω (s - Finsupp.single v 1) (Finsupp.single v 1)
    rw [tsub_add_cancel_of_le h1] at h2
    have h3 : v957260 p ω (Finsupp.single v 1) = ω v.1.1 * w269440 p v := by
      simp [v957260, Finsupp.weight_single]
    have h4 := w606670.1 hF s hs
    linarith

omit [DecidableEq ι] in
theorem w339264 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) (l : ι)
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω d) :
    w868583 p l F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω d := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp : (0 : ℝ) < p := by linarith
  simp only [w868583, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.sub_mem _ ?_ ?_
  · refine w282860 p ?_ (w788563 p (v545052 l) hF)
    have : 0 ≤ ω (v545052 l).1.1 * w269440 p (v545052 l) :=
      mul_nonneg (hω l) (w267481 (p := p) _).le
    linarith
  · have h := w294710 (w539713 (w825008 p (ω := ω) (v545052 l)) (p - 1))
      (w788563 p (w476218 l) hF)
    refine w282860 p ?_ h
    rw [w910014, w357181, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    have h0 : ω (v545052 l).1.1 = ω l := rfl
    have w918091 : ω (w476218 l).1.1 = ω l := rfl
    rw [h0, w918091]
    have e : ((p : ℝ) - 1) * (ω l * (1 / p)) = ω l - ω l / p := by
      field_simp
    have : 0 ≤ ω l / p := div_nonneg (hω l) hp.le
    rw [e]
    linarith

omit [DecidableEq ι] in
theorem w558718 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι)
    (a : ℕ) :
    (X (v545052 u) ^ p) ^ a ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine w282860 p ?_ (w539713 (w539713 (w825008 p (ω := ω) (v545052 u)) p) a)
  rw [w910014]
  have h0 : ω (v545052 u).1.1 = ω u := rfl
  rw [h0]
  have e : (p : ℝ) * (ω u * (1 / p)) = ω u := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hω u).2

end w090445

section w199437

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : v897773 ι)

def v882934 : Matrix V.dependent V.dependent (MvPolynomial ι ℤ) :=
  Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)

def w095044 : MvPolynomial ι ℤ := Classical.choose V.w245440

def w206245 (l i : V.dependent) : MvPolynomial ι ℤ :=
  w095044 V * (v882934 V).adjugate l i

theorem w829714 (i j : V.dependent) :
    ∑ l, w206245 V l i * pderiv (l : ι) (V.eqn j) = if i = j then V.Δ else 0 := by
  have hc := Classical.choose_spec V.w245440
  have hm : ∑ l, (v882934 V).adjugate l i * v882934 V j l =
      ((v882934 V) * (v882934 V).adjugate) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
  have hs : ∑ l, w206245 V l i * pderiv (l : ι) (V.eqn j) =
      w095044 V * ∑ l, (v882934 V).adjugate l i * v882934 V j l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [w206245, v882934, mul_assoc]
  rw [hs, hm]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    rw [mul_comm]
    exact hc.symm
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

def w957878 [Fintype V.dependent] (i : V.dependent) :
    Derivation (w080701.w702044 p) (v129527 (w080701.w702044 p) (fun _ : ι => 2))
      (v129527 (w080701.w702044 p) (fun _ : ι => 2)) :=
  ∑ l, w853298 p (w206245 V l i) • w868583 p (l : ι)

theorem w910200 {s : Finset V.dependent}
    (f : V.dependent → Derivation (w080701.w702044 p) (v129527 (w080701.w702044 p) (fun _ : ι => 2))
      (v129527 (w080701.w702044 p) (fun _ : ι => 2))) (x : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
    (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem w156786 [Fintype V.dependent] (i j : V.dependent) :
    w957878 p V i ((V.v064536 p j).coeff 0) = if i = j then w853298 p V.Δ else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  rw [w957878, w910200, w900127]
  simp_rw [Derivation.smul_apply, w985798, smul_eq_mul, ← map_mul, ← map_sum,
    w829714, apply_ite (w853298 p), map_zero]

theorem w579127 [Fintype V.dependent] (i j : V.dependent) :
    w957878 p V i ((V.v064536 p j).coeff 1) =
      if i = j then -((V.v064536 p j).coeff 0 ^ (p - 1) * w853298 p V.Δ) else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  have h0 := w156786 p V i j
  rw [w957878, w910200] at h0 ⊢
  simp_rw [Derivation.smul_apply, w069282, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, mul_left_comm _ ((V.v064536 p j).coeff 0 ^ (p - 1)),
    ← Finset.mul_sum]
  simp_rw [Derivation.smul_apply, smul_eq_mul] at h0
  rw [h0]
  split_ifs <;> simp

theorem w704299 [Fintype V.dependent] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) {e : ℕ}
    (he : ∀ l, (w206245 V l i).totalDegree ≤ e) {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    {d : ℝ} (hF : F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω d) :
    w957878 p V i F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω (d + e / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [w957878, w910200]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  refine w282860 p ?_ (w294710 (w318620 p hω (w206245 V l i))
    (w339264 p (fun l => (hω l).1) (l : ι) hF))
  have : ((w206245 V l i).totalDegree : ℝ) / p ≤ e / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast he l) hp.le
  linarith

end w199437

end w439130.w611278.w264068
