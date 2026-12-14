module

public import P.M03648
public import P.M82996
public import P.M36968
public import P.M21302
public import P.M07867

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571.v612257.w741474

open MvPolynomial w439130.V.w618655 Fintype w439130.w364882 w006047

section Gauss
variable {σ : Type}

theorem w550871 (n : ℕ) : ∀ (q b d : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ),
    map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b → map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c →
    0 < n → (∀ k, 0 < k → k < n → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c) → ∀ m, (n : ℤ) ∣ q.coeff m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q b d c hqc hd hn w159613 m
  by_cases h1 : n = 1
  · subst h1; simp
  have hp : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨n', hn'⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac with w008784
  have w294398 : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, mul_zero] at hn'; omega
    · exact h
  have w945051 : n' < n := by rw [hn']; nlinarith [hp.two_le]
  haveI := Fact.mk hp
  have hinj : Function.Injective (map (algebraMap ℤ ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :=
    MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  have w146431 : q * d = (n : MvPolynomial σ ℤ) * b := hinj (by
    rw [map_mul, map_mul, hd, map_natCast, ← hqc]; ring)
  have hφ : ∀ r' : ℤ, Int.castRingHom (ZMod p) r' = 0 ↔ (p : ℤ) ∣ r' := fun r' => by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r' p
  have w728137 : map (Int.castRingHom (ZMod p)) q * map (Int.castRingHom (ZMod p)) d = 0 := by
    have hp0 : ((p : MvPolynomial σ (ZMod p))) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial σ (ZMod p)), ZMod.natCast_self, map_zero]
    rw [← map_mul, w146431, map_mul, map_natCast, hn', Nat.cast_mul, hp0, zero_mul, zero_mul]
  have w357838 : map (algebraMap ℤ ℚ) (C (p : ℤ) : MvPolynomial σ ℤ) = (p : MvPolynomial σ ℚ) := by simp
  rcases mul_eq_zero.mp w728137 with w190203 | w579870
  · obtain ⟨q', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ q).mpr w190203
    have hc' : map (algebraMap ℤ ℚ) q' * ((p : MvPolynomial σ ℚ) * c) = map (algebraMap ℤ ℚ) b := by
      rw [← hqc, map_mul, w357838]; ring
    have hd' : map (algebraMap ℤ ℚ) d = (n' : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      rw [hd, hn', Nat.cast_mul]; ring
    have w855199 : ∀ k, 0 < k → k < n' → ∀ d' : MvPolynomial σ ℤ,
        map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      intro k hk w999132 d' h
      exact w159613 (k * p) (Nat.mul_pos hk hp.pos) (by rw [hn']; nlinarith [hp.pos]) d'
        (by rw [h, Nat.cast_mul]; ring)
    have := ih n' w945051 q' b d _ hc' hd' w294398 w855199 m
    rw [coeff_C_mul, hn', Nat.cast_mul]
    exact mul_dvd_mul_left _ this
  · obtain ⟨d', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ d).mpr w579870
    refine absurd ?_ (w159613 n' w294398 w945051 d')
    have hp0 : (p : MvPolynomial σ ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [← w357838, ← map_mul, hd, hn', Nat.cast_mul, w357838]; ring

theorem w820064 (q b : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ)
    (h : map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b) {m : σ →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (q.coeff m).natAbs ∧
      ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c := by
    obtain ⟨N, hN, d, hd⟩ := w155973 c
    exact ⟨N, Nat.pos_of_ne_zero hN, d, hd⟩
  obtain ⟨hn, d, hd⟩ := Nat.find_spec hex
  have w159613 : ∀ k, 0 < k → k < Nat.find hex → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c :=
    fun k hk w999132 d' h' => Nat.find_min hex w999132 ⟨hk, d', h'⟩
  have hdvd := w550871 (Nat.find hex) q b d c h hd hn w159613 m
  refine ⟨Nat.find hex, hn, Nat.le_of_dvd (Int.natAbs_pos.mpr hm) ?_, d, hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hdvd

end Gauss

section w991617
variable {σ τ : Type}

theorem w903527 {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (rename f P) :=
  (w951798 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 h f

theorem w830596 {g : ℕ} (f : σ → τ) {q : Polynomial (MvPolynomial σ ℤ)} (h : w596923 g q) :
    w596923 g (q.map (rename f).toRingHom) :=
  ⟨(Polynomial.natDegree_map_le).trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact w903527 f (h.2 k)⟩

end w991617

private theorem w299535 {K : Type} [Field K] {k k' : Type} [CommRing k] [CommRing k']
    [Algebra k K] [Algebra k' K] (A : Subalgebra k K) (B : Subalgebra k' K) (hAB : ∀ z ∈ A, z ∈ B)
    {x : K} (h : IsIntegral A x) : IsIntegral B x := by
  let φ : A →+* B :=
    { toFun := fun z => ⟨z, hAB z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem w061347 {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) {x : K}
    (h : IsIntegral (w978860 u) x) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x :=
  w299535 _ _ (fun z hz => by
    have hle : w978860 u ≤ (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hz) h

section Model
variable (E : w198150)

def w534667 : Fin (card E.τ) → E.K := E.y ∘ (equivFin E.τ).symm

def w287444 : MvPolynomial E.τ ℤ →+* MvPolynomial (Fin (card E.τ)) ℤ := (rename (equivFin E.τ)).toRingHom

def w603081 : MvPolynomial (Fin (card E.τ)) ℤ →+* MvPolynomial E.τ ℤ := (rename (equivFin E.τ).symm).toRingHom

variable {E}

theorem w519816 (p : MvPolynomial E.τ ℤ) : aeval (w534667 E) (w287444 E p) = aeval E.y p := by
  have h : w534667 E ∘ equivFin E.τ = E.y := by funext i; simp [w534667]
  simp only [w287444, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h]

theorem w519284 (p : MvPolynomial (Fin (card E.τ)) ℤ) : aeval E.y (w603081 E p) = aeval (w534667 E) p := by
  simp only [w603081, w534667, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]

theorem w150935 (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) (v : E.K) :
    (q.map (w603081 E)).eval₂ (aeval E.y).toRingHom v = q.eval₂ (aeval (w534667 E)).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => w519284 p

theorem w650423 (q : Polynomial (MvPolynomial E.τ ℤ)) (v : E.K) :
    (q.map (w287444 E)).eval₂ (aeval (w534667 E)).toRingHom v = q.eval₂ (aeval E.y).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => w519816 p

theorem w235477 (p : MvPolynomial E.τ ℤ) : w603081 E (w287444 E p) = p := by
  simp [w603081, w287444, rename_rename]

theorem w620023 (p : MvPolynomial (Fin (card E.τ)) ℤ) : w287444 E (w603081 E p) = p := by
  simp [w603081, w287444, rename_rename]

theorem w899029 (q : Polynomial (MvPolynomial E.τ ℤ)) : (q.map (w287444 E)).map (w603081 E) = q := by
  rw [Polynomial.map_map, show (w603081 E).comp (w287444 E) = RingHom.id _ from RingHom.ext w235477,
    Polynomial.map_id]

theorem w378139 (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    (q.map (w603081 E)).map (w287444 E) = q := by
  rw [Polynomial.map_map, show (w287444 E).comp (w603081 E) = RingHom.id _ from RingHom.ext w620023,
    Polynomial.map_id]

theorem w285758 {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K}
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)
    (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    q.eval₂ (aeval (w534667 E)).toRingHom Y = 0 ↔ F.map (w287444 E) ∣ q := by
  rw [← w150935, hF]
  constructor
  · intro h
    have := Polynomial.map_dvd (w287444 E) h
    rwa [w378139] at this
  · intro h
    have := Polynomial.map_dvd (w603081 E) h
    rwa [w899029] at this

def w351319 (E : w198150) : Fin (card E.τ) → MvPolynomial (Option E.τ) ℤ :=
  fun k => X (some ((equivFin E.τ).symm k))

theorem w077812 (Y : E.K) (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ))
    (v : MvPolynomial (Option E.τ) ℤ) :
    aeval (fun o : Option E.τ => o.elim Y E.y) (q.eval₂ (aeval (w351319 E)).toRingHom v) =
      q.eval₂ (aeval (w534667 E)).toRingHom (aeval (fun o : Option E.τ => o.elim Y E.y) v) := by
  have h := Polynomial.hom_eval₂ q (aeval (R := ℤ) (w351319 E)).toRingHom
    (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom v
  have hc : (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom.comp
      (aeval (R := ℤ) (w351319 E)).toRingHom = (aeval (R := ℤ) (w534667 E)).toRingHom := by
    have h2 := MvPolynomial.comp_aeval (R := ℤ) (f := w351319 E)
      (φ := aeval (R := ℤ) fun o : Option E.τ => o.elim Y E.y)
    have h3 : (fun i => aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y) (w351319 E i)) = w534667 E := by
      funext i; simp [w351319, w534667]
    rw [h3] at h2
    exact congrArg AlgHom.toRingHom h2
  rw [hc] at h
  exact h

end Model


section Model
variable {E : w198150}

theorem w878092 (i : Fin (card E.τ)) :
    w596923 1 (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using (w951798 (Fin (card E.τ)) (Fin (card E.τ)) 1 1 (X i : MvPolynomial (Fin (card E.τ)) ℤ) 0).2.2.2.2.1 (w721313 i)
  · simpa using w191211 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using w231464 (σ := Fin (card E.τ)) 1

theorem w478922 : w596923 1 (Polynomial.X : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using w231464 (σ := Fin (card E.τ)) 1
  · simpa using w191211 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X] using w231464 (σ := Fin (card E.τ)) 1

theorem w443058 (i : Fin (card E.τ)) :
    w596923 1 (Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨by simp, fun k => ?_⟩
  rcases k with _ | k
  · simpa using w721313 i
  · simpa [Polynomial.coeff_C] using w231464 (σ := Fin (card E.τ)) 1

def w009248 (s : ℕ) (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (hτ : card E.τ ≤ s) (w115941 : F.Monic)
    (w172889 : w596923 s F)
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) :
    v827334 (s + 1) (fun o : Option E.τ => o.elim Y E.y) where
  dim := card E.τ
  base := w351319 E
  prim := X none
  lead := 1
  eqn o := o.elim (F.map (w287444 E)) fun j => Polynomial.X - Polynomial.C (X (equivFin E.τ j))
  minimal := F.map (w287444 E)
  den := 1
  num o := o.elim Polynomial.X fun j => Polynomial.C (X (equivFin E.τ j))
  size := by
    have hF' : w596923 (s + 1) (F.map (w287444 E)) :=
      w979175 (Nat.le_succ s) (w830596 _ w172889)
    have h1 : 1 ≤ s + 1 := by omega
    refine ⟨by omega, h1, fun k => w814784 h1 (w721313 _),
      w814784 h1 (w721313 _), fun o => ?_, hF', w814784 h1 ?_⟩
    · cases o with
      | none => exact ⟨hF', w979175 h1 w478922⟩
      | some j => exact ⟨w979175 h1 (w878092 _), w979175 h1 (w443058 _)⟩
    · simpa using w191211 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  indep := by
    have h := E.indep.comp _ (equivFin E.τ).symm.injective
    convert h using 1
    funext k; simp [w351319]
  w364104 := Nat.one_pos
  w159042 o := by
    cases o with
    | none => exact w115941.map _
    | some j => exact Polynomial.monic_X_sub_C _
  w275331 o := by
    rw [v064536, RingHom.mem_ker]
    erw [w077812]
    cases o with
    | none =>
      simp only [Option.elim, one_smul, aeval_X]
      rw [w650423]
      exact (hF F).mpr dvd_rfl
    | some j => simp [w534667]
  w715110 := w115941.map _
  w770042 q := by
    rw [v064536, RingHom.mem_ker]
    erw [w077812]
    simp only [aeval_X, Option.elim]
    exact w285758 hF q
  den_ne_zero := one_ne_zero
  den_mul o := by
    cases o <;> simp [w351319]

end Model


section Model
variable {E : w198150} {s : ℕ} {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K} (hτ : card E.τ ≤ s) (w115941 : F.Monic)
  (w172889 : w596923 s F)
  (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)

theorem w873262 : (w009248 s F Y hτ w115941 w172889 hF).w294808 = w534667 E := by
  funext k; simp [v827334.w294808, w009248, w351319, w534667] <;> rfl

theorem w176669 : (w009248 s F Y hτ w115941 w172889 hF).w045246 = Y := by
  simp [v827334.w045246, w009248]

theorem w015937 :
    (w009248 s F Y hτ w115941 w172889 hF).w739387 = w287444 E (F.resultant F.derivative F.natDegree (F.natDegree - 1)) := by
  show (F.map (w287444 E)).resultant (F.map (w287444 E)).derivative (F.map (w287444 E)).natDegree
    ((F.map (w287444 E)).natDegree - 1) = _
  rw [Polynomial.derivative_map, w115941.natDegree_map, Polynomial.resultant_map_map]

end Model

section w806029
variable {E : w198150} {ι : Type} {w : ι → E.K} {g : ℕ} (M : v827334 g w)

attribute [local instance] v827334.w837835 v827334.w879680

theorem w523667 (z : gen w) (hz : IsIntegral (w978860 M.w294808) (z : E.K)) :
    ∃ c : Fin M.minimal.natDegree → MvPolynomial (Fin M.dim) ℚ,
      aeval M.w294808 (map (algebraMap ℤ ℚ) M.w739387) * z = ∑ j, aeval M.w294808 (c j) * M.w045246 ^ (j : ℕ) := by
  have h : map (algebraMap ℤ ℚ) M.w739387 • z ∈ Subalgebra.toSubmodule M.order :=
    M.w547734 (M.w572885 hz)
  rw [M.w550569] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  have hd := M.v125588
  refine ⟨fun j => c (Fin.cast hd.symm j), ?_⟩
  have hc' := congrArg (fun v : gen w => (v : E.K)) hc
  simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, M.v815315,
    PowerBasis.coe_basis, M.v137130, IntermediateField.coe_pow, M.w815931] at hc'
  rw [← hc']
  exact Fintype.sum_equiv (finCongr hd) _ _ fun j => rfl

end w806029

section w238929
variable {σ : Type}

theorem w880652 {K : Type} [Field K] [CharZero K] (u : σ → K) (p : MvPolynomial σ ℚ) : aeval u p ∈ gen u :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)

theorem w923022 {K : Type} [Field K] [CharZero K] (u : σ → K) {d : MvPolynomial σ ℤ}
    {c : MvPolynomial σ ℚ} {N : ℕ} (h : map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c) :
    aeval u d = N * aeval u c := by
  rw [← aeval_map_algebraMap ℚ, h, map_mul, map_natCast]

theorem w931181 {g m : ℕ} (D : Fin m → MvPolynomial σ ℤ) (hD : ∀ j, v992012 g (D j))
    (hm : m ≤ g) : w596923 g (∑ j, Polynomial.C (D j) * Polynomial.X ^ (j : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega), fun k => ?_⟩
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'.symm))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    exact hD _
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h' => hk (by rw [h']; exact b.2)]
    exact w231464 g

theorem w885075 {g g' : ℕ} (W : Polynomial (MvPolynomial σ ℤ)) (n : ℕ) (hW : w596923 g W)
    (hn : ∀ k ≤ W.natDegree, n ^ k ≤ 2 ^ g') : w596923 (g + g') (W.scaleRoots (C (n : ℤ))) := by
  refine ⟨(Polynomial.natDegree_scaleRoots W _).le.trans (hW.1.trans (Nat.le_add_right g g')), fun k => ?_⟩
  rw [Polynomial.coeff_scaleRoots, ← map_pow]
  exact w248387 (hW.2 k) (w191211 _ (by rw [← Nat.cast_pow, Int.natAbs_natCast]; exact hn _ (Nat.sub_le _ _)))

end w238929

end w439130.w611278.w960669.w795571.v612257.w741474
