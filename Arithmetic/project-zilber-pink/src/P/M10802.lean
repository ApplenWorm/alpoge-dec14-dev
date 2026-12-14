module

public import P.M22195
import P.M96899
import P.M78307

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' w070701 : S.A.M.Sub Unit}

private theorem w939353 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ v928440 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.sum_mul,
    Finset.sum_mul]
  exact Finset.sum_bij' (fun p hp => ⟨p, Nat.prime_of_mem_primeFactors hp⟩) (fun ℓ _ => ℓ.1)
    (fun _ hp => Finset.mem_subtype.2 hp) (fun _ hℓ => Finset.mem_subtype.1 hℓ)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => by ring

private theorem w959417 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem w149522 (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem w114229 : 0 ≤ S.w862484 m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem w791010 (hφ : 0 ≤ φ) : S.w862484 m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [w939353]
  exact w959417 fun ℓ => w927660.w904228 ℓ (w149522 hφ ℓ) U U'

theorem w695846 (hφ : 0 ≤ φ) :
    S.w862484 m φ U w070701 ≤ S.w862484 m φ U U' + S.w862484 m φ U' w070701 := by
  simp only [w862484, ← Finset.sum_add_distrib, ← mul_add]
  exact w959417 fun ℓ => w927660.w293169 ℓ (w149522 hφ ℓ) U U' w070701

theorem w350468 (hφ : 0 ≤ φ) (h : S.A.v968609 U) (h' : S.A.v968609 U') : S.w862484 m φ (U ⊔ U') w070701 ≤
    S.w862484 m φ U w070701 + S.w862484 m φ U' w070701 + ∑ ℓ ∈ v928440 m, Real.log ℓ * S.A.w640768 ℓ U U' := by
  simp only [w862484, ← Finset.sum_add_distrib, ← mul_add]
  exact w959417 fun ℓ => w927660.w102578 ℓ S.d (w149522 hφ ℓ) h h' w070701

theorem w136057 (hφ : 0 ≤ φ) (h : S.A.v968609 U) (h' : S.A.v968609 U') : S.w862484 m φ w070701 (U ⊓ U') ≤
    S.w862484 m φ w070701 U + S.w862484 m φ w070701 U' + ∑ ℓ ∈ v928440 m, Real.log ℓ * S.A.w640768 ℓ U U' := by
  simp only [w862484, ← Finset.sum_add_distrib, ← mul_add]
  exact w959417 fun ℓ => w927660.w003474 ℓ S.d (w149522 hφ ℓ) h h' w070701

theorem w395296 (hφ : 0 ≤ φ) (h : S.A.v968609 U) (h' : S.A.v968609 U') :
    Real.log m * φ * rel U U' - S.w862484 m φ U U' ≤
      ∑ ℓ ∈ v928440 m, Real.log ℓ * S.A.w640768 ℓ U U' := by
  rw [w939353, w862484, sub_le_iff_le_add, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  exact w959417 fun ℓ =>
    (w927660.w534037 ℓ S.d (w149522 hφ ℓ) h h').trans_eq (add_comm _ _)

theorem w637449 (h : S.A.v968609 U) (h' : S.A.v968609 U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.w640768 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ U U' :=
  (w927660.w249673 S.d h h').sum_le_tsum s fun _ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem w483195 (h : S.A.v968609 U) (h' : S.A.v968609 U') {ι : Type} [Fintype ι]
    {m : ι → ℕ} {φ : ι → ℝ} (hφ : ∀ f, 0 ≤ φ f)
    (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.w862484 (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ U U' := by
  classical
  have w821279 : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => v928440 (m f) :=
    fun f _ f' _ ne => Finset.disjoint_left.2 fun _ hf hf' => Finset.disjoint_left.1
      (hm ne).disjoint_primeFactors (Finset.mem_subtype.1 hf) (Finset.mem_subtype.1 hf')
  refine (Finset.sum_le_sum fun f _ => w395296 (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion w821279]
  exact w637449 h h' _

end Index

private theorem w627796 : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.w681733.mono fun _ h => by nlinarith [h.1, h.2]

private theorem w462213 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i :=
  mul_nonneg hg (Nat.cast_nonneg _)

private theorem w741775 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' ((le.and (w627796 (S := S))).mono fun _ hi =>
    div_le_div_of_nonneg_right hi.1 hi.2.le)

private theorem w880375 (hu : (v921748.fin u).v364617 R) (g : ℝ) (T T' : S.w599178) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i))
      (R.U : Filter ℕ) (𝓝 ((v921748.fin u).depth R * g * rel (S.v500975 T) (S.v500975 T'))) := by
  refine ((hu.w019688.mul_const g).mul (S.w664113.w670453 T T')).congr' ?_
  filter_upwards [w627796 (S := S)] with i hi
  have : (S.lam i : ℝ) ≠ 0 := fun e => by simp [e] at hi
  have : R.J i ≠ 0 := fun e => by simp [e] at hi
  simp only [v921748.u]
  field_simp

theorem w666804 (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (T T' : S.w599178) : Tendsto
    (fun i => S.w862484 (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.v725453 u g T T')) := by
  set b := (v921748.fin u).depth R * g * rel (S.v500975 T) (S.v500975 T')
  refine w329950 R.U (C := |b| + 1) ?_
  filter_upwards [w627796 (S := S), (w880375 hu g T T').eventually (gt_mem_nhds
    (show b < |b| + 1 by linarith [le_abs_self b]))] with i hi hb
  rw [abs_of_nonneg (div_nonneg w114229 hi.le)]
  exact (div_le_div_of_nonneg_right (w791010 (w462213 hg i)) hi.le).trans hb.le

theorem w417895 (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (T T' : S.w599178) :
    S.v725453 u g T T' ≤ (v921748.fin u).depth R * g * rel (S.v500975 T) (S.v500975 T') :=
  w741775 (w666804 hu hg T T') (w880375 hu g T T')
    (.of_forall fun i => w791010 (w462213 hg i))

theorem w770105 (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (T T' T'' : S.w599178) :
    S.v725453 u g T T'' ≤ S.v725453 u g T T' + S.v725453 u g T' T'' :=
  w741775 (w666804 hu hg T T'') (by
    simpa only [add_div] using (w666804 hu hg T T').add (w666804 hu hg T' T''))
    (.of_forall fun i => w695846 (w462213 hg i))

theorem w698972 (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) {V V' : S.w599178} (e : S.v500975 T = S.v500975 V)
    (e' : S.v500975 T' = S.v500975 V') : S.v725453 u g T T' = S.v725453 u g V V' := by
  have zero : ∀ {W W'}, S.v500975 W = S.v500975 W' → S.v725453 u g W W' = 0 := fun e =>
    le_antisymm ((w417895 hu hg _ _).trans_eq (by simp [e, rel])) <| ge_of_tendsto
      (w666804 hu hg _ _) ((w627796 (S := S)).mono fun _ hi => div_nonneg w114229 hi.le)
  have := w770105 hu hg T V T'; have := w770105 hu hg V V' T'
  have := w770105 hu hg V T V'; have := w770105 hu hg T T' V'
  linarith [zero e, zero e', zero e.symm, zero e'.symm]

theorem w193074.w180379 (h : S.w193074 T) (h' : S.w193074 T') (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (V : S.w599178) :
    S.v725453 u g (T ⊔ T') V ≤ S.v725453 u g T V + S.v725453 u g T' V + S.v759745 T T' :=
  w741775 (w666804 hu hg (T ⊔ T') V) (by simpa only [add_div] using
    ((w666804 hu hg T V).add (w666804 hu hg T' V)).add (h.w119779 h'))
    (.of_forall fun i => (w350468 (w462213 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (w637449 (h.word i) (h'.word i) _)))

theorem w193074.w475666 (h : S.w193074 T) (h' : S.w193074 T') (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (V : S.w599178) :
    S.v725453 u g V (T ⊓ T') ≤ S.v725453 u g V T + S.v725453 u g V T' + S.v759745 T T' :=
  w741775 (w666804 hu hg V (T ⊓ T')) (by simpa only [add_div] using
    ((w666804 hu hg V T).add (w666804 hu hg V T')).add (h.w119779 h'))
    (.of_forall fun i => (w136057 (w462213 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (w637449 (h.word i) (h'.word i) _)))

theorem w193074.w314708 (h : S.w193074 T) (h' : S.w193074 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ}
    {g : ι → ℝ} (hu : ∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f'))) :
    ∑ f, ((v921748.fin (u f)).depth R * g f * rel (S.v500975 T) (S.v500975 T') - S.v725453 (u f) (g f) T T') ≤
      S.v759745 T T' := by
  have w073250 : ∀ᶠ i in (R.U : Filter ℕ), ∀ f f', f ≠ f' → Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => by
      by_cases e : f = f'
      · exact .of_forall fun _ ne => absurd e ne
      · exact (hd e : ∀ᶠ i in (R.U : Filter ℕ), _).mono fun _ hi _ => hi
  exact w741775 (S := S) (by
      simpa only [Finset.sum_div, sub_div] using tendsto_finsetSum _ fun f _ =>
        (w880375 (hu f).1 (g f) T T').sub (w666804 (hu f).1 (hu f).2 T T'))
    (h.w119779 h') (w073250.mono fun i hi => w483195 (h.word i) (h'.word i)
      (fun f => w462213 (hu f).2 i) fun _ _ ne => hi _ _ ne)

end v232698
end w357961.w075803
