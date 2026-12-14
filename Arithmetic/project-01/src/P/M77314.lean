import P.M07877
import P.M17593

namespace E291425
open MvPolynomial NumberField Height Filter
noncomputable section

structure v623521 (U : Ultrafilter ℕ) (Φ : Type) [Field Φ] [Algebra w687479 Φ] where
  val : ℕ → Φ → w687479
  add : ∀ a b, ∀ᶠ n in U, val n (a + b) = val n a + val n b
  mul : ∀ a b, ∀ᶠ n in U, val n (a * b) = val n a * val n b
  const : ∀ c, ∀ᶠ n in U, val n (algebraMap w687479 Φ c) = c
  field : ∀ G : Finset Φ, ∃ K : Subfield w687479, NumberField K ∧ ∀ u ∈ G, ∀ᶠ n in U, val n u ∈ K

open Classical in
def v105279 (K : Subfield w687479) (c : w687479) : K := if h : c ∈ K then ⟨c, h⟩ else 0

theorem w792752 {K : Subfield w687479} {c : w687479} (h : c ∈ K) : (v105279 K c : w687479) = c := by simp [v105279, h]
@[simp] theorem w240911 {K : Subfield w687479} (c : K) : v105279 K c = c := by simp [v105279]
theorem w214666 (s : Finset w687479) : ∃ K : Subfield w687479, NumberField K ∧ ∀ c ∈ s, c ∈ K := by
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  have h : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set w687479)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨(IntermediateField.adjoin ℚ (s : Set w687479)).toSubfield, { to_finiteDimensional := h },
    fun c hc => IntermediateField.subset_adjoin ℚ (s : Set w687479) hc⟩
theorem w567120 (K K' : Subfield w687479) [NumberField K] [NumberField K'] : NumberField ↥(K ⊔ K') := by
  let E : IntermediateField ℚ w687479 := K.toIntermediateField fun q => SubfieldClass.ratCast_mem K q
  let E' : IntermediateField ℚ w687479 := K'.toIntermediateField fun q => SubfieldClass.ratCast_mem K' q
  have h1 : FiniteDimensional ℚ E := NumberField.to_finiteDimensional (K := K)
  have h2 : FiniteDimensional ℚ E' := NumberField.to_finiteDimensional (K := K')
  have h : FiniteDimensional ℚ ↥(E ⊔ E') := IntermediateField.finiteDimensional_sup E E'
  have e : (E ⊔ E').toSubfield = K ⊔ K' := IntermediateField.sup_toSubfield E E'
  rw [← e]
  exact { to_finiteDimensional := h }
theorem v768555 {σ : Type} (K : Subfield w687479) (A : MvPolynomial σ w687479) (h : ∀ α, A.coeff α ∈ K) :
    ∃ A' : MvPolynomial σ K, map K.subtype A' = A ∧ ∀ m, A.IsHomogeneous m → A'.IsHomogeneous m := by
  obtain ⟨A', hA'⟩ : ∃ A' : MvPolynomial σ K, map K.subtype A' = A := by
    refine ⟨∑ α ∈ A.support, monomial α (v105279 K (A.coeff α)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [A.as_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, Subfield.coe_subtype, w792752 (h α)]
  refine ⟨A', hA', fun m hm d hd => hm ?_⟩
  rw [← hA', coeff_map]
  exact (map_ne_zero K.subtype).2 hd

abbrev w650785 (U : Ultrafilter ℕ) : Type := Germ (U : Filter ℕ) w687479

instance w730749 (U : Ultrafilter ℕ) : Algebra w687479 (w650785 U) where
  algebraMap := (Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ w687479)
  commutes' _ _ := mul_comm _ _
  smul_def' _ x := Germ.inductionOn x fun _ => rfl

theorem w256977 (U : Ultrafilter ℕ) {ι : Type} (w : ℕ → ι → w687479) (A : MvPolynomial ι w687479) :
    aeval (fun i => ((fun n => w n i : ℕ → w687479) : w650785 U)) A = ((fun n => eval (w n) A : ℕ → w687479) : w650785 U) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]; rfl

theorem w592086 {ι : Type} {A : MvPolynomial ι w687479} {m : ℕ} (h : A.IsHomogeneous m) (c : w687479)
    (y : ι → w687479) : eval (fun i => c * y i) A = c ^ m * eval y A := w399216 h c y

theorem w903254 {L κ : Type} [Field L] [Algebra w687479 L] {F : IntermediateField w687479 L} (y : κ → F)
    (h : F ≤ IntermediateField.adjoin w687479 (Set.range fun i => (y i : L))) :
    IntermediateField.adjoin w687479 (Set.range y) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  have e := IntermediateField.adjoin_map w687479 (Set.range y) F.val
  rw [← Set.range_comp] at e
  obtain ⟨v, w573381, e2⟩ := (e.ge (h u.2) : (u : L) ∈ (IntermediateField.adjoin w687479 (Set.range y)).map F.val)
  exact (Subtype.ext e2 : v = u) ▸ w573381

namespace v623521
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra w687479 Φ] (σ : v623521 U Φ)

theorem v511997 : ∀ᶠ n in U, σ.val n 1 = 1 := by simpa using σ.const 1
theorem v767216 : ∀ᶠ n in U, σ.val n 0 = 0 := by simpa using σ.const 0

def v319733 : Φ →ₐ[w687479] w650785 U where
  toFun u := ((fun n => σ.val n u : ℕ → w687479) : w650785 U)
  map_one' := Germ.coe_eq.2 σ.v511997
  map_mul' a b := Germ.coe_eq.2 (σ.mul a b)
  map_zero' := Germ.coe_eq.2 σ.v767216
  map_add' a b := Germ.coe_eq.2 (σ.add a b)
  commutes' c := Germ.coe_eq.2 (σ.const c)

theorem v286949 (a : Φ) : ∀ᶠ n in U, σ.val n (-a) = -σ.val n a := Germ.coe_eq.1 (map_neg σ.v319733 a)
theorem v122144 (a : Φ) : ∀ᶠ n in U, σ.val n a⁻¹ = (σ.val n a)⁻¹ := Germ.coe_eq.1 (map_inv₀ σ.v319733 a)
theorem v855644 (a : Φ) (i : ℕ) : ∀ᶠ n in U, σ.val n (a ^ i) = σ.val n a ^ i :=
  Germ.coe_eq.1 (map_pow σ.v319733 a i)
theorem v082918 {ι : Type} (s : Finset ι) (a : ι → Φ) :
    ∀ᶠ n in U, σ.val n (∑ i ∈ s, a i) = ∑ i ∈ s, σ.val n (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using σ.v767216
  | insert i s hi ih =>
    filter_upwards [ih, σ.add (a i) (∑ i ∈ s, a i)] with n h1 h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h2, h1]
theorem w885394 (t : Φ) (p : Polynomial w687479) :
    ∀ᶠ n in U, σ.val n (Polynomial.aeval t p) = p.eval (σ.val n t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, σ.add (Polynomial.aeval t p) (Polynomial.aeval t q)] with n h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.eval_add]
  | monomial i c =>
    filter_upwards [σ.mul (algebraMap w687479 Φ c) (t ^ i), σ.const c, σ.v855644 t i] with n h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.eval_monomial]

def v763995 (K : Subfield w687479) : Subfield Φ where
  carrier := {u | ∀ᶠ n in U, σ.val n u ∈ K}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.mul a b] with n h1 h2 h3 using h3 ▸ mul_mem h1 h2
  one_mem' := σ.v511997.mono fun n h => h ▸ one_mem K
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.add a b] with n h1 h2 h3 using h3 ▸ add_mem h1 h2
  zero_mem' := σ.v767216.mono fun n h => h ▸ zero_mem K
  neg_mem' {a} ha := by
    filter_upwards [ha, σ.v286949 a] with n h1 h2 using h2 ▸ neg_mem h1
  inv_mem' a ha := by
    filter_upwards [ha, σ.v122144 a] with n h1 h2 using h2 ▸ inv_mem h1

def w156992 (K : Subfield w687479) (n : ℕ) (u : Φ) : K := v105279 K (σ.val n u)

def w231021 {ι : Type} (y : ι → Φ) (z : ℕ → ι → w687479) : Prop :=
  ∀ᶠ n in U, ∃ c : w687479, c ≠ 0 ∧ ∀ i, z n i = c * σ.val n (y i)

theorem w006332 {K : Subfield w687479} {c : w687479} : algebraMap w687479 Φ c ∈ σ.v763995 K ↔ c ∈ K := by
  refine ⟨fun h => ?_, fun h => (σ.const c).mono fun n e => by rw [e]; exact h⟩
  obtain ⟨n, h1, h2⟩ := (Eventually.and h (σ.const c)).exists
  exact h2 ▸ h1
theorem v422543 {u : Φ} (hu : u ≠ 0) : ∀ᶠ n in U, σ.val n u ≠ 0 :=
  Ultrafilter.eventually_not.2 fun h => (map_ne_zero σ.v319733).2 hu (Germ.coe_eq.2 h)
theorem w921950 {ι : Type} (y : ι → Φ) (A : MvPolynomial ι w687479) :
    ∀ᶠ n in U, σ.val n (aeval y A) = eval (fun i => σ.val n (y i)) A :=
  Germ.coe_eq.1 ((comp_aeval_apply y σ.v319733 A).trans (w256977 U (fun n i => σ.val n (y i)) A))
theorem v064536 {ι : Type} [Finite ι] (y : ι → Φ) :
    ∀ᶠ n in U, ∀ A : MvPolynomial ι w687479, aeval y A = 0 → eval (fun i => σ.val n (y i)) A = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval y : MvPolynomial ι w687479 →ₐ[w687479] Φ))
  filter_upwards [(eventually_all_finset s).2 fun A _ => σ.w921950 y A, σ.v767216] with n h1 h2 A hA
  refine (Submodule.span_le (p := RingHom.ker (eval fun i => σ.val n (y i)))).2 (fun B hB => ?_) (hs.ge hA)
  have h3 : aeval y B = 0 := hs.le (Submodule.subset_span hB)
  have h4 := h1 B hB
  rw [h3, h2] at h4
  exact h4.symm
theorem w915856 {K : Subfield w687479} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.v763995 K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.w156992 K n (aeval y (map K.subtype A)) = eval (fun i => σ.w156992 K n (y i)) A := by
  have key : ∀ᶠ n in U, eval (fun i => σ.val n (y i)) (map K.subtype A) =
      K.subtype (eval (fun i => σ.w156992 K n (y i)) A) := by
    induction A using MvPolynomial.induction_on with
    | C c => exact Eventually.of_forall fun n => by simp
    | add p q hp hq =>
      filter_upwards [hp, hq] with n h1 h2
      simp only [map_add, h1, h2]
    | mul_X p i hp =>
      filter_upwards [hp, hy i] with n h1 h2
      simp only [map_mul, h1, map_X, eval_X]
      rw [Subfield.coe_subtype, w156992, w792752 h2]
  filter_upwards [key, σ.w921950 y (map K.subtype A)] with n h1 h2
  rw [w156992, h2, h1]
  exact w240911 _
theorem w161107 {K : Subfield w687479} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.v763995 K) (A : MvPolynomial ι ℤ) :
    ∀ᶠ n in U, σ.w156992 K n (aeval y A) = aeval (fun i => σ.w156992 K n (y i)) A := by
  have h := σ.w915856 y hy (map (algebraMap ℤ K) A)
  rw [MvPolynomial.map_map, RingHom.ext_int (K.subtype.comp (algebraMap ℤ K)) (algebraMap ℤ w687479), aeval_map_algebraMap] at h
  exact h.mono fun n e => by rw [e, eval_map, aeval_def]
theorem w191964 {K : Subfield w687479} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.v763995 K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.w156992 K n (aeval y (map K.subtype A)) = eval (fun i => σ.w156992 K n (y i)) A := σ.w915856 y hy A
theorem w231021.w738919 {σ : v623521 U Φ} {ι : Type} {y : ι → Φ} {z : ℕ → ι → w687479} (h : σ.w231021 y z)
    {A : MvPolynomial ι w687479} {r : ℕ} (hA : A.IsHomogeneous r) : aeval y A = 0 ↔ ∀ᶠ n in U, eval (z n) A = 0 := by
  have key : ∀ᶠ n in U, (eval (z n) A = 0 ↔ σ.val n (aeval y A) = 0) := by
    filter_upwards [h, σ.w921950 y A] with n ⟨c, hc, e⟩ h2
    rw [show z n = fun i => c * σ.val n (y i) from funext e, w592086 hA, h2, mul_eq_zero,
      or_iff_right (pow_ne_zero _ hc)]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at key
    filter_upwards [key, σ.v767216] with n h1 h2 using h1.2 h2
  · by_contra w713276
    obtain ⟨n, h1, h2, h3⟩ := (key.and (h0.and (σ.v422543 w713276))).exists
    exact h3 (h1.1 h2)
theorem w770458 {t : Φ} (ht : Transcendental w687479 t) (K : Subfield w687479) [NumberField K] (hK : t ∈ σ.v763995 K) :
    Tendsto (fun n => logHeight₁ (σ.w156992 K n t)) U atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hfin : {x : K | logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
  have h1 : ∀ c : K, ∀ᶠ n in U, σ.w156992 K n t ≠ c := fun c => by
    have h0 : t + -algebraMap w687479 Φ c ≠ 0 := fun e =>
      ht (by rw [add_neg_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    filter_upwards [hK, σ.v422543 h0, σ.add t (-algebraMap w687479 Φ c), σ.v286949 (algebraMap w687479 Φ c),
      σ.const c] with n a1 a2 a3 w560602 w531508 e
    rw [a3, w560602, w531508, ← e, w156992, w792752 a1, add_neg_cancel] at a2
    exact a2 rfl
  filter_upwards [(eventually_all_finite hfin).2 fun c _ => h1 c] with n hn
  by_contra hlt
  exact hn _ (not_le.1 hlt).le rfl
theorem v050269 [w030724 w687479 Φ] {t : Φ} (ht : Transcendental w687479 t) (u : Φ) : ∃ (c : ℝ) (G : Finset Φ),
    ∀ (K : Subfield w687479) [NumberField K], (∀ g ∈ G, g ∈ σ.v763995 K) →
      ∀ᶠ n in U, logHeight₁ (σ.w156992 K n u) ≤ c * logHeight₁ (σ.w156992 K n t) := by
  classical
  have := w084198 ht
  obtain ⟨g, hg, hgu⟩ : IsAlgebraic (Algebra.adjoin w687479 {t}) u :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite _ u)
  have hex : ∀ i : Fin (g.natDegree + 1), ∃ p : Polynomial w687479, Polynomial.aeval t p = (g.coeff i : Φ) :=
    fun i => (Algebra.adjoin_singleton_eq_range_aeval w687479 t).le (g.coeff i).2
  choose p hp using hex
  have hrel : ∑ i, Polynomial.aeval t (p i) * u ^ (i : ℕ) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at hgu
    rw [← hgu]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; rfl
  have hlast : Polynomial.aeval t (p (Fin.last _)) ≠ 0 := by
    rw [hp]
    exact fun e => Polynomial.leadingCoeff_ne_zero.2 hg (Subtype.ext e)
  generalize g.natDegree = d at p hrel hlast
  refine ⟨∑ i, (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) + 1, insert t (insert u
    ((Finset.univ.biUnion fun i => (p i).coeffs).image (algebraMap w687479 Φ))), fun K _ hG => ?_⟩
  have w858620 := hG t (Finset.mem_insert_self _ _)
  have w494513 := hG u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hex : ∀ i, ∃ q : Polynomial K, q.map K.subtype = p i := fun i => by
    refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_)
    by_cases h0 : (p i).coeff j = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact ⟨⟨_, σ.w006332.1 (hG _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Polynomial.coeff_mem_coeffs h0⟩)))))⟩, rfl⟩
  choose q hq using hex
  have w795580 : ∀ i, (q i).natDegree = (p i).natDegree := fun i => by
    rw [← hq i, Polynomial.natDegree_map]
  choose C hC using fun i => w379817 (q i)
  obtain ⟨C0, w819175⟩ := w994414 (K := K) (n := d)
  filter_upwards [w858620, w494513, eventually_all.2 fun i => σ.w885394 t (p i), σ.v422543 hlast,
    σ.v082918 Finset.univ fun i => Polynomial.aeval t (p i) * u ^ (i : ℕ), σ.v767216,
    eventually_all.2 fun i : Fin (d + 1) => σ.mul (Polynomial.aeval t (p i)) (u ^ (i : ℕ)),
    eventually_all.2 fun i : Fin (d + 1) => σ.v855644 u i,
    (σ.w770458 ht K w858620).eventually_ge_atTop (∑ i, (C i + C (Fin.last d)) + C0)]
    with n a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379
  have w747348 : ∀ i, K.subtype ((q i).eval (σ.w156992 K n t)) = σ.val n (Polynomial.aeval t (p i)) := fun i => by
    rw [a3 i, ← hq i, ← w792752 a1]
    exact (Polynomial.eval_map_apply K.subtype _).symm
  have w583709 : (q (Fin.last d)).eval (σ.w156992 K n t) ≠ 0 := fun e => w560602 (by rw [← w747348, e, map_zero])
  have w462446 := w819175 (fun i => (q i).eval (σ.w156992 K n t)) (σ.w156992 K n u) (fun e => w583709 (congrFun e _))
    (K.subtype.injective (by
      rw [hrel, w142267] at w531508
      rw [map_zero, map_sum, w531508]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, w747348, a7, w955566, Subfield.coe_subtype, w156992, w792752 a2]))
  have w810668 := (w084624 (fun i => (q i).eval (σ.w156992 K n t)) w583709).trans (Finset.sum_le_sum
    (g := fun i => (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) * logHeight₁ (σ.w156992 K n t) +
      (C i + C (Fin.last d))) fun i _ => by
    have c1 := hC i (σ.w156992 K n t)
    have c2 := hC (Fin.last d) (σ.w156992 K n t)
    have w915672 := logHeight₁_mul_le ((q i).eval (σ.w156992 K n t)) ((q (Fin.last d)).eval (σ.w156992 K n t))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at w915672
    rw [w795580] at c1 c2
    linarith)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at w810668
  linarith
end v623521

theorem w921889 {A : w704041 w687479 2} (hA : w042895 A) : w211264 {A} := by
  intro L _ _ y b hb h
  by_contra hlt
  let y' : Fin 2 → IntermediateField.adjoin w687479 (Set.range y) := fun j =>
    ⟨y (b.succAbove j), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
  have htop : IntermediateField.adjoin w687479 (Set.range y') = ⊤ := by
    refine w903254 y' (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
    · rw [hb]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin w687479 (Set.range y')) (IntermediateField.adjoin w687479 (Set.range y)) :=
    ⟨fun u => IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨u, htop.ge trivial⟩ : IntermediateField.adjoin w687479 (Set.range y')))⟩
  have : FaithfulSMul w687479 (IntermediateField.adjoin w687479 (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hind : AlgebraicIndependent w687479 fun j => y (b.succAbove j) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite w687479 y' (by
      rw [Cardinal.mk_fin]
      exact Cardinal.two_le_iff_one_lt.2 (not_le.1 hlt))).1.map' (f := IntermediateField.val _)
      Subtype.val_injective
  let r : Fin 3 → MvPolynomial (Fin 2) w687479 := Fin.insertNth b 1 X
  have hr : ∀ (M : Type) [Field M] [Algebra w687479 M] (x : Fin 3 → M), x b = 1 →
      aeval (fun j => x (b.succAbove j)) (aeval r A) = aeval x A := fun M _ _ x hx => by
    have e : (fun i => aeval (fun j => x (b.succAbove j)) (r i)) = x := funext fun i => by
      rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
      · simp [r, hx]
      · simp [r]
    rw [comp_aeval_apply, e]
  have h0 : aeval r A = 0 := algebraicIndependent_iff.1 hind _ ((hr L y hb).trans (h A rfl))
  refine mul_ne_zero hA.1 (X_ne_zero b) (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro hx
  have h1 := hr w687479 (fun i => (x b)⁻¹ * x i) (inv_mul_cancel₀ hx)
  rw [h0, map_zero] at h1
  exact (mul_eq_zero.1 (h1.trans (w592086 hA.2 _ x)).symm).resolve_left (pow_ne_zero _ (inv_ne_zero hx))

theorem w869131 (U : Ultrafilter ℕ) (K : Subfield w687479) [NumberField K] {ι : Type} (w : ℕ → ι → w687479)
    (hw : ∀ n i, w n i ∈ K) (g : w650785 U)
    (hg : g ∈ IntermediateField.adjoin w687479 (Set.range fun i => ((fun n => w n i : ℕ → w687479) : w650785 U))) :
    ∃ (K' : Subfield w687479) (f : ℕ → w687479), NumberField K' ∧ (f : w650785 U) = g ∧ ∀ n, f n ∈ K' := by
  induction hg using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨K, _, inferInstance, rfl, fun n => hw n i⟩
  | algebraMap c =>
    obtain ⟨K', h1, h2⟩ := w214666 {c}
    exact ⟨K', fun _ => c, h1, rfl, fun _ => h2 c (Finset.mem_singleton_self c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 + f2, w567120 K1 K2, rfl, fun n =>
      add_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩
  | inv x _ hx =>
    obtain ⟨K1, f1, h0, rfl, h1⟩ := hx
    exact ⟨K1, f1⁻¹, h0, rfl, fun n => inv_mem (h1 n)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 * f2, w567120 K1 K2, rfl, fun n =>
      mul_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩

theorem w828406 {N : ℕ} (U : Ultrafilter ℕ) (K : Subfield w687479) [NumberField K] (z : ℕ → Fin (N + 1) → w687479)
    (hK : ∀ n i, z n i ∈ K) (hz : ∀ p : Fin (N + 1) → w687479, ∀ᶠ n in U, ∀ c : w687479, z n ≠ c • p)
    (W : Set (w704041 w687479 N)) (hW : w702894 W) (hd : w211264 W) (h : ∀ᶠ n in U, ∀ A ∈ W, eval (z n) A = 0) :
    ∃ (P : w300491 w687479 N) (σ : v623521 U P.Φ), σ.w231021 P.y z := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ n in U, z n b ≠ 0 := by
    by_contra hcon
    have h1 : ∀ b, ∀ᶠ n in U, z n b = 0 := fun b =>
      (Ultrafilter.eventually_not.2 fun h => hcon ⟨b, h⟩).mono fun n h => not_not.1 h
    obtain ⟨n, h2, h3⟩ := ((eventually_all.2 h1).and (hz 0)).exists
    exact h3 0 (funext fun i => by simpa using h2 i)
  let w : ℕ → Fin (N + 1) → w687479 := fun n i => (z n b)⁻¹ * z n i
  let Y : Fin (N + 1) → w650785 U := fun i => ((fun n => w n i : ℕ → w687479) : w650785 U)
  have hY : Y b = 1 := Germ.coe_eq.2 (hb.mono fun n h => inv_mul_cancel₀ h)
  let Φ := IntermediateField.adjoin w687479 (Set.range Y)
  let y : Fin (N + 1) → Φ := fun i => ⟨Y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin w687479 (Set.range y) = ⊤ := w903254 y le_rfl
  have w592256 : Algebra.trdeg w687479 Φ ≤ 1 := hd (w650785 U) Y b hY fun A hA => by
    obtain ⟨m, hm⟩ := hW A hA
    refine (w256977 U w A).trans (Germ.coe_eq.2 (h.mono fun n hn => ?_))
    exact (w592086 hm _ _).trans (by rw [hn A hA, mul_zero])
  obtain ⟨i0, w802658⟩ : ∃ i, Transcendental w687479 (y i) := by
    by_contra hcon
    have h1 : ∀ i, ∃ c : w687479, ∀ᶠ n in U, w n i = c := fun i => by
      by_contra h2
      exact hcon ⟨i, v941678.2 fun c e => h2 ⟨c, Germ.coe_eq.1 (congrArg Subtype.val e)⟩⟩
    choose p hp using h1
    obtain ⟨n, h2, h3, h4⟩ := ((eventually_all.2 hp).and ((hz p).and hb)).exists
    exact h3 (z n b) (funext fun i => by
      rw [Pi.smul_apply, ← h2 i, smul_eq_mul, mul_inv_cancel_left₀ h4])
  have : w030724 w687479 Φ := w516001 y htop w592256 w802658
  choose K' f hK' hf hfK using fun u : Φ =>
    w869131 U K w (fun n i => mul_mem (inv_mem (hK n b)) (hK n i)) u.1 u.2
  refine ⟨⟨Φ, y, b, Subtype.ext hY, htop⟩, ⟨fun n u => f u n, fun u v => ?_, fun u v => ?_, fun c => ?_,
    fun G => ?_⟩, ?_⟩
  · exact Germ.coe_eq.1 ((hf (u + v)).trans (congrArg₂ (· + ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 ((hf (u * v)).trans (congrArg₂ (· * ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 (hf (algebraMap w687479 Φ c))
  · induction G using Finset.induction_on with
    | empty => exact ⟨K, inferInstance, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    | insert u G _ ih =>
      obtain ⟨K1, _, h1⟩ := ih
      have := hK' u
      refine ⟨K' u ⊔ K1, w567120 _ _, fun v w573381 => ?_⟩
      rcases Finset.mem_insert.1 w573381 with rfl | w573381
      · exact Eventually.of_forall fun n => le_sup_left (a := K' v) (hfK v n)
      · exact (h1 v w573381).mono fun n hn => le_sup_right (b := K1) hn
  · filter_upwards [hb, eventually_all.2 fun i => Germ.coe_eq.1 (hf (y i))] with n h1 h2
    refine ⟨z n b, h1, fun i => ?_⟩
    have h3 : f (y i) n = (z n b)⁻¹ * z n i := h2 i
    show z n i = z n b * f (y i) n
    rw [h3, mul_inv_cancel_left₀ h1]

theorem w141057 {N : ℕ} {U : Ultrafilter ℕ} (f : v838904 w687479 N) {P' P : w300491 w687479 N} (σ' : v623521 U P'.Φ) (σ : v623521 U P.Φ)
    {z' z : ℕ → Fin (N + 1) → w687479} (h' : σ'.w231021 P'.y z') (h : σ.w231021 P.y z)
    (hz : ∀ᶠ n in U, z n = f.v987712 (z' n)) : Nonempty (Over f P' P) := by
  have key : ∀ᶠ n in U, σ'.val n (f.v987712 P'.y P.b) ≠ 0 ∧
      ∀ i, σ.val n (P.y i) * σ'.val n (f.v987712 P'.y P.b) = σ'.val n (f.v987712 P'.y i) := by
    filter_upwards [h', h, hz, σ.v511997, eventually_all.2 fun i => σ'.w921950 P'.y (f.F i)]
      with n ⟨c', hc', e'⟩ ⟨c, hc, e⟩ a1 a2 a3
    have w747348 : ∀ i, c * σ.val n (P.y i) = c' ^ f.d * σ'.val n (f.v987712 P'.y i) := fun i => by
      rw [← e i, a1, show z' n = fun i => c' * σ'.val n (P'.y i) from funext e', v838904.v987712, v838904.v987712, a3 i]
      exact w592086 (f.hom i) c' _
    have w583709 := w747348 P.b
    rw [P.one, a2, mul_one] at w583709
    refine ⟨fun h0 => hc (by rw [w583709, h0, mul_zero]), fun i => mul_left_cancel₀ (pow_ne_zero f.d hc') ?_⟩
    rw [← w747348 i, w583709]
    ring
  have w713276 : f.v987712 P'.y P.b ≠ 0 := fun h0 => by
    rw [h0] at key
    obtain ⟨n, h1, h2⟩ := (key.and σ'.v767216).exists
    exact h1.1 h2
  have hy : ∀ i, σ'.v319733 ((f.v987712 P'.y P.b)⁻¹ * f.v987712 P'.y i) = σ.v319733 (P.y i) := fun i => by
    have h1 : σ.v319733 (P.y i) * σ'.v319733 (f.v987712 P'.y P.b) = σ'.v319733 (f.v987712 P'.y i) :=
      Germ.coe_eq.2 (key.mono fun n hn => hn.2 i)
    rw [map_mul, map_inv₀, ← h1, mul_comm, mul_inv_cancel_right₀ ((map_ne_zero σ'.v319733).2 w713276)]
  have hmem : ∀ u, σ.v319733 u ∈ σ'.v319733.range := fun u => by
    have h1 : IntermediateField.adjoin w687479 (Set.range P.y) ≤ σ'.v319733.fieldRange.comap σ.v319733 :=
      IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, hy i⟩)
    exact h1 (P.gen.ge trivial)
  choose φ hφ using fun u => (AlgHom.mem_range _).1 (hmem u)
  have inj : Function.Injective σ'.v319733 := σ'.v319733.toRingHom.injective
  exact ⟨⟨{ toFun := φ
            map_one' := inj (by rw [hφ, map_one, map_one])
            map_mul' := fun a b => inj (by rw [hφ, map_mul, map_mul, hφ, hφ])
            map_zero' := inj (by rw [hφ, map_zero, map_zero])
            map_add' := fun a b => inj (by rw [hφ, map_add, map_add, hφ, hφ])
            commutes' := fun c => inj (by rw [hφ, AlgHom.commutes, AlgHom.commutes]) },
    (f.v987712 P'.y P.b)⁻¹, fun i => inj ((hφ _).trans (hy i).symm)⟩⟩

end
end E291425
