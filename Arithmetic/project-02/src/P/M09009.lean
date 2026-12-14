import P.M60493
import P.M59163
import P.M97288
import P.M64094
import P.M17095

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w896256

open w439130.w705092.w151119 w439130.w705092.w151119.w438592.v100749.w148073

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

def w974980 (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {y | ∃ (n : ℕ) (H : w042895 K), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H}
  mul_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', w837062, hb⟩
    refine ⟨n + m, H * H', hH.mul w837062, ?_⟩
    rw [map_mul, ← ha, ← hb]; ring
  one_mem' := ⟨0, 1, isHomogeneous_one _ _, by simp⟩
  add_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', w837062, hb⟩
    refine ⟨n + m, H * MvPolynomial.X 0 ^ m + H' * MvPolynomial.X 0 ^ n, ?_, ?_⟩
    · exact (hH.mul (isHomogeneous_X_pow _ _)).add (by
        simpa [add_comm] using w837062.mul (isHomogeneous_X_pow 0 n))
    · simp only [map_add, map_mul, map_pow, aeval_X, ← ha, ← hb]; ring
  zero_mem' := ⟨0, 0, isHomogeneous_zero _ _ _, by simp⟩
  algebraMap_mem' c := ⟨0, C c, isHomogeneous_C _ c, by simp⟩

def w536758 (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {q | ∃ N : ℕ, q * X 0 ^ N ∈ (aeval X : w042895 K →ₐ[K] K⸨X⸩).range}
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, show a * b * (X 0 ^ n * X 0 ^ m) = (a * X 0 ^ n) * (b * X 0 ^ m) by ring]
    exact Subalgebra.mul_mem _ ha hb
  one_mem' := ⟨0, by simpa using Subalgebra.one_mem _⟩
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    have hX : X 0 ∈ (aeval X : w042895 K →ₐ[K] K⸨X⸩).range := ⟨MvPolynomial.X 0, aeval_X _ _⟩
    refine ⟨n + m, ?_⟩
    rw [show (a + b) * X 0 ^ (n + m) = (a * X 0 ^ n) * X 0 ^ m + (b * X 0 ^ m) * X 0 ^ n by ring]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha (Subalgebra.pow_mem _ hX _))
      (Subalgebra.mul_mem _ hb (Subalgebra.pow_mem _ hX _))
  zero_mem' := ⟨0, by simpa using Subalgebra.zero_mem _⟩
  algebraMap_mem' c := ⟨0, by simpa using Subalgebra.algebraMap_mem _ c⟩

def w969847 (X : Fin 3 → K⸨X⸩) (E : ℕ → w042895 K) (n : ℕ) : K⸨X⸩ :=
  HahnSeries.single (-(n + 1 : ℕ) : ℤ) 1 * aeval X (E n)

def w923696 (δ : ℕ) (X : Fin 3 → K⸨X⸩) (ι : Fin (w236986 δ)) : K⸨X⸩ :=
  HahnSeries.single (-((w140197 δ ι).1.2 : ℤ)) 1 * X 2 ^ (w140197 δ ι).1.1

def w570777 (X : Fin 3 → K⸨X⸩) (E : ℕ → w042895 K) : Submodule K K⸨X⸩ :=
  Subalgebra.toSubmodule (aeval X : w042895 K →ₐ[K] K⸨X⸩).range ⊔ Subalgebra.toSubmodule (w974980 X) ⊔
    Submodule.span K (Set.range (w969847 X E))

variable {δ : ℕ} {G : w042895 K} {X : Fin 3 → K⸨X⸩} {E : ℕ → w042895 K}

lemma w116183 (hP : w747219 δ G X) (j : ℕ) :
    HahnSeries.single (-(j : ℤ)) (1 : K) * X 0 ^ j = 1 := by
  rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp

lemma w973032 (hB : w226772) (hP : w747219 δ G X) {f : K⸨X⸩} (hf : f ∈ v110816 X) :
    (∃ (n : ℕ) (H : w042895 K), H.IsHomogeneous n ∧ f * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : w042895 K), H.IsHomogeneous n ∧ f * X 2 ^ n = aeval X H := by
  obtain ⟨hG, -, -, w966046, hX1, ρ, hρ⟩ := hP
  rw [((hB δ K G hG).2 _ _ _ hρ).1 f] at hf
  refine (w171993.v063466 (by simp [w966046]) (by simp [hX1]) ?_ f).mp hf
  simpa using (hρ.2.1 2).1

lemma w959035 (hB : w226772) (hP : w747219 δ G X) : v110816 X ≤ w974980 X :=
  fun _ hf => (w973032 hB hP hf).1

lemma w173237 : (aeval X : w042895 K →ₐ[K] K⸨X⸩).range ≤ w536758 X :=
  fun q hq => ⟨0, by simpa using hq⟩

lemma w401815 : w974980 X ≤ w536758 X := by
  rintro q ⟨n, H, -, h⟩
  exact ⟨n, H, h.symm⟩

private lemma w752861 (c : K) : algebraMap K K⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma w059388 {x : K⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : K))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma w263079 {x : K⸨X⸩} {a : ℤ} (h : ∀ i < a, x.coeff i = 0) :
    (a : WithTop ℤ) ≤ x.orderTop := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  exact HahnSeries.coeff_orderTop_ne hg.symm (h g (by rw [← hg] at hlt; exact_mod_cast hlt))

private lemma w373180 (hP : w747219 δ G X) : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨-, -, -, w966046, hX1, ρ, hρ⟩ := hP
  intro i
  apply w263079
  intro m hm
  fin_cases i
  · simp [w966046, HahnSeries.coeff_single, show m ≠ 1 by omega]
  · simp [hX1, HahnSeries.coeff_one, show m ≠ 0 by omega]
  · exact (hρ.2.1 2).2 m hm

private lemma w709771 (hP : w747219 δ G X) (F : w042895 K) :
    ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, w752861]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (w373180 hP i)

lemma w793649 (hP : w747219 δ G X) (F : w042895 K) {m : ℤ} (hm : m < 0) : (aeval X F).coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hm) (w709771 hP F))

lemma w360884 (hP : w747219 δ G X) (hE : w619216 δ X E) (n : ℕ) {i : ℤ} (hi : i ≤ n) :
    (aeval X (E n)).coeff i = if i = 0 then 1 else 0 := by
  obtain ⟨-, ⟨u, ⟨U, rfl⟩, hu⟩, -, -⟩ := hE n
  have h2 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * aeval X U).orderTop := by
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
      obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
      apply w263079
      intro m hm
      rcases lt_or_eq_of_le (show m ≤ 0 by omega) with h | h
      · exact (hρ.2.1 2).2 m h
      · subst h; simpa using (hρ.2.1 2).1
    have := add_le_add (w059388 h1 (n + 1)) (w709771 hP U)
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz : (X 2 ^ (n + 1) * aeval X U).coeff i = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by push_cast; exact_mod_cast (by omega : i < n + 1)) h2)
  have := congrArg (fun x : K⸨X⸩ => x.coeff i) hu
  simp only [HahnSeries.coeff_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [hz, sub_eq_zero] at this
  rw [← this, HahnSeries.coeff_one]
  split_ifs <;> rfl

lemma w183344 (hP : w747219 δ G X) (ι : Fin (w236986 δ)) : w923696 δ X ι ∈ w536758 X := by
  refine ⟨(w140197 δ ι).1.2, MvPolynomial.X 2 ^ (w140197 δ ι).1.1, ?_⟩
  rw [w923696, mul_comm (HahnSeries.single _ _), mul_assoc, w116183 hP, mul_one]
  simp

lemma w864865 (hP : w747219 δ G X) (n : ℕ) :
    w969847 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [w969847, mul_comm (HahnSeries.single _ _), mul_assoc, w116183 hP, mul_one]

lemma w964703 (hP : w747219 δ G X) : w570777 X E ≤ Subalgebra.toSubmodule (w536758 X) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · exact fun q hq => w173237 hq
  · exact fun q hq => w401815 hq
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, E n, (w864865 hP n).symm⟩

lemma w332942 (hP : w747219 δ G X) (hE : w619216 δ X E) {q : K⸨X⸩} (hq : q ∈ w536758 X)
    {N : ℕ} (hz : q * X 2 ^ N ∈ (aeval X : w042895 K →ₐ[K] K⸨X⸩).range) :
    q ∈ Subalgebra.toSubmodule (aeval X : w042895 K →ₐ[K] K⸨X⸩).range ⊔
      Submodule.span K (Set.range (w969847 X E)) := by
  obtain ⟨w314287, w190203⟩ := hq
  set S := (aeval X : w042895 K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have w595495 : ∀ k : ℕ, X 0 ^ k = HahnSeries.single (k : ℤ) 1 := fun k => by
    rw [hP.2.2.2.1, HahnSeries.single_pow, one_pow]; simp
  set L := max w314287 N
  set v := q - ∑ n ∈ Finset.range w314287, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * w969847 X E n with w826706
  have hz2 : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · subst h; simpa using (hρ.2.1 2).1
  have hqc : ∀ m : ℤ, m < -(w314287 : ℤ) → q.coeff m = 0 := by
    intro m hm
    obtain ⟨F, hF⟩ := w190203
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hF
    have h := w793649 hP F (m := m + w314287) (by omega)
    rw [hF, w595495, HahnSeries.coeff_mul_single_add, mul_one] at h
    exact h
  have hpc : ∀ (n : ℕ) (m : ℤ), m < 0 → (w969847 X E n).coeff m = if m = -(n + 1 : ℕ) then 1 else 0 := by
    intro n m hm
    rw [w969847, HahnSeries.coeff_single_mul, one_mul, w360884 hP hE n (by push_cast; omega)]
    push_cast
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have w573381 : v ∈ S := by
    obtain ⟨-, hu, hw, ht⟩ := hE L
    refine w022673.w287316 hP.2.2.2.1 hP.2.2.2.2.1 hz2 (N := w314287) (M := L + 1)
      (by omega) (AlgHom.mem_range_self _ _) hu hw ht ?_ ?_ ?_
    · intro m hm
      rw [w826706, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      simp only [w752861, HahnSeries.coeff_single_mul, sub_zero, hpc _ m hm, mul_ite, mul_one,
        mul_zero]
      by_cases hmN : -(w314287 : ℤ) ≤ m
      · rw [Finset.sum_eq_single_of_mem (-m - 1).toNat (by simp; omega)]
        · rw [if_pos (by omega), show (-(((-m - 1).toNat + 1 : ℕ) : ℤ)) = m by omega, sub_self]
        · intro b _ hb
          rw [if_neg (by omega)]
      · rw [hqc m (by omega), Finset.sum_eq_zero (fun b hb => by
          rw [if_neg (by simp at hb; omega)]), sub_zero]
    · rw [w826706, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ w190203 (Subalgebra.sum_mem _ fun n hn => ?_)
      have hn' : n + 1 ≤ w314287 := by simp at hn; omega
      rw [mul_assoc, show X 0 ^ w314287 = X 0 ^ (n + 1) * X 0 ^ (w314287 - (n + 1)) by
        rw [← pow_add]; congr 1; omega, ← mul_assoc (w969847 X E n), w864865 hP]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) (Subalgebra.pow_mem _ (hX 0) _))
    · rw [w826706, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun n hn => ?_)
      · rw [show X 2 ^ (L + 1) = X 2 ^ N * X 2 ^ (L + 1 - N) by
          rw [← pow_add]; congr 1; omega, ← mul_assoc]
        exact Subalgebra.mul_mem _ hz (Subalgebra.pow_mem _ (hX 2) _)
      · have w607361 : n ≤ L := by simp at hn; omega
        obtain ⟨-, -, ⟨w, w945463, hw⟩, -⟩ := hE n
        have w683248 : w969847 X    E n * X 2 ^ (n + 1) = w := by
          rw [w969847, mul_assoc,   mul_comm (aeval X (E n)), hw, ← mul_assoc,
            w116183 hP,             one_mul]
        rw [mul_assoc, show X 2     ^ (L + 1) = X 2 ^ (n + 1) * X 2 ^ (L - n) by
          rw [← pow_add]; congr     1; omega, ← mul_assoc (w969847 X E n), w683248]
        exact Subalgebra.mul_mem    _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.mul_mem _     w945463 (Subalgebra.pow_mem _ (hX 2) _))
  have hqv : q = v + ∑ n ∈ Finset.range w314287, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * w969847 X E n := by
    rw [w826706]; ring
  rw [hqv]
  refine Submodule.add_mem _ (Submodule.mem_sup_left w573381) (Submodule.mem_sup_right ?_)
  exact Submodule.sum_mem _ fun n _ => by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

lemma w899566 (hB : w226772) (hP : w747219 δ G X) {f : K⸨X⸩} (hf : f ∈ v110816 X)
    {q : K⸨X⸩} (hq : q ∈ w536758 X) : f * q ∈ w536758 X :=
  Subalgebra.mul_mem _ (w401815 (w959035 hB hP hf)) hq

lemma w218007 (hP : w747219 δ G X) (hE : w619216 δ X E) (n : ℕ) :
    w969847 X E n * X 2 ^ (n + 1) ∈ (aeval X : w042895 K →ₐ[K] K⸨X⸩).range := by
  obtain ⟨-, -, ⟨w, w945463, hw⟩, -⟩ := hE n
  rw [w969847, mul_assoc, mul_comm (aeval X (E n)), hw, ← mul_assoc, w116183 hP, one_mul]
  exact w945463

lemma w225709 (hB : w226772) (hP : w747219 δ G X) (hE : w619216 δ X E)
    {f : K⸨X⸩} (hf : f ∈ v110816 X) {q : K⸨X⸩} (hq : q ∈ w570777 X E) : f * q ∈ w570777 X E := by
  obtain ⟨-, w534867, w134706, -, hfz⟩ := w973032 hB hP hf
  have key : ∀ x ∈ w536758 X, ∀ M : ℕ, x * X 2 ^ M ∈ (aeval X : w042895 K →ₐ[K] K⸨X⸩).range →
      f * x ∈ w570777 X E := by
    intro x hx M w755455
    have h := w332942 hP hE (w899566 hB hP hf hx) (N := w534867 + M) (by
      rw [pow_add, show f * x * (X 2 ^ w534867 * X 2 ^ M) = (f * X 2 ^ w534867) * (x * X 2 ^ M) by ring, hfz]
      exact Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) w755455)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    rw [← hab]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ha)) (Submodule.mem_sup_right hb)
  suffices h : w570777 X E ≤ (w570777 X E).comap (LinearMap.mulLeft K f) from h hq
  refine sup_le (sup_le ?_ ?_) ?_
  · intro a ha
    exact key a (w173237 ha) 0 (by simpa using ha)
  · intro b hb
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Subalgebra.mul_mem _ (w959035 hB hP hf) hb))
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact key _ (w964703 hP (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self n))))
      (n + 1)
      (w218007 hP hE n)

private lemma w869087 (N : Polynomial K) (hN : N ≠ 0) :
    ∃ (m : ℕ) (c : K) (h : Polynomial K), c ≠ 0 ∧ N = Polynomial.X ^ m * (Polynomial.C c + Polynomial.X * h) := by
  induction hd : N.natDegree using Nat.strong_induction_on generalizing N with
  | _ d ih =>
    by_cases h0 : N.coeff 0 = 0
    · have hN' : N = Polynomial.X * N.divX := by
        have := Polynomial.X_mul_divX_add N
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      have w157548 : N.divX ≠ 0 := fun h => hN (by rw [hN', h, mul_zero])
      have hlt : N.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have : N.natDegree ≠ 0 := by
          intro hz
          rw [Polynomial.natDegree_eq_zero] at hz
          obtain ⟨a, ha⟩ := hz
          rw [← ha, Polynomial.coeff_C_zero] at h0
          exact hN (by rw [← ha, h0, map_zero])
        omega
      obtain ⟨m, c, h, hc, he⟩ := ih _ hlt N.divX w157548 rfl
      exact ⟨m + 1, c, h, hc, by rw [hN', he, pow_succ]; ring⟩
    · exact ⟨0, N.coeff 0, N.divX, h0, by rw [pow_zero, one_mul, add_comm, Polynomial.X_mul_divX_add]⟩

lemma w219193 (hB : w226772) (hP : w747219 δ G X) {f : K⸨X⸩} (hf : f ∈ v110816 X)
    (w029106 : f ≠ 0) {q : K⸨X⸩} (hq : q ∈ w536758 X) :
    ∃ q' ∈ w536758 X, f * q' - q ∈ w570777 X E := by
  obtain ⟨⟨n, F, -, w369937⟩, -⟩ := w973032 hB hP hf
  obtain ⟨L, w017274⟩ := hq
  have w966046 : X 0 ≠ 0 := by
    rw [hP.2.2.2.1]; exact HahnSeries.single_ne_zero one_ne_zero
  have hF0 : aeval X F ≠ 0 := by rw [← w369937]; exact mul_ne_zero w029106 (pow_ne_zero _ w966046)
  obtain ⟨f', w956937, N, hN, w804405⟩ := w274482.w887086 hP (AlgHom.mem_range_self _ F) hF0
  obtain ⟨m, c, h, hc, rfl⟩ := w869087 N hN
  set S := (aeval X : w042895 K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have w926722 : Polynomial.aeval (X 0) h ∈ S := by
    have : Algebra.adjoin K {X 0} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hX 0))
    exact this (Polynomial.aeval_mem_adjoin_singleton K (X 0))
  set t : K⸨X⸩ := -(X 0 * Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹ with w709570
  have htS : t ∈ S := Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hX 0) w926722))
    (Subalgebra.algebraMap_mem _ _)
  have hct : algebraMap K K⸨X⸩ c * (1 - t) = algebraMap K K⸨X⸩ c + X 0 * Polynomial.aeval (X 0) h := by
    have hcc : algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [w709570]
    linear_combination (X 0 * Polynomial.aeval (X 0) h) * hcc
  have w938201 : HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m = 1 := w116183 hP m
  set P : K⸨X⸩ := ∑ i ∈ Finset.range L, t ^ i
  have w572634 : P ∈ S := Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ htS _
  refine ⟨f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1, ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ⟨L, w017274⟩) ⟨m, by rw [w938201]; exact Subalgebra.one_mem _⟩
    exact w173237 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ w956937
      (Subalgebra.pow_mem _ (hX 0) _)) (Subalgebra.algebraMap_mem _ _)) w572634)
  · have w137697 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) - q =
        -(t ^ L * q) := by
      have h1 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) =
          (aeval X F * f') * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1 := by
        rw [← w369937]; ring
      rw [h1, w804405]
      simp only [map_mul, map_pow, Polynomial.aeval_X, map_add, Polynomial.aeval_C]
      rw [← hct]
      have w969259 : (1 - t) * P = 1 - t ^ L := by
        rw [show (1 - t) * P = -((∑ i ∈ Finset.range L, t ^ i) * (t - 1)) by simp only [P]; ring, geom_sum_mul]
        ring
      calc X 0 ^ m * (algebraMap K K⸨X⸩ c * (1 - t)) * algebraMap K K⸨X⸩ c⁻¹ * P * q *
            HahnSeries.single (-(m : ℤ)) 1 - q
          = (HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m) *
              (algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹) * ((1 - t) * P) * q - q := by ring
        _ = -(t ^ L * q) := by
          rw [w938201, ← map_mul, mul_inv_cancel₀ hc, map_one, w969259]; ring
    rw [w137697]
    refine Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
    obtain ⟨F', hF'⟩ := w017274
    have w262778 : t ^ L = X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L := by
      rw [← mul_pow]; congr 1; rw [w709570]; ring
    show t ^ L * q ∈ S
    rw [w262778, show X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L * q =
      (q * X 0 ^ L) * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L by ring]
    exact Subalgebra.mul_mem _ ⟨F', hF'⟩ (Subalgebra.pow_mem _ (Subalgebra.mul_mem _
      (Subalgebra.neg_mem _ w926722) (Subalgebra.algebraMap_mem _ _)) _)

end w439130.w705092.w151119.w438592.v100749.w896256
