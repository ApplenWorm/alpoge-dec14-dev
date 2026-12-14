import P.M81933
import P.M03253
import P.M12801

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

namespace w934357

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def w520191 {ι : Type} (l : ι) (v : v973332 fun _ : Fin 1 => m + 1) : v973332 fun _ : ι => m + 1 :=
  ⟨(l, v.1.2), v.2⟩

lemma w923489 {ι : Type} (l : ι) : Function.Injective (w520191 (m := m) l) := by
  intro v w h
  have h' := congrArg (fun z => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) h'

def v625225 {ι : Type} (l : ι) (b : v174850 fun _ : ι => m + 1) : v174850 fun _ : Fin 1 => m + 1 :=
  Finsupp.comapDomain (w520191 l) b (w923489 l).injOn

def w063973 {ι : Type} [DecidableEq ι] (l : ι) (b : v174850 fun _ : ι => m + 1) :
    v174850 fun _ : ι => m + 1 :=
  b.filter fun v => v.1.1 ≠ l

def w313714 {ι : Type} [DecidableEq ι] (l : ι) (v : v973332 fun _ : ι => m + 1) : ℕ :=
  if v.1.1 = l then 0 else p ^ v.1.2

def w603841 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : v174850 fun _ : ι => m + 1)
    (Q : w007973 K (m + 1) ι) : w007973 K (m + 1) (Fin 1) :=
  ∑ b ∈ Q.support.filter (fun b => w063973 l b = α), monomial (v625225 l b) (Q.coeff b)

lemma w517108 {ι : Type} [DecidableEq ι] (l : ι)
    (b : v174850 fun _ : ι => m + 1) : Finsupp.mapDomain (w520191 l) (v625225 l b) + w063973 l b = b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases w573381 : v.1.1 = l
  · rw [w063973, Finsupp.filter_apply]
    simp only [ne_eq, w573381, not_true_eq_false, ↓reduceIte, add_zero]
    let w : v973332 fun _ : Fin 1 => m + 1 := ⟨((0 : Fin 1), v.1.2), v.2⟩
    have hw : w520191 l w = v := Subtype.ext (Prod.ext w573381.symm rfl)
    rw [← hw, Finsupp.mapDomain_apply_of_injective (w923489 l), v625225,
        Finsupp.comapDomain_apply]
  · rw [w063973, Finsupp.filter_apply]
    simp only [ne_eq, w573381, not_false_eq_true, ↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨w, rfl⟩
    exact w573381 rfl

omit [Fact p.Prime] in
lemma w466836 {ι : Type} [DecidableEq ι] (a b : v174850 fun _ : ι => m + 1) (i : ι) :
    w731930 p (a + b) i = w731930 p a i + w731930 p b i := by
  unfold w731930
  exact map_add _ a b

omit [Fact p.Prime] in
lemma w315769 {ι : Type} [DecidableEq ι] (l : ι)
    (I : v174850 fun _ : Fin 1 => m + 1) (i : ι) :
    w731930 p (Finsupp.mapDomain (w520191 l) I) i = if i = l then w731930 p I 0 else 0 := by
  unfold w731930
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    split_ifs <;> simp
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · by_cases h : i = l
      · subst h
        simp [w520191, Subsingleton.elim v.1.1 0]
      · simp [w520191, h, Ne.symm h]
    · simp
    · simp

omit [Fact p.Prime] in
lemma w473704 {ι : Type} [DecidableEq ι] (l : ι) (b : v174850 fun _ : ι => m + 1) :
    w731930 p (w063973 l b) l = 0 := by
  unfold w731930
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v w573381 => ?_
  rw [w063973, Finsupp.support_filter, Finset.mem_filter] at w573381
  simp [w573381.2]

omit [Fact p.Prime] in
lemma w072790 {ι : Type} [DecidableEq ι] (l : ι) (b : v174850 fun _ : ι => m + 1)
    {i : ι} (hi : i ≠ l) : w731930 p (w063973 l b) i = w731930 p b i := by
  have h := congrArg (fun a => w731930 p a i) (w517108 l b)
  simp only [w466836, w315769, hi, ↓reduceIte, zero_add] at h
  exact h

lemma w187186 {σ : Type} (w : σ → ℕ) (f : σ →₀ ℕ)
    (h : ∀ v ∈ f.support, w v = 0) : Finsupp.weight w f = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v w573381 => by rw [h v w573381, smul_zero]

omit [Fact p.Prime] in
lemma w456614 {ι : Type} [DecidableEq ι] (a : v174850 fun _ : ι => m + 1) (i : ι)
    (h : ∀ v ∈ a.support, v.1.1 ≠ i) : w731930 p a i = 0 := by
  unfold w731930
  exact w187186 _ _ fun v w573381 => if_neg (h v w573381)

lemma w258799 {ι : Type} [DecidableEq ι] (a : v174850 fun _ : ι => m + 1)
    (h : ∀ i, w731930 p a i = 0) : a = 0 := by
  ext v
  have h1 := w579700.w765902 (p := p) a v
  rw [h] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma w382695 {K ι : Type} [Field K] [DecidableEq ι]
    {q r a : v174850 fun _ : ι => m + 1} {c : K} (ha : a ∈ (D p K q (monomial r c)).support) :
    w731930 p r = w731930 p a + w731930 p q := by
  obtain ⟨b, hb, h⟩ := w166669 ha
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)] at h
  exact h

lemma w043758 {K ι : Type} [Field K] [DecidableEq ι]
    {q r : v174850 fun _ : ι => m + 1} {c : K} (hD : D p K q (monomial r c) ≠ 0) {i : ι}
    (hr : w731930 p r i = 0) (v : v973332 fun _ : ι => m + 1) (w573381 : v.1.1 = i) : q v = 0 := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  have h := congrFun (w382695 ha) i
  simp only [Pi.add_apply] at h
  have hq : w731930 p q v.1.1 = 0 := by rw [w573381]; omega
  have h1 := w579700.w765902 (p := p) q v
  rw [hq] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma w617234 {ι : Type} [DecidableEq ι] (l : ι)
    (r : v174850 fun _ : Fin 1 => m + 1) {i : ι} (hi : i ≠ l) :
    w731930 p (Finsupp.mapDomain (w520191 l) r) i = 0 := by
  refine w456614 _ _ fun v w573381 => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support w573381)
  exact fun h => hi (h ▸ rfl)

lemma w755477 {ι : Type} [DecidableEq ι] (l : ι) (b : v174850 fun _ : ι => m + 1) :
    w731930 p (w063973 l b) l = 0 := by
  refine w456614 _ _ fun v w573381 => ?_
  unfold w063973 at w573381
  rw [Finsupp.support_filter, Finset.mem_filter] at w573381
  exact w573381.2

lemma w990204 {ι : Type} [DecidableEq ι] (l : ι) (b : v174850 fun _ : ι => m + 1) {i : ι}
    (hi : i ≠ l) : w731930 p (w063973 l b) i = w731930 p b i := by
  have e := Finsupp.filter_add_filter_not b fun v : v973332 (fun _ : ι => m + 1) => v.1.1 ≠ l
  have h0 : w731930 p (b.filter fun v => ¬ v.1.1 ≠ l) i = 0 := by
    refine w456614 _ _ fun v w573381 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at w573381
    intro h
    exact w573381.2 (h ▸ hi)
  conv_rhs => rw [← e]
  unfold w731930 at h0 ⊢
  rw [map_add, h0, add_zero]
  rfl

omit [Fact p.Prime] in
lemma w913585 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (f : v174850 fun _ : ι => m + 1) :
    Finsupp.weight (w313714 (p := p) l) f = ∑ i ∈ Finset.univ.erase l, w731930 p f i := by
  rw [w579700.w010993]
  refine congrArg (fun w => Finsupp.weight w f) (funext fun v => ?_)
  by_cases h : v.1.1 = l <;> simp [w313714, h]

lemma w532977 {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (l : ι)
    (α b : v174850 fun _ : ι => m + 1)
    (hα : Finsupp.weight (w313714 (p := p) l) b ≤ Finsupp.weight (w313714 (p := p) l) α)
    (w237843 : ∀ v : v973332 (fun _ : ι => m + 1), v.1.1 = l → α v = 0) :
    D p K α (monomial (w063973 l b) (1 : K)) = C (if w063973 l b = α then 1 else 0) := by
  have w958764 : w731930 p α l = 0 := w456614 _ _ fun v w573381 h => (Finsupp.mem_support_iff.mp w573381) (w237843 v h)
  have w579418 : ∀ a ∈ (D p K α (monomial (w063973 l b) (1 : K))).support, a = 0 := by
    intro a ha
    have h := w382695 ha
    have hl : w731930 p a l = 0 := by
      have := congrFun h l
      simp only [Pi.add_apply, w755477] at this
      omega
    have hsum : ∑ i ∈ Finset.univ.erase l, w731930 p (w063973 l b) i =
        ∑ i ∈ Finset.univ.erase l, w731930 p a i + ∑ i ∈ Finset.univ.erase l, w731930 p α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun h i
    have hb : ∑ i ∈ Finset.univ.erase l, w731930 p (w063973 l b) i = ∑ i ∈ Finset.univ.erase l, w731930 p b i :=
      Finset.sum_congr rfl fun i hi => w990204 l b (Finset.ne_of_mem_erase hi)
    rw [w913585, w913585] at hα
    have h0 : ∑ i ∈ Finset.univ.erase l, w731930 p a i = 0 := by omega
    refine w258799 (p := p) a fun i => ?_
    by_cases hi : i = l
    · rw [hi]; exact hl
    · exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  ext n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, ← constantCoeff_eq, w797683, coeff_monomial]
  · rw [if_neg (Ne.symm hn)]
    by_contra w713276
    exact hn (w579418 n (mem_support_iff.mpr w713276))

lemma w850243 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : w300491 p ι S) (g : w007973 K (m + 1) (Fin 1)) :
    shift p m x (rename (w520191 l) g) = rename (w520191 l) (shift p m (fun _ => x l) g) := by
  unfold shift ev
  rw [aeval_rename]
  have h := MvPolynomial.comp_aeval (R := K)
    (fun v : v973332 (fun _ : Fin 1 => m + 1) =>
      (((w300491.map (C : S →+* v129527 S fun _ : Fin 1 => m + 1) (fun _ : Fin 1 => x l) +
        w317477 p (fun _ : Fin 1 => m + 1) S : w300491 p (Fin 1) (v129527 S fun _ : Fin 1 => m + 1)) v.1.1).coeff
          v.1.2))
    ((rename (w520191 (m := m) l) : v129527 S (fun _ : Fin 1 => m + 1) →ₐ[S] v129527 S fun _ : ι =>
        m + 1).restrictScalars K)
  have h2 := congrArg (fun φ => φ g) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2]
  refine congrArg (fun f => aeval f g) (funext fun v => ?_)
  change (WittVector.map (C : S →+* v129527 S fun _ : ι => m + 1) (x l) +
      w317477 p (fun _ : ι => m + 1) S l).coeff v.1.2 =
    rename (w520191 l) ((WittVector.map (C : S →+* v129527 S fun _ : Fin 1 => m + 1) (x l) +
      w317477 p (fun _ : Fin 1 => m + 1) S v.1.1).coeff v.1.2)
  have hw := WittVector.map_coeff (p := p)
    ((rename (w520191 (m := m) l) : v129527 S (fun _ : Fin 1 => m + 1) →ₐ[S] v129527 S fun _ : ι => m + 1) :
      v129527 S (fun _ : Fin 1 => m + 1) →+* v129527 S fun _ : ι => m + 1)
    (WittVector.map (C : S →+* v129527 S fun _ : Fin 1 => m + 1) (x l) +
      w317477 p (fun _ : Fin 1 => m + 1) S v.1.1) v.1.2
  simp only [RingHom.coe_coe] at hw
  rw [← hw, map_add]
  congr 2
  · refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  · refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk]
    split_ifs with hn
    · simp only [RingHom.coe_coe]
      erw [rename_X]
      rfl
    · simp

lemma w464073 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : w300491 p ι S) (g : w007973 K (m + 1) (Fin 1)) (I : v174850 fun _ : Fin 1 => m + 1) :
    ev K _ x (D p K (Finsupp.mapDomain (w520191 l) I) (rename (w520191 l) g)) =
      ev K _ (fun _ => x l) (D p K I g) := by
  rw [← w579700.w307439, ← w579700.w307439, w850243,
    coeff_rename_mapDomain _ (w923489 l)]

lemma w593008 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : w300491 p ι S) (α b : v174850 fun _ : ι => m + 1)
    (hα : Finsupp.weight (w313714 (p := p) l) b ≤ Finsupp.weight (w313714 (p := p) l) α)
    (w237843 : ∀ v : v973332 (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : v174850 fun _ : Fin 1 => m + 1) (c : K) :
    ev K _ x (D p K (Finsupp.mapDomain (w520191 l) I + α) (monomial b c)) =
      if w063973 l b = α then ev K _ (fun _ => x l) (D p K I (monomial (v625225 l b) c)) else 0 := by
  have hb : monomial b c =
      monomial (Finsupp.mapDomain (w520191 l) (v625225 l b)) c * monomial (w063973 l b) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, w517108]
  have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (w520191 l) I + α),
      q ≠ (Finsupp.mapDomain (w520191 l) I, α) →
        D p K q.1 (monomial (Finsupp.mapDomain (w520191 l) (v625225 l b)) c) *
          D p K q.2 (monomial (w063973 l b) (1 : K)) = 0 := by
    intro q hq w713276
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    apply w713276
    refine Prod.ext (Finsupp.ext fun v => ?_) (Finsupp.ext fun v => ?_) <;>
    · have e := DFunLike.congr_fun hsum v
      simp only [Finsupp.coe_add, Pi.add_apply] at e
      by_cases w573381 : v.1.1 = l
      · have h3 := w043758 h2 (w755477 l b) v w573381
        have h4 := w237843 v w573381
        simp only
        omega
      · have h3 := w043758 h1 (w617234 l (v625225 l b) (Ne.symm
          (Ne.symm w573381))) v rfl
        have h4 : Finsupp.mapDomain (w520191 l) I v = 0 := by
          refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => w573381 ?_
          rw [← hw]; rfl
        simp only
        omega
  have hmem : (Finsupp.mapDomain (w520191 l) I, α) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (w520191 l) I + α) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hr : monomial (Finsupp.mapDomain (w520191 l) (v625225 l b)) c =
      rename (w520191 l) (monomial (v625225 l b) c) := (rename_monomial _ _ _).symm
  rw [hb, w079083, Finset.sum_eq_single (Finsupp.mapDomain (w520191 l) I, α) hq
      (fun h => absurd hmem h)]
  rw [w532977 l α b hα w237843, map_mul, hr, w464073]
  split_ifs <;> simp only [C_1, C_0, map_one, map_zero, mul_one, mul_zero]

lemma w000098 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : w300491 p ι S) (Q : w007973 K (m + 1) ι) (α : v174850 fun _ : ι => m + 1)
    (hα : ∀ b ∈ Q.support, Finsupp.weight (w313714 (p := p) l) b ≤
      Finsupp.weight (w313714 (p := p) l) α)
          (w237843 : ∀ v : v973332 (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : v174850 fun _ : Fin 1 => m + 1) :
    ev K _ (fun _ => x l) (D p K I (w603841 l α Q)) =
      ev K _ x (D p K (Finsupp.mapDomain (w520191 l) I + α) Q) := by
  conv_rhs => rw [Q.as_sum]
  rw [w603841, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b hb => (w593008 l x α b (hα b hb) w237843 I _).symm

lemma w387893 {K ι : Type} [Field K] [DecidableEq ι] (l : ι)
    (Q : w007973 K (m + 1) ι) {b : v174850 fun _ : ι => m + 1} (hb : b ∈ Q.support) :
    w603841 l (w063973 l b) Q ≠ 0 := by
  intro h
  have hc := congrArg (fun P : w007973 K (m + 1) (Fin 1) => P.coeff (v625225 l b)) h
  simp only [w603841, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single b] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  · intro b' hb' w713276
    rw [coeff_monomial, ite_eq_right_iff]
    intro hr
    refine absurd ?_ w713276
    rw [Finset.mem_filter] at hb'
    rw [← w517108 l b', ← w517108 l b, hr, hb'.2]
  · intro w872332
    exact absurd (Finset.mem_filter.mpr ⟨hb, rfl⟩ :
      b ∈ Q.support.filter (fun b' => w063973 l b' = w063973 l b)) w872332

omit [Fact p.Prime] in
lemma w822682 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : v174850 fun _ : ι => m + 1)
    (Q : w007973 K (m + 1) ι) {d : ℕ} (hd : ∀ a ∈ Q.support, ∀ i, w731930 p a i ≤ d * p ^ m) :
    ∀ a ∈ (w603841 l α Q).support, w731930 p a 0 ≤ d * p ^ m := by
  classical
  intro a ha
  rw [w603841] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  have hab' := support_monomial_subset hab
  rw [Finset.mem_singleton] at hab'
  subst hab'
  have w959584 := (Finset.mem_filter.mp hb).1
  have h := congrArg (fun a => w731930 p a l) (w517108 l b)
  simp only [w466836, w315769, ↓reduceIte] at h
  have := hd b w959584 l
  omega

lemma w210084 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (I : v174850 fun _ : Fin 1 => m + 1) (b : v174850 fun _ : ι => m + 1) {d : ℕ}
    (hb : ∀ i, w731930 p b i ≤ d * p ^ m) :
    v957260 p (1 : ι → ℝ) (Finsupp.mapDomain (w520191 l) I + w063973 l b) ≤
      v957260 p (1 : Fin 1 → ℝ) I + ((card ι - 1) * d : ℕ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  rw [w439130.V.v817492.w579700.w723958, w439130.V.v817492.w579700.w723958, Fin.sum_univ_one]
  have hl : l ∈ Finset.univ := Finset.mem_univ l
  have hsum : ∑ i, w731930 p (Finsupp.mapDomain (w520191 l) I + w063973 l b) i =
      w731930 p I 0 + ∑ i ∈ Finset.univ.erase l, w731930 p b i := by
    rw [← Finset.add_sum_erase _ _ hl, w466836, w315769, w473704]
    simp only [↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    rw [w466836, w315769, w072790 l b hi']
    simp only [hi', ↓reduceIte, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase l, w731930 p b i ≤ (card ι - 1) * d * p ^ m := by
    calc ∑ i ∈ Finset.univ.erase l, w731930 p b i ≤ ∑ _i ∈ Finset.univ.erase l, d * p ^ m :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (card ι - 1) * d * p ^ m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_univ, smul_eq_mul,
            mul_assoc]
  rw [hsum, Nat.cast_add, add_div]
  have h2 : ((∑ i ∈ Finset.univ.erase l, w731930 p b i : ℕ) : ℝ) / (p : ℝ) ^ m ≤
      (((card ι - 1) * d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hle
  linarith

end w934357

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893

namespace w597423

theorem w659716 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : v174850 dep) :
    ∑ l, w731930 p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem w445574 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : v174850 fun _ : ι => m + 1) : v957260 p 1 b = ((∑ l, w731930 p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [w659716]
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end w597423

theorem w016134 : w597423 := by
  intro p _ m K ι _ _ _ P d h
  rw [w271546, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show v957260 p 1 b ≤ d
  rw [w597423.w445574, div_le_iff₀ hp]
  exact_mod_cast h b hb

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open w357961.w560388.w846893

namespace w239954

private theorem w010993 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (b : v174850 dep) :
    ∑ l, w731930 p b l = Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) b := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end w239954

open w239954 in
theorem w867735 : w239954 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [w010993]
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
      one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open w357961.w560388.w846893 w439130.V w439130.V.v817492

theorem w006407 : w879969 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, w365541⟩ := hQ
  refine ⟨R, w606670.2 fun a ha => (w606670.1 hR a ha).trans (by exact_mod_cast hk), w365541⟩

end w439130.w078010

end
