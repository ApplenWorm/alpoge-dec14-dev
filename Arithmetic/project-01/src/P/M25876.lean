import P.M08226
import P.M61130

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492 w439130.V.v817492.w746244
open w439130.w966260.v542217 (w007973)
open w439130.w966260.Core (w647678)
open w439130.V.v748001 (w714333 w130144)

namespace w424896

def w670375 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) a

def w785423 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) :
    Set (v129527 K dep) :=
  {x | ∀ a ∈ x.support, (w670375 p a : ℤ) ≤ γ}

lemma w462470 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : v129527 K dep} (hx : x ∈ w785423 p dep K γ) (hy : y ∈ w785423 p dep K δ) :
    x * y ∈ w785423 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold w670375 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

lemma w804917 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : v129527 K dep} (hx : x ∈ w785423 p dep K γ) (h : γ ≤ δ) : x ∈ w785423 p dep K δ :=
  fun a ha => (hx a ha).trans h

lemma w458114 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : v973332 dep) :
    X v ∈ w785423 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [w670375, Finsupp.weight_apply, Finsupp.sum_single_index]

def w100584 (p m : ℕ) (ζ μ K : Type) [Field K] :
    w548559.w560912 (v129527 (v129527 K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ w785423 p (fun _ : ζ => m + 1) K (γ + w670375 p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [w670375]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := w462470 (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : w670375 p b = w670375 p b₁ + w670375 p b₂ := by rw [← hb]; unfold w670375; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

lemma w994173 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (w100584 p m ζ μ K).F :=
  fun _ _ h _ hP b => w804917 (hP b) (by linarith)

lemma w591929 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ}
    {c : v129527 K fun _ : ζ => m + 1} (hc : c ∈ w785423 p _ K γ) :
    (C c : v129527 _ fun _ : μ => m + 1) ∈ (w100584 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [w670375] using hc a ha
  · simp at ha

lemma w106643 {p m : ℕ} {ζ μ K : Type} [Field K] (v : v973332 fun _ : μ => m + 1) :
    (X v : v129527 (v129527 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (w100584 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [w670375, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

lemma w753978 {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    w548559.w265716 (w100584 p m ζ μ K) (-1) m (w317477 p (fun _ : μ => m + 1) (v129527 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [w317477, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := w106643 (p := p) (ζ := ζ) (K := K)
    (⟨(k, j), Nat.lt_succ_of_le hj⟩ : v973332 fun _ : μ => m + 1)
  simpa using this

lemma w911650 {S : Type} [CommRing S] (Φ : w548559.w560912 S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

lemma w656207 {S α : Type} [CommRing S] (Φ : w548559.w560912 S) (s : Finset α) (f : α → S)
    (h : ∀ i ∈ s, f i ∈ Φ.F 0) : ∏ i ∈ s, f i ∈ Φ.F 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Φ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma w605954 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (w317477 p (fun _ : ζ => m + 1) K v).coeff j ∈ w785423 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := w458114 (p := p) (K := K) (dep := fun _ : ζ => m + 1)
    ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [w317477, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

lemma w615456 {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : v174850 fun _ : ζ => m + 1) :
    v957260 p 1 a * (p : ℝ) ^ m = w670375 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [v957260, w670375, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

lemma w484328 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : v174850 dep) :
    Finsupp.weight (fun v : v973332 dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (w670375 p a : ℤ) := by
  simp only [w670375, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

def w061197 (m : ℕ) {μ : Type} (o : μ) : v973332 fun _ : μ => m + 1 := ⟨(o, 0), Nat.succ_pos m⟩

def w195232 (m : ℕ) {μ S : Type} [CommRing S] (o : μ) : v129527 S fun _ : μ => m + 1 :=
  X (w061197 m o)

lemma w390454 {p m : ℕ} {μ S : Type} [CommRing S] (o : μ) :
    (w317477 p (fun _ : μ => m + 1) S o).coeff 0 = w195232 m o := by
  simp [w317477, WittVector.coeff_mk, w195232, w061197]

def w145323 (m b : ℕ) {μ S : Type} [CommRing S] (t : S) (o : μ) :
    v129527 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (b + 1), (-w195232 m o) ^ i

def w579885 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S : Type} [CommRing S]
    (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    w300491 p (Option ι ⊕ ι) (v129527 S fun _ : Option ι => m + 1) :=
  Sum.elim (fun o => o.elim
      (WittVector.map C u + (δ : WittVector p _) * w317477 p (fun _ : Option ι => m + 1) S none)
      fun l => WittVector.map C (u' l) * (1 + w317477 p (fun _ : Option ι => m + 1) S (some l)))
    fun l => WittVector.teichmuller p (w145323 m b (t l) (some l))

lemma w066959 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) : ((δ : ℕ) : WittVector p A) = WittVector.teichmuller p (δ : A) := by
  rcases hδ with rfl | rfl
  · simp
  · simp

lemma w939814 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S S' : Type} [CommRing S]
    [CommRing S'] (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    w300491.map (MvPolynomial.map f) (w579885 p m b δ u u' t) =
      w579885 p m b δ (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t) := by
  have hC : ∀ a : WittVector p S, WittVector.map (MvPolynomial.map f)
      (WittVector.map (C : S →+* v129527 S fun _ : Option ι => m + 1) a) =
        WittVector.map C (WittVector.map f a) := fun a => by
    ext j; simp [WittVector.map_coeff]
  funext z
  rcases z with (_ | l) | l
  · simp only [w300491.map, w579885, Sum.elim_inl, Option.elim, map_add, map_mul, map_natCast, hC,
      w732962]
  · simp only [w300491.map, w579885, Sum.elim_inl, Option.elim, map_add, map_mul, map_one, hC,
      w732962]
  · simp only [w300491.map, w579885, Sum.elim_inr, WittVector.map_teichmuller, w145323,
      w195232, map_mul, map_C, map_sum, map_pow, map_neg, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [MvPolynomial.map_X]

lemma w860857 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (m b δ : ℕ)
    {ι S : Type} [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : w647678 (m + 1) u v) (hu' : ∀ l, w647678 (m + 1) (u' l) (v' l)) (t : ι → S)
    (R : v129527 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (w579885 p m b δ u u' t) R = ev K _ (w579885 p m b δ v v' t) R := by
  have hC : ∀ {a a' : WittVector p S}, w647678 (m + 1) a a' →
      WittVector.truncate (m + 1) (WittVector.map (C : S →+* v129527 S fun _ : Option ι => m + 1) a) =
        WittVector.truncate (m + 1) (WittVector.map C a') := fun {a a'} h => by
    rw [← w921093]
    intro j hj
    simp [WittVector.map_coeff, h j hj]
  apply w746244.w480998
  rintro ((_ | l) | l)
  · rw [w921093]
    simp only [w579885, Sum.elim_inl, Option.elim, map_add, map_mul, hC hu]
  · rw [w921093]
    simp only [w579885, Sum.elim_inl, Option.elim, map_add, map_mul, hC (hu' l)]
  · exact fun _ _ => rfl

lemma w803828 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (c : K) {γ : ℤ}
    (hγ : 0 ≤ γ) : (C c : v129527 K dep) ∈ w785423 p dep K γ := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h; simpa [w670375] using hγ
  · exact absurd rfl ha

lemma w391978 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K]
    (a : WittVector p (v129527 K fun _ : ζ => m + 1)) (γ : ℕ)
    (ha : ∀ j ≤ m, a.coeff j ∈ w785423 p (fun _ : ζ => m + 1) K (γ * p ^ j : ℕ)) :
    w548559.w265716 (w100584 p m ζ μ K) γ m (WittVector.map C a) := by
  intro j hj
  rw [WittVector.map_coeff]
  have := w591929 (μ := μ) (ha j hj)
  simpa using this

lemma w941302 {p m : ℕ} {ζ μ K : Type} [Field K] (o : μ) :
    (w195232 m o : v129527 (v129527 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈ (w100584 p m ζ μ K).F 0 :=
  w994173 p m ζ μ K (by norm_num) (w106643 (p := p) (ζ := ζ) (K := K)
    (⟨(o, 0), Nat.succ_pos m⟩ : v973332 fun _ : μ => m + 1))

def w903662 (p : ℕ) [Fact p.Prime] (m b δ D : ℕ) {K ι S : Type} [Field K] [CommRing S]
    [Algebra K S] [Fintype ι] (R : v129527 K fun _ : Option ι ⊕ ι => m + 1) (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) : v129527 S fun _ : Option ι => m + 1 :=
  (∏ l, (1 + w195232 m (some l)) ^ (D * p ^ m)) * ev K _ (w579885 p m b δ u u' t) R

def w847185 (p : ℕ) (m : ℕ) (K ι κ : Type) [CommRing K] :
    w300491 p ((Option ι ⊕ ι) ⊕ Option ι × κ) (v129527 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) :=
  w317477 p _ K

lemma w725709 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι κ : Type} [Field K]
    [Fintype ι] (b δ D k θ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (R : v129527 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ w271546 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (J : v174850 fun _ : Option ι => m + 1)
    (w513829 : w670375 p J < (θ + 1) * p ^ m) :
    (w903662 p m b δ D R (w847185 p m K ι κ (.inl (.inl none)))
      (fun l => w847185 p m K ι κ (.inl (.inl (some l))))
      (fun l => (w847185 p m K ι κ (.inl (.inr l))).coeff 0)).coeff J ∈
      w271546 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) K 1 (k + θ + 1 : ℕ) := by
  set ζ := (Option ι ⊕ ι) ⊕ Option ι × κ
  set univ := w847185 p m K ι κ with huniv
  have hΦ := w994173 p m ζ (Option ι) K
  set Φ := w100584 p m ζ (Option ι) K with w149044
  have hu1 : ∀ v : ζ, w548559.w265716 Φ 1 m (WittVector.map C (univ v)) := fun v =>
    w391978 _ 1 fun j hj => by
      have := w605954 (p := p) (K := K) v j hj
      simp only [one_mul]
      exact this
  have hu2 : ∀ v : ζ, w548559.w265716 Φ 2 m (WittVector.map C (univ v)) := fun v =>
    w391978 _ 2 fun j hj => w804917 (p := p) (x := (univ v).coeff j)
      (w605954 (p := p) (K := K) v j hj) (by
      push_cast
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      linarith)
  have hargs : ∀ z, w548559.w265716 Φ 1 m (w579885 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · simp only [w579885, Sum.elim_inl, Option.elim]
      refine (hu1 _).add ?_
      rw [w066959 hδ, ← map_natCast (C : v129527 K (fun _ : ζ => m + 1) →+* _)]
      have hc : ((δ : v129527 K fun _ : ζ => m + 1)) ∈ w785423 p (fun _ : ζ => m + 1) K 2 := by
        rw [← map_natCast (C : K →+* v129527 K fun _ : ζ => m + 1)]
        exact w803828 _ (by norm_num)
      have h := (w548559.w265716.w742607 (m := m) (p := p) (w591929 (μ := Option ι) hc)).mul
        (w753978 (p := p) (ζ := ζ) (K := K) (none : Option ι))
      norm_num at h
      exact h
    · simp only [w579885, Sum.elim_inl, Option.elim, mul_add, mul_one]
      have h := (hu2 (.inl (.inl (some l)))).mul
        (w753978 (p := p) (ζ := ζ) (K := K) (some l : Option ι))
      norm_num at h
      exact (hu1 _).add h
    · simp only [w579885, Sum.elim_inr]
      refine w548559.w265716.w742607 ?_
      have w846707 : (univ (.inl (.inr l))).coeff 0 ∈ w785423 p (fun _ : ζ => m + 1) K 1 := by
        have := w605954 (p := p) (K := K) (m := m) (Sum.inl (Sum.inr l) : ζ) 0
          (Nat.zero_le m)
        simp only [pow_zero, Nat.cast_one] at this
        exact this
      have ht : C ((univ (.inl (.inr l))).coeff 0) ∈ Φ.F 1 := w591929 w846707
      have hs : ∑ i ∈ Finset.range (b + 1), (-w195232 m (some l)) ^ i ∈ Φ.F 0 :=
        AddSubgroup.sum_mem _ fun i _ => w911650 _ (AddSubgroup.neg_mem _ (w941302 _)) i
      simpa [w145323] using Φ.mul ht hs
  have hG : ev K _ (w579885 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)) R ∈
        Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine w548559.w560912.w380315 Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine w591929 (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [w670375]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [w484328]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := w615456 (p := p) a
      have w527694 : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (w670375 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 w527694.le
      exact_mod_cast this
  have hP0 : ∏ l, (1 + w195232 m (some l)) ^ (D * p ^ m) ∈ Φ.F 0 :=
    w656207 _ _ _ fun l _ => w911650 _ ((Φ.F 0).add_mem (by simpa using Φ.one)
      (w941302 _)) _
  have hP := Φ.mul hP0 hG
  rw [zero_add] at hP
  rw [w271546, mem_restrictSupport_iff]
  intro a ha
  have h1 := hP J a ha
  have h2 := w615456 (p := p) a
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change v957260 p 1 a ≤ ((k + θ + 1 : ℕ) : ℝ)
  have w860464 : (w670375 p a : ℝ) ≤ k * (p : ℝ) ^ m + w670375 p J := by exact_mod_cast h1
  have hJ' : (w670375 p J : ℝ) ≤ (θ + 1) * (p : ℝ) ^ m := by exact_mod_cast w513829.le
  have : v957260 p 1 a * (p : ℝ) ^ m ≤ ((k + θ + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this w527694



lemma w369290 {p : ℕ} {m Γ : ℕ} {μ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (J : v174850 fun _ : μ => m + 1) : w670375 p J ≤ index p m Γ J := by
  unfold w670375 index
  simp only [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul]
  have w573381 := v.2
  refine Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ?_)
  simp at w573381; omega

lemma w696369 {p : ℕ} {m Γ : ℕ} {ι : Type} (J : v174850 fun _ : Option ι => m + 1)
    (n : ℕ) : index p m Γ (J + Finsupp.single (w061197 m none) n) = index p m Γ J + n * Γ := by
  unfold index
  rw [map_add]
  erw [Finsupp.weight_single]
  simp [w061197, mul_comm]

lemma w201668 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (n : ℕ) (w : η → WittVector p S) {a : S} {d : ℝ}
    (ha : a ∈ w714333 p K n w d) (e : ℕ) : a ^ e ∈ w714333 p K n w (e * d) := by
  obtain ⟨_, h1, hmul, -⟩ := w862524 p K n η S w
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih ha
    convert this using 2
    push_cast; ring

lemma w482401 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m : ℕ) (w : η → WittVector p S) (z : ℤ) :
    (z : S) ∈ w714333 p K (m + 1) w 0 := by
  obtain ⟨-, -, -, -, hint, -⟩ := w862524 p K (m + 1) η S w
  have := hint z 0 (Nat.succ_pos m)
  rw [← WittVector.constantCoeff_apply, map_intCast] at this
  simpa using this

lemma w745283 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m c : ℕ) (w : η → WittVector p S)
    {a : WittVector p S} (ha : w130144 p K (m + 1) w c a) :
    a.coeff 0 ^ p ^ m ∈ w714333 p K (m + 1) w c := by
  have h := w201668 w862524 (m + 1) w (ha 0 (Nat.succ_pos m)) (p ^ m)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h using 2
  push_cast
  field_simp
  ring

end w424896

end w439130.w078010
