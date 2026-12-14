import P.M25012
import Q.M57844
import Q.M54411

section

noncomputable section
namespace w439130.w966260.v052606
open scoped ENNReal

theorem w283455 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (w944057 p) (Finsupp.equivFunOnFinite.symm a) = p * w548559.v174850.wt (w548559.w544706 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • w944057 p v) (fun _ => zero_smul ℕ _),
      w548559.v174850.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, w944057, w548559.w544706, pow_succ]
  ring

theorem w447205 (p : ℕ) {s m : ℕ} (i : Fin s)
    (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (w125640 p i) (Finsupp.equivFunOnFinite.symm a) =
        p * w548559.v174850.wt (w548559.w587820 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • w125640 p i v)
      (fun _ => zero_smul ℕ _), w548559.v174850.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, w125640, w548559.w587820]
  split_ifs <;> ring

theorem w612558 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞)
    (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    w234217 p (m := m + 1) x A =
      w548559.v296260 (n := s) (m := m) (x ^ p) (w548559.w544706 p)
          (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold w234217 w548559.v296260
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, w283455, pow_mul]
  · simp only [h, ↓reduceIte]

theorem w743926 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * w234217 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (w125640 p i) b) ≤
      2 * 2 ^ h * w234217 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [w612558, w612558, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * w548559.v296260 ((z ^ p) ^ 2) (w548559.w544706 p)
        (fun a => K < Finsupp.weight (w125640 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * w548559.v296260 ((z ^ p) ^ 2) (w548559.w544706 p)
          (fun a => 2 * u * p ^ m < a.wt (w548559.w587820 p i)) := by
        gcongr
        refine w548559.v028199.w599539 _ _ fun a ha => ?_
        rw [w447205] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := w548559.w373365 hp hz' hh i

theorem w061952 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * w234217 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with w080598
  have hz2 : z ^ 2 = x := by
    rw [w080598, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := w743926 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := w234217 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (w125640 p i) b)
  set Z := w234217 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have w713276 : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right w713276 hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end w439130.w966260.v052606

theorem w439130.w966260.v052606.w320995 : ∀ (p : ℕ) [Fact p.Prime], w439130.w966260.v052606.w317964 p := by
  intro p _ s l x _ _ _ hx i y
  refine w439130.w966260.v052606.w061952 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

end

end

section

noncomputable section
namespace w439130.w966260.v052606.w008858
open MvPolynomial w548559

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def w384247 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem w367075 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ w384247 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem w734590 (a : R) : C a ∈ w384247 (σ := σ) w 0 := (w367075 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem w816979 (v : σ) : (X v : MvPolynomial σ R) ∈ w384247 w (w v) :=
  (w367075 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def w883223 : w560912 (MvPolynomial σ R) where
  F := w384247 w
  one := C_1 (R := R) ▸ w734590 w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem w767254 : Monotone (w883223 (R := R) w).F := fun _ _ hxy _ hP =>
  (w367075 w).2 fun b hb => ((w367075 w).1 hP b hb).trans hxy

theorem w134677 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ w384247 w (N : ℤ) ↔ w821299 w N P := by
  simp only [w367075, w821299, Nat.cast_le]

theorem w797579 {S : Type} [CommRing S] (Φ : w560912 S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem w756350 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ w384247 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ w384247 w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ w384247 w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (w883223 w').one
    | insert v t w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381, Nat.cast_add]
      have h1 := w797579 (w883223 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (w883223 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem w066292 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ w384247 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ w384247 w x) :
    aeval φ Q ∈ w384247 w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (w883223 w').mul (w734590 w' (Q.coeff b)) (w756350 w w' φ hφ b)
  rw [zero_add] at h
  exact w767254 w' ((w367075 w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem w345637 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A)
    (y : Fin m → A) :
    WittVector.map g (v821038 p x₀ y) = v821038 p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [v821038]
  · simp only [v821038, WittVector.coeff_mk]
    split_ifs <;> simp

def w380395 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  v821038 p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else v821038 p 1 fun j => y (i, j))

theorem w092330 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (w380395 p y n i₀ i) = w380395 p (fun v => g (y v)) n i₀ i := by
  unfold w380395
  split_ifs <;> simp [w345637]

def w615160 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    w632181 R s m :=
  (w380395 p (X : Fin s × Fin m → w632181 R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem w058014 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    w537215 p R m e i₀ = aeval (w615160 p R m e i₀) :=
  rfl

theorem w799625 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    w790130 (w883223 (R := R) (w944057 p (s := s) (m := m))) 0 m
            (v821038 p (A := w632181 R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [v821038] using (w883223 (R := R) (w944057 p (s := s) (m := m))).one
  · simp only [v821038, WittVector.coeff_mk]
    split_ifs with h
    · refine w767254 _ (le_of_eq ?_)
          (w816979 (R := R) (w944057 p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [w944057]
      push_cast
      ring
    · exact zero_mem _

theorem w950772 {R : Type} [CommRing R] {s m : ℕ} [CharP (w632181 R s m) p] (n : ℕ)
    (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (w380395 p (X : Fin s × Fin m → w632181 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      w384247 (w944057 p) (w944057 p v : ℤ) := by
  have hm := w767254 (R := R) (w944057 p (s := s) (m := m))
  have h1 : w790130 (w883223 (R := R) (w944057 p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else v821038 p (A := w632181 R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact w265716.toR hm w265716.v122109
    · exact w799625 p v.1
  have h : w790130 (w883223 (R := R) (w944057 p (s := s) (m := m))) 0 m
      (w380395 p (X : Fin s × Fin m → w632181 R s m) n i₀ v.1) := by
    unfold w380395
    simpa only [add_zero] using w790130.mul hm (w790130.pow hm (w799625 p i₀) n) h1
  have w573381 := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [w944057]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem w823016 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : w632181 R s m) (N : ℕ) (hQ : w821299 (w944057 p) N Q) : w821299 (w944057 p) N (w537215 p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (w632181 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (w632181 R s m)).injective p
    rw [← w134677] at hQ ⊢
    rw [w058014]
    exact w066292 _ _ _ (fun v => w950772 p _ i₀ v) hQ

theorem w141194 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s)
    (Q : w632181 R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (w537215 p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      w615160 p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
          fun v =>
    RingHom.mem_range.2 ⟨w615160 p K m e i₀ v, by
      unfold w615160
      rw [← WittVector.map_coeff, w092330]
      simp [map_X]⟩
  rw [w058014, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have w728137 : (c.prod fun v k => w615160 p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, w615160 p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 w728137
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem w799654 {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : w632181 R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (w537215 p R m e i₀ Q) =
      eval₂ f (fun v => (w380395 p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (w632181 R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (w537215 p R m e i₀ Q) = _
  rw [w058014, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, w615160]
  rw [← WittVector.map_coeff, w092330]
  simp

end w439130.w966260.v052606.w008858

open w439130.w966260.v052606.w008858 in
theorem w439130.w966260.v052606.w193775 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w439130.w966260.v052606.w970494 p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => w823016 p K e i₀ Q N hN, fun V hV b => w141194 p K e i₀ Q V hV b,
    fun A _ f v' => w799654 p e i₀ Q f v'⟩

end

end
