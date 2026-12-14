import P.M80580
import P.M19514

section

noncomputable section
namespace w439130.w966260.w738162.w442163
open MvPolynomial w548559 w439130.w966260.v052606 w439130.w966260.v052606.w008858

variable (p : ℕ) [Fact p.Prime]

abbrev w597187 (s m : ℕ) := Option (Fin s) × Fin m

def w668647 {s m : ℕ} (v : w597187 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def w182446 {s m : ℕ} (v : w597187 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def w918226 {A : Type} [CommRing A] {s m : ℕ} (y : w597187 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  v821038 p 1 (fun j => y (none, j)) ^ n * v821038 p 1 (fun j => y (some i, j))

def w762119 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (w597187 s m) R :=
  (w918226 p (X : w597187 s m → MvPolynomial (w597187 s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def w652437 (R : Type) [CommRing R] {s m : ℕ} : w597187 s m → MvPolynomial (w650207 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def w003594 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : w597187 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def w721808 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : w632181 R s m) :
    MvPolynomial (w650207 s m) R :=
  ∑ b ∈ (aeval (w762119 p R e) q).support, C ((aeval (w762119 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (w182446 p) b) * ∏ v ∈ b.support,
        w652437 p R v ^ b v

theorem w583058 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (v821038 p x₀ y).coeff 0 = x₀ := by
  simp [v821038]

theorem w076143 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (v821038 p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [v821038, h]

theorem w332148 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem w460992 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : w597187 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (w918226 p y n i) =
        w918226 p (fun v => g (y v)) n i := by
  simp [w918226, w345637]

theorem w833543 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    w790130 (w883223 (R := R) (w668647 p (s := s) (m := m))) 0 m
      (v821038 p (A := MvPolynomial (w597187 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [v821038] using (w883223 (R := R) (w668647 p (s := s) (m := m))).one
  · simp only [v821038, WittVector.coeff_mk]
    split_ifs with h
    · refine w767254 _ (le_of_eq ?_)
          (w816979 (R := R) (w668647 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [w668647]
      push_cast
      ring
    · exact zero_mem _

theorem w741450 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (w597187 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : w762119 p R e v ∈ w384247 (w668647 p) (w944057 p v : ℤ) := by
  have hm := w767254 (R := R) (w668647 p (s := s) (m := m))
  have h : w790130 (w883223 (R := R) (w668647 p (s := s) (m := m))) 0 m
      (w918226 p (X : w597187 s m → MvPolynomial (w597187 s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold w918226
    simpa only [add_zero] using
      w790130.mul hm (w790130.pow hm (w833543 p none) _) (w833543 p (some v.1))
  have w573381 := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [w944057]
  push_cast
  ring

theorem w861456 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : w632181 R s m) (hq : w821299 (w944057 p) W q) :
        w821299 (w668647 p) W (aeval (w762119 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (w597187 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (w597187 s m) R)).injective p
    rw [← w134677] at hq ⊢
    exact w066292 _ _ _ (fun v => w741450 p e v) hq

theorem w952101 {s m : ℕ} (b : w597187 s m →₀ ℕ) :
    Finsupp.weight (w182446 p) b ≤ Finsupp.weight (w668647 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, w182446, w668647]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem w958029 {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem w942708 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : w632181 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : w597187 s m →₀ ℕ) :
    (aeval (w762119 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      w762119 p R e v ∈ (MvPolynomial.map (σ := w597187 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨w762119 p K e v, by
      unfold w762119
      rw [← WittVector.map_coeff, w460992]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have w728137 : (c.prod fun v k => w762119 p R e v ^ k) ∈
      (MvPolynomial.map (σ := w597187 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, w762119 p R e v ^ c v) ∈ _)
  exact w958029 V (hq c) w728137 b

theorem w624246 {R : Type} [CommRing R] {s m : ℕ} (v : w597187 s m) :
    w652437 p R v ∈ w384247 (w112940 p) ((2 * w182446 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine w767254 _ (Nat.cast_le.2 ?_)
        (w816979 (R := R) (w112940 p) (Sum.inl (none, j.succ)))
    simp only [w112940, w182446, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (w883223 (R := R) (w112940 p (s := s) (m := m))).mul
      (w797579 (w883223 (R := R) (w112940 p (s := s) (m := m)))
        (w816979 (R := R) (w112940 p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (w816979 (R := R) (w112940 p) (Sum.inl (some i, j.succ)))
    refine w767254 _ (le_of_eq ?_) h
    simp only [w112940, w182446, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem w441841 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : w632181 R s m) (hq : w821299 (w944057 p) W q) :
        w821299 (w112940 p) (2 * W) (w721808 p R W e q) := by
  classical
  have hq'' := w861456 p K e q hq
  rw [← w134677]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (w182446 p) b ≤ W := (w952101 p b).trans (hq'' b hb)
  have hG := w756350 (fun v => 2 * w182446 p v) (w112940 p) (w652437 p R)
      (w624246 p) b
  rw [Finsupp.prod] at hG
  have h := (w883223 (w112940 p)).mul ((w883223 (w112940 p)).mul
    (w734590 (w112940 p) ((aeval (w762119 p R e) q).coeff b))
    (w797579 (w883223 (w112940 p))
        (w816979 (R := R) (w112940 p) (Sum.inl (none, 0) : w650207 s m))
      (W - Finsupp.weight (w182446 p) b))) hG
  refine w767254 (w112940 p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * w182446 p v) b = 2 * Finsupp.weight (w182446 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : w112940 p (Sum.inl (none, 0) : w650207 s m) = 1 := by simp [w112940]
  have w159720 : (Finsupp.weight (w182446 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem w687819 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : w632181 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : w650207 s m →₀ ℕ) :
    (w721808 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : w650207 s m,
      (X v : MvPolynomial (w650207 s m) R) ∈
          (MvPolynomial.map (σ := w650207 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : w597187 s m,
      w652437 p R v ∈ (MvPolynomial.map (σ := w650207 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [w652437]
      exact hX _
    · simp only [w652437]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [w721808, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact w958029 V (w942708 p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem w776651 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : w632181 R s m)
    (f : R →+* A) (y : w597187 s m → A) :
    eval₂ f y (aeval (w762119 p R e) q) =
      eval₂ f (fun v => (w918226 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (w597187 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (w762119 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, w762119]
  rw [← WittVector.map_coeff, w460992]
  simp

theorem w794113 {A : Type} [CommRing A] {x₀ x' u₀ w060660 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * w060660 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * w060660) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem w373296 {A : Type} [CommRing A] [CharP A p] (w003307 : v704209 p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (w918226 p (w003594 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (v821038 p 1 fun j =>
      w003594 p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [w548559.w763967]
    intro j hj
    rw [w548559.w704070]
    rcases j with _ | j
    · rw [w583058, pow_zero, pow_one]
      linear_combination -ha
    · rw [w076143 p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (v821038 p 1 fun j => w003594 p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [w548559.w763967]
    intro j hj
    rw [w548559.w704070]
    rcases j with _ | j
    · rw [w583058, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [w076143 p _ _ (by omega : j < m)]
      rfl
  have w592256 : WittVector.truncate (m + 1)
      (w918226 p (w003594 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [w918226, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, w332148, w332148] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      w794113 (hx i) ha (ht i) h0
  rw [w548559.w763967.1 w592256 n hn, ← hc,
      ← w003307 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    w548559.w704070]

theorem w806126 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : w597187 s m) :
    w617962 p (m := m) u u' t (Sum.inl (none, 0)) ^ w182446 p v * w003594 p u u' a
        (fun i => t i * a) v =
      eval₂ f (w617962 p u u' t) (w652437 p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [w652437, w003594, w182446, eval₂_X, w617962, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [w652437, w003594, w182446, eval₂_mul, eval₂_pow, eval₂_X, w617962, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end w439130.w966260.w738162.w442163

open MvPolynomial w439130.w966260.w738162.w442163 in
theorem w439130.w966260.w738162.w338110 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w439130.w966260.w738162.w016976 p K := by
  intro p _ K _ _ w003307 w815617 R _ _ s m W V q hV hW e
  unfold w439130.w966260.w738162.w735239
  refine ⟨w721808 p R W e q, w687819 p e q V hV, w441841 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : w439130.w966260.w738162.w617962 p u u' t (Sum.inl (none, 0) : w439130.w966260.w738162.w650207 s m) =
      u.coeff 0 := by
    simp [w439130.w966260.w738162.w617962]
  have key := w815617 R A (w597187 s m) (w439130.w966260.w738162.w650207 s m) f.toRingHom (w182446 p) W
    (aeval (w762119 p R e) q) (w003594 p u u' a fun i => t i * a) (w652437 p R)
        (w439130.w966260.w738162.w617962 p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (w952101 p b).trans (w861456 p K e q hW b hb))
    (w806126 p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [w721808]
  refine Eq.trans ?_ key
  rw [w776651]
  congr 2
  funext v
  rw [w373296 p w003307 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
