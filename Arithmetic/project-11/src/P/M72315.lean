import P.M02608
import P.M05823

noncomputable section

namespace w403962.w506519

open MvPolynomial w548559

theorem w585398 {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H : ℕ}

omit [CharP K p] in
theorem w071838 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (z : σ → WittVector p A) (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i))
    (Q : MvPolynomial σ (WittVector p K)) :
    (w759676.w761600 p K z Q).coeff 0 = f (w759676.w474016 p K w Q) := by
  change WittVector.constantCoeff (w759676.w761600 p K z Q) = f.toRingHom
      (w759676.w474016 p K w Q)
  rw [w759676.w761600, eval₂_comp_left, w759676.w474016, eval₂_comp_left]
  congr 1
  · ext c
    simp [w220534, WittVector.map_coeff]
  · funext i
    simp [hz]

omit [CharP K p] in
private theorem w174741 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (w759676.w761600 p K z Q) = w759676.w761600 p K
        (fun i => WittVector.map φ (z i)) Q := by
  rw [w759676.w761600, eval₂_comp_left, w759676.w761600]
  congr 1
  ext c n
  simp [w220534, WittVector.map_coeff, hφ]

variable (p) (m : ℕ)

def w585940 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def w581790 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def w175993 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : w759676.w049458 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : w759676.w440855 K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def w303274 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → w759676.w049458 R s m) :
    Option (Fin s) → WittVector p (w759676.w049458 R s m) :=
  fun o => o.elim (w585940 p (C y) (w581790 n v)) fun i =>
    w585940 p (C (ξ i)) (w581790 n (w175993 m R i))

def w465624 (E : w759676.w727860 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  w759676.w474016 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def w608930 (E : w759676.w727860 p K Φ g y ξ) (n : ℕ) (v : ℕ → w759676.w049458 R s m) :
    w759676.w049458 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (w465624 p E (some i) ^ p ^ (n + 1)) * w175993 m R i n +
    (w759676.w761600 p K (w303274 p m y ξ n v) E.P).coeff (n + 1))

def w666598 (E : w759676.w727860 p K Φ g y ξ) : ℕ → ℕ → w759676.w049458 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then w608930 p m E n (w666598 E n) else w666598 E n k

def w202215 (E : w759676.w727860 p K Φ g y ξ) (k : ℕ) : w759676.w049458 R s m :=
  w666598 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem w250781 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) :
    (w585940 p x₀ v).coeff 0 = x₀ :=
  rfl

omit [Fact p.Prime] in
theorem w121448 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (w585940 p x₀ v).coeff (k + 1) = v k :=
  rfl

private theorem w925941 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) :
    w581790 n (w581790 n v) = w581790 n v := by
  funext k
  simp only [w581790]
  split_ifs <;> rfl

omit [CharP K p] in
private theorem w453204 (E : w759676.w727860 p K Φ g y ξ) (n : ℕ)
    (v : ℕ → w759676.w049458 R s m) :
    w608930 p m E n (w581790 n v) = w608930 p m E n v := by
  have e : w303274 p m y ξ n (w581790 n v) = w303274 p m y ξ n v := by
    funext o
    simp only [w303274, w925941]
  simp only [w608930, e]

omit [CharP K p] in
private theorem w767391 (E : w759676.w727860 p K Φ g y ξ) (n : ℕ) :
    w666598 p m E n = w581790 n (w202215 p m E) := by
  induction n with
  | zero => funext k; simp [w666598, w581790]
  | succ n ih =>
    funext k
    rcases lt_trichotomy k n with h | rfl | h
    · simp [w666598, ih, w581790, h, h.ne, h.trans n.lt_succ_self]
    · simp [w666598, w581790, w202215]
    · simp [w666598, ih, w581790, h.ne', show ¬k < n by omega, show ¬k < n + 1 by omega]

omit [CharP K p] in
theorem w234163 (E : w759676.w727860 p K Φ g y ξ) (n : ℕ) :
    w202215 p m E n = w608930 p m E n (w202215 p m E) := by
  rw [← w453204, ← w767391]
  simp [w202215, w666598]

theorem w935169 (E : w759676.w727860 p K Φ g y ξ) {A : Type} [CommRing A]
    [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m,
      (w759676.w761600 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (w202215 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros
    exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set z : Option (Fin s) → WittVector p A := fun o => o.elim Y x
  set φ : w759676.w049458 R s m →+* A :=
    eval₂Hom f.toRingHom fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)
  have w744408 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have w285175 : ∀ c, φ (algebraMap K (w759676.w049458 R s m) c) = algebraMap K A c := by
    intro c
    rw [MvPolynomial.algebraMap_apply, w744408]
    exact f.commutes c
  have w249483 : ∀ i n, n < m → φ (w175993 m R i n) = (x i).coeff (n + 1) := by
    intro i n h
    simp [w175993, h, φ]
  have w784412 : ∀ o, (w759676.w761600 p K z (pderiv o E.P)).coeff 0 = f (w465624 p E o) :=
    fun o => w071838 f _ _ (by rintro (_ | i) <;> simp [z, hY, hx]) _
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih (by omega) k hk
    have w592256 : ∀ o, v463352.v159054 k (z o) = WittVector.map φ (w303274 p m y ξ k (w202215 p m E) o) := by
      rintro (_ | i) <;> ext (_ | j)
      · simp [z, v463352.v159054, WittVector.map_coeff, w303274, w250781, hY, w744408]
      · simp only [z, v463352.v159054, WittVector.coeff_mk, WittVector.map_coeff, w303274, Option.elim,
          w121448, w581790]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih (by omega) j h]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [z, v463352.v159054, WittVector.map_coeff, w303274, w250781, hx, w744408]
      · simp only [z, v463352.v159054, WittVector.coeff_mk, WittVector.map_coeff, w303274, Option.elim,
          w121448, w581790]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, w249483 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := w403962.w416825 p (w220534 p K A) z E.P k
    change (w759676.w761600 p K z E.P).coeff (k + 1) =
      ∑ o, (w759676.w761600 p K z (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * (z o).coeff (k + 1) +
        (w759676.w761600 p K (fun o => v463352.v159054 k (z o)) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext w592256, ← w174741 φ w285175, WittVector.map_coeff, Fintype.sum_option] at hT
    simp only [w784412, z, Option.elim_none, Option.elim_some] at hT
    have hu : (f E.u * f (w465624 p E none)) ^ p ^ (k + 1) = 1 := by
      rw [← map_mul, w465624, E.w625676, map_one, one_pow]
    change Y.coeff (k + 1) = φ (w202215 p m E k)
    rw [w234163, w608930]
    simp only [map_mul, map_neg, map_add, map_sum, map_pow, w744408, w249483 _ _ (show k < m by omega)]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hu

end w403962.w506519
