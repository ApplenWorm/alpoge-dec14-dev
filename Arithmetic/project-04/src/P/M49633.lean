module
public import P.M14627

@[expose] public section

noncomputable section
namespace w439130.w966260.v052606
open MvPolynomial w548559

namespace w090059

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w585398 {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem w992719 (Φ : w943908 K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem w147286 {σ : Type} [Fintype σ] (Φ : w943908 K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : w733208 p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [w733208, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have w728137 : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using w992719 Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (w728137 Finset.univ))

theorem w071838 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (w059637 p K z Q).coeff 0 = f (w733208 p K w Q) := by
  change WittVector.constantCoeff (w059637 p K z Q) = f.toRingHom (w733208 p K w Q)
  rw [w059637, eval₂_comp_left, w733208, eval₂_comp_left]
  congr 1
  · ext c
    simp [w220534, WittVector.map_coeff]
  · funext i; simp [hz]

theorem w174741 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (w059637 p K z Q) = w059637 p K (fun i => WittVector.map φ (z i)) Q := by
  rw [w059637, eval₂_comp_left, w059637]
  congr 1
  ext c n
  simp [w220534, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def w585940 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def w581790 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def w175993 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : w632181 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : w943908 K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def w303274 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → w632181 R s m) :
    Option (Fin s) → WittVector p (w632181 R s m) :=
  fun o => o.elim (w585940 p (C y) (w581790 n v)) fun i => w585940 p (C (ξ i)) (w581790 n (w175993 m R i))

def w465624 (E : v883623 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def w608930 (E : v883623 p K Φ g y ξ) (n : ℕ) (v : ℕ → w632181 R s m) : w632181 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (w465624 p E (some i) ^ p ^ (n + 1)) * w175993 m R i n +
    (w059637 p K (w303274 p m y ξ n v) E.P).coeff (n + 1))

def w666598 (E : v883623 p K Φ g y ξ) : ℕ → ℕ → w632181 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then w608930 p m E n (w666598 E n) else w666598 E n k

def w202215 (E : v883623 p K Φ g y ξ) (k : ℕ) : w632181 R s m := w666598 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem w250781 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (w585940 p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem w121448 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (w585940 p x₀ v).coeff (k + 1) = v k := rfl

theorem w925941 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : w581790 n (w581790 n v) = w581790 n v := by
  funext k; simp only [w581790]; split_ifs <;> rfl

theorem w453204 (E : v883623 p K Φ g y ξ) (n : ℕ) (v : ℕ → w632181 R s m) :
    w608930 p m E n (w581790 n v) = w608930 p m E n v := by
  have e : w303274 p m y ξ n (w581790 n v) = w303274 p m y ξ n v := by
    funext o; simp only [w303274, w925941]
  simp only [w608930, e]

theorem w767391 (E : v883623 p K Φ g y ξ) (n : ℕ) : w666598 p m E n = w581790 n (w202215 p m E) := by
  induction n with
  | zero => funext k; simp [w666598, w581790]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [w666598, w581790, w202215]
    · have e : w666598 p m E (n + 1) k = w666598 p m E n k := by simp [w666598, hk]
      rw [e, ih]; simp only [w581790]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem w234163 (E : v883623 p K Φ g y ξ) (n : ℕ) : w202215 p m E n = w608930 p m E n (w202215 p m E) := by
  have e : w202215 p m E n = w608930 p m E n (w666598 p m E n) := by simp [w202215, w666598]
  rw [e, w767391, w453204]

theorem w935169 [CharP K p] (hTop : w568536 p) (E : v883623 p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (w059637 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (w202215 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : w632181 R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have w744408 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have w285175 : ∀ c, φ (algebraMap K (w632181 R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, w744408]; exact f.commutes c
  have w249483 : ∀ i n, n < m → φ (w175993 m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [w175993, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have w592256 : ∀ o, v463352.v159054 k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (w303274 p m y ξ k (w202215 p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [v463352.v159054, WittVector.map_coeff, w303274, w250781, hY, w744408]
      · simp only [v463352.v159054, WittVector.coeff_mk, WittVector.map_coeff, w303274, Option.elim, w121448, w581790]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [v463352.v159054, WittVector.map_coeff, w303274, w250781, hx, w744408]
      · simp only [v463352.v159054, WittVector.coeff_mk, WittVector.map_coeff, w303274, Option.elim, w121448, w581790]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, w249483 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (w220534 p K A) (fun o => o.elim Y x) E.P k
    change (w059637 p K _ E.P).coeff (k + 1) = ∑ o, (w059637 p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (w059637 p K (fun o => v463352.v159054 k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext w592256, ← w174741 φ w285175, WittVector.map_coeff, Fintype.sum_option] at hT
    have w378092 : ∀ o, (w059637 p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (w465624 p E o) :=
      fun o => w071838 f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [w378092, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (w465624 p E none) = 1 := by rw [← map_mul, w465624, E.hu, map_one]
    change Y.coeff (k + 1) = φ (w202215 p m E k)
    rw [w234163, w608930, map_mul, map_neg, w744408, map_add, map_sum]
    simp only [map_mul, w744408, map_pow, w249483 _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (w465624 p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : w560912 S}

omit [Fact p.Prime] in
theorem w169463 (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : w403795 p Φ α γ m a) : w403795 p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem w791119 (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + w585940 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [w250781]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), w121448, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem w997854 (hW : w048226 p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : w403795 p Φ α γ m a) (hb : w403795 p Φ α δ m b) : w403795 p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem w843070 (hW : w048226 p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, w403795 p Φ α γ m (a i)) : w403795 p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem w794014 (hW : w048226 p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, w403795 p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem w473871 (hW : w048226 p) (hT : w738273) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, w403795 p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, w403795 p Φ α κ m (a i)) (hh : ∀ i, w403795 p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    w403795 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      w403795 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, w536209, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P w536209 (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section w767491
variable {m g : ℕ} {Φ : w943908 K R s H} {y : R} {ξ : Fin s → R}

theorem w945301 [CharP (w632181 R s m) p] (hW : w048226 p) (w060663 : w738273)
    (E : v883623 p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : w560912 (w632181 R s m)} (hΨ : Monotone Ψ.F)
    (w800569 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (w563723 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, w202215 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (w059637 p K (w303274 p m y ξ j (w202215 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := w303274 p m y ξ j (w202215 p m E) with w080598
  set a : Option (Fin s) → WittVector p (w632181 R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with w692773
  set h : Option (Fin s) → WittVector p (w632181 R s m) := fun o => w585940 p 0 (fun k => (z o).coeff (k + 1))
    with w730680
  have hz : z = a + h := funext fun o => (w791119 (z o)).symm
  have w333658 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with w357142
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, w403795 p Ψ α' 0 m (w220534 p K (w632181 R s m) x) := by
    intro α' x k _
    rw [w220534, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (w800569 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, w403795 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [w692773, WittVector.teichmuller_coeff_zero, w333658]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using w800569 1 _ this
    · rw [w692773, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, w403795 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [w730680, w121448]
    rcases o with _ | i
    · change w581790 j (w202215 p m E) k ∈ _
      simp only [w581790]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change w581790 j (w175993 m R i) k ∈ _
      simp only [w581790]
      split_ifs with hkj
      · have hX := w563723 (i, ⟨k, by omega⟩)
        rw [show w175993 m R i k = X (i, ⟨k, by omega⟩) by simp [w175993, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ w549586 g E.i₀ i := by
          unfold w549586; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have w190862 : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [w730680, w121448]
    rcases o with _ | i
    · change w581790 j (w202215 p m E) j = 0; simp [w581790]
    · change w581790 j (w175993 m R i) j = 0; simp [w581790]
  have w676923 : E.P.totalDegree ≤ g := E.deg.le
  have w795580 : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (w585398 o E.P).trans w676923
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      w265716 Ψ (g : ℤ) m (w059637 p K a Q) := by
    intro Q hQ k hk
    have := (w473871 hW w060663 hΨ (α := 0) (w220534 p K (w632181 R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [w059637] using this
  have hball := (hW (w632181 R s m) Ψ α m hΨ).2.1
  have w184068 : (w059637 p K a E.P).coeff 0 = 0 := by
    rw [w071838 (IsScalarTower.toAlgHom K R (w632181 R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [w692773, w333658, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : w403795 p Ψ α ((g : ℤ) - α) m (w059637 p K a E.P) := (hball _ _ (hI _ w676923)).2 w184068
  set b : Option (Fin s) → WittVector p (w632181 R s m) := fun o => w059637 p K a (pderiv o E.P) with w860044
  set tb : Option (Fin s) → WittVector p (w632181 R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with w091315
  set vb : Option (Fin s) → WittVector p (w632181 R s m) := fun o => w585940 p 0 (fun k => (b o).coeff (k + 1))
    with w314789
  have w802162 : ∀ o, w403795 p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [w091315] using hI _ (w795580 o) 0 (Nat.zero_le _)
    · rw [w091315, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, w403795 p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [w314789, w121448]; exact hI _ (w795580 o) (k + 1) hk
  have hR := (w473871 hW w060663 hΨ (α := α) (w220534 p K (w632181 R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P w676923).2
  have hsplit : w059637 p K z E.P = w059637 p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (w220534 p K (w632181 R s m)) (a + h) E.P - eval₂ (w220534 p K (w632181 R s m)) a E.P -
        ∑ o, eval₂ (w220534 p K (w632181 R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (w220534 p K (w632181 R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (w791119 (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [w059637]
    abel
  rw [hsplit]
  have w857782 : w403795 p Ψ α (g : ℤ) m (w059637 p K a E.P) := w169463 hΨ (by linarith) hPa
  have w944431 : w403795 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    w843070 hW hΨ _ fun o _ => w997854 hW hΨ (w802162 o) (hh o)
  have w828013 : w403795 p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    w843070 hW hΨ _ fun o _ => w997854 hW hΨ (hvb o) (hh o)
  have c1 : (w059637 p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine w794014 hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => w997854 hW hΨ (w802162 o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [w091315, w704070, w190862, mul_zero]; exact zero_mem _
  have w915672 : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    w794014 hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => w997854 hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (w997854 hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have w905775 := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have w216720 := w169463 hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := w794014 hW hΨ (Finset.univ : Finset (Fin 4)) ![w059637 p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (w220534 p K (w632181 R s m)) (a + h) E.P - eval₂ (w220534 p K (w632181 R s m)) a E.P -
        ∑ o, eval₂ (w220534 p K (w632181 R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact w857782
        · exact w169463 hΨ (by push_cast; linarith) w944431
        · exact w169463 hΨ (by push_cast; linarith) w828013
        · exact w216720)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact w915672
        · exact w905775)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem w478965 [CharP (w632181 R s m) p] (hW : w048226 p) (w060663 : w738273)
    (E : v883623 p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : w560912 (w632181 R s m)} (hΨ : Monotone Ψ.F)
    (w800569 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (w563723 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * w202215 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      w202215 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := w945301 hW w060663 E hα hΨ w800569 w563723 hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have w721173 : ∀ o, w465624 p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := w585398 o E.P; have := E.deg; omega) (w147286 Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (w721173 (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have w344452 : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [v883623.M']; linear_combination (-E.u') * this
  have w432643 : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [v883623.M, v883623.M']
    linear_combination (E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with w072005
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (w465624 p E (some i) ^ q) * w175993 m R i j
  set T := (w059637 p K (w303274 p m y ξ j (w202215 p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * w202215 p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [w234163, w608930, ← w344452, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := w563723 (i, ⟨j, hj⟩)
    rw [show w175993 m R i j = X (i, ⟨j, hj⟩) by simp [w175993, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * w465624 p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [w465624]; linear_combination -this
      rw [h1]
      have hC := w800569 _ _ (w992719 Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [w549586]
    · have hC := w800569 _ _ (w992719 Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (w721173 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [w549586, ite_eq_right hi, w072005]; push_cast; ring
  have w000959 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := w800569 _ _ (w992719 Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [w072005]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * w202215 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS w000959
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : w202215 p m E j = C (E.M ^ q) * (C (E.M' ^ q) * w202215 p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, w432643, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (w800569 _ _ (w992719 Φ hM q)) h1)
  rw [w072005]; push_cast; ring

end w767491

end w090059

open w090059 in
theorem w013944 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : w090059 p K := by
  intro hW w060663 hTop w677089 s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => w202215 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    w935169 hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, w434792, hΨ, w800569, w563723⟩ := w677089 s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (w632181 R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (w632181 R s m) p := charP_of_injective_algebraMap (algebraMap K (w632181 R s m)).injective p
  exact (hΨ _ _).1 (w478965 hW w060663 E hα w434792 w800569 w563723 hg j j.isLt).1

end w439130.w966260.v052606
