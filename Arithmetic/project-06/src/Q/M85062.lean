module
public import Q.M28486
public import Q.M57844
public import Q.M49862

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w992120

def w441847 (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def v602423 {n m : ℕ} (a : v174850 n m) : V n →₀ ℕ :=
  Finsupp.embDomain (w441847 n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem w624309 : Function.Injective (v602423 (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

theorem w015062 (a : v174850 n m) (v : Fin n × Fin (m + 1)) : v602423 a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (w441847 n m) _ v).trans (by simp)

theorem w862201 (w : V n → ℕ) (a : v174850 n m) : Finsupp.weight w (v602423 a) = a.wt w := by
  rw [Finsupp.weight_apply, v602423, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [v174850.wt, smul_eq_mul]
  rfl

theorem w513030 {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : v174850 n m, v602423 a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact w015062 (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [v602423, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, w573381⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd w573381
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

theorem w293948 {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : v174850 n m, v602423 a = d :=
  w513030 fun v w573381 => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, w573381⟩))

theorem w683020 (a : v174850 n m) (i : Fin n) : a.wt (w579066 i) = a (i, 0) := by
  rw [v174850.wt, Fintype.sum_eq_single (i, 0)]
  · simp [w579066]
  · intro v w573381
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply w573381; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [w579066, this]

theorem w680238 (p : ℕ) (a : v174850 n m) : a.wt (w765952 p) = ∑ i, a.wt (w587820 p i) := by
  simp only [v174850.wt, w765952, w587820]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem w408529 {k : Type*} [CommRing k] (w : V n → ℕ) (a : v174850 n m) :
    w821299 w (a.wt w) (monomial (v602423 a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), w862201]

section Poly
variable {k : Type*} [CommRing k]

def v185148 (u : v174850 n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (v602423 a) (u a)

theorem w241109 (u : v174850 n m →₀ k) (a : v174850 n m) : AddMonoidAlgebra.coeff (v185148 u) (v602423 a) = u a := by
  classical
  rw [v185148, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (w624309 h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem w284890 {u : v174850 n m →₀ k} (hu : u ≠ 0) : v185148 u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← w241109 u a, h]
  simp

theorem w087870 (u : v174850 n m →₀ k) : v185148 u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v w573381
  obtain ⟨d, hd, w573381⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 w573381)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), v602423, Finsupp.support_embDomain,
    Finset.mem_map] at w573381
  obtain ⟨w, _, rfl⟩ := w573381
  exact Nat.le_of_lt_succ w.2.2

theorem w580403 (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : v174850 n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (v185148 u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (v602423 a) 1)) d := by
  rw [v185148, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (v602423 a) (u a) = u a • monomial (v602423 a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

end Poly

section w895908
variable (p n m l c T : ℕ)

abbrev w714813 := Σ i : Fin n, {a : v174850 n m // a.wt (w587820 p i) < l * T}
abbrev w088129 := Σ i : Fin n, {a : v174850 n m // (l + c) * T < a.wt (w587820 p i)}
abbrev w523937 := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : v174850 n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (w961203 p i0)}
abbrev w895908 := w714813 p n m l T ⊕ w088129 p n m l c T ⊕ w523937 p n m l c T

def w499190 : w895908 p n m l c T → ℕ
  | .inl x => x.2.1.wt (w544706 p)
  | .inr (.inl x) => x.2.1.wt (w544706 p)
  | .inr (.inr x) => x.2.2.1.wt (w246166 p)

def v152324 [Fact p.Prime] {k : Type*} [CommRing k] (w808137 : Matrix (Fin n) (Fin n) (WittVector p k)) :
    w895908 p n m l c T → v174850 n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (v089970 w808137 (w317477 p k)) (monomial (v602423 a') 1)) (v602423 x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (v089970 w808137 (w317477 p k)) (monomial (v602423 a') 1)) (v602423 x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (v089970 w808137 (w667821 p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (v602423 a') 1)) (v602423 x.2.2.1)

theorem v200928 (x : ℝ≥0∞) (w : V n → ℕ) (P : v174850 n m → Prop) :
    ∑' a : {a : v174850 n m // P a}, x ^ a.1.wt w = v296260 x w P := by
  rw [v296260]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)

theorem w990455 (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × w895908 p n m l c T, x ^ w499190 p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, v296260 (m := m) x (w544706 p) (fun a => a.wt (w587820 p i) < l * T)
        + ∑ i : Fin n, v296260 (m := m) x (w544706 p) (fun a => (l + c) * T < a.wt (w587820 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, v296260 (m := m) x (w246166 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (w961203 p i0))) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => v200928 n m x (w544706 p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => v200928 n m x (w544706 p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => v200928 n m x (w246166 p) _

end w895908

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem w648972 (w808137 : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : w895908 p n m l c T)
    (a' : v174850 n m) (h : v152324 p n m l c T w808137 cc a' ≠ 0) : w499190 p n m l c T cc ≤ a'.wt (w544706 p) := by
  rcases cc with x | x | x
  · have := w287211 w808137 (w408529 (k := k) (w544706 p) a') _ (mem_support_iff.2 h)
    rwa [w862201] at this
  · have := w287211 w808137 (w408529 (k := k) (w544706 p) a') _ (mem_support_iff.2 h)
    rwa [w862201] at this
  · have := w839638 w808137 x.1 x.2.1 (w408529 (k := k) (w544706 p) a') _ (mem_support_iff.2 h)
    rwa [w862201] at this

variable {w808137 : Matrix (Fin n) (Fin n) (WittVector p k)} {u : v174850 n m →₀ k}

theorem w920545 (hu : ∀ cc, (u.sum fun a t => t * v152324 p n m l c T w808137 cc a) = 0) (i : Fin n) :
    w821299 (w587820 p i) ((l + c) * T) (ev k (v089970 w808137 (w317477 p k)) (v185148 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := w293948 (w548073 (w841167 m) w808137 (w087870 u)) hd
  rw [w862201]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [w580403]
  exact hu (.inr (.inl ⟨i, a, h⟩))

theorem w478423 (hu : ∀ cc, (u.sum fun a t => t * v152324 p n m l c T w808137 cc a) = 0) (i : Fin n) :
    w423888 (w587820 p i) (l * T) (ev k (v089970 w808137 (w317477 p k)) (v185148 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := w293948 (w548073 (w841167 m) w808137 (w087870 u)) hd
  rw [w862201]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [w580403]
  exact hu (.inl ⟨i, a, h⟩)

theorem w195994 (hu : ∀ cc, (u.sum fun a t => t * v152324 p n m l c T w808137 cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    w821299 (w961203 p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (v089970 w808137 (w667821 p e i0 (X : V n → MvPolynomial (V n) k))) (v185148 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    w293948 (w548073 (w578063 m e i0) w808137 (w087870 u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := w845383 w808137 e i0 i (w478423 hu i) _ hd
    rwa [w862201, w683020] at this
  rw [w862201]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [w580403]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

end Main

end w992120

open w992120 in
theorem w019377 (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, v052606 B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := v655071 n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := w701961 (A := v174850 n m) (C := Option (Fin q) × w895908 p n m l c T)
    (k := k) (fun a => a.wt (w544706 p)) (fun cc => w499190 p n m l c T cc.2) hx0 hx1
    (by rw [w990455]; simpa [v296260] using hx)
    (fun cc a' => v152324 p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => w648972 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * v152324 p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * v152324 p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨v185148 u, w284890 hu0, w087870 u, ?_, fun b i => w920545 (hsome b) i,
    fun b e i0 i => w845383 (B' b) e i0 i (w478423 (hsome b) i),
    fun b e i0 => w195994 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := w293948 (w087870 u) hd
  have w974735 : ∀ i, a.wt (w587820 p i) ≤ (l + c) * T := fun i => by
    have := w920545 hnone i (v602423 a) (by rwa [v834731, w323136])
    rwa [w862201] at this
  rw [w862201, w680238]
  calc ∑ i, a.wt (w587820 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => w974735 i
    _ = n * ((l + c) * T) := by simp

end w548559
