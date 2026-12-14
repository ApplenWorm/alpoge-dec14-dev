import P.M10167
import P.M79885

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w685179

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem w579604 {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w879107 (c : K) : (C c : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : v973332 dep => ω v.1.1 * w269440 p v)).le
  · exact absurd rfl ha

theorem w285005 {σ : Type} (s : Finset σ) (f : σ → v129527 K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ w271546 p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ w271546 p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w879107 (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact w294710 (w539713 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem w206469 {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → v129527 K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ w271546 p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ w271546 p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (w579604 (hP a ha) (w285005 _ _ _ _ fun v w573381 => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, w573381⟩

theorem w891024 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem w596396 (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (v129527 K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ w271546 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ w271546 p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ w271546 p dep K ω γ := by
  refine w206469 φ _ _ γ (fun v w573381 => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ w573381)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem w766811 (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (w439130.w966260.w451509.Loc.w176423 p δ ε) a : ℝ) := by
  rw [w891024]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w439130.w966260.w451509.Loc.w176423]
  push_cast
  ring

theorem w577835 (n : ℕ) :
    IsWeightedHomogeneous (w439130.w966260.w451509.Loc.w176423 p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine w439130.w966260.w451509.Loc.w200606 p
      (w439130.w966260.w451509.Loc.w176423 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := w439130.w966260.w451509.Loc.w601389 p 1 1 0 n
    have h1 := w439130.w966260.w451509.Loc.w601389 p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem w519390 (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (w439130.w966260.w451509.Loc.w176423 p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := w766811 (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

theorem w561240 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (v129527 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ w271546 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ w271546 p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ w271546 p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine w596396 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := w766811 (p := p) 1 0 a
  have e1 := w766811 (p := p) 0 1 a
  rw [w439130.w966260.w451509.Loc.w362952 p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [w439130.w966260.w451509.Loc.w362952 p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem w513258 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (v129527 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ w271546 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ w271546 p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ w271546 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact w596396 m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    w519390 m j a (w439130.w966260.w451509.Loc.w679742 p 1 j
        (mem_support_iff.1 ha)) lam mu

theorem w869346 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (v129527 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ w271546 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ w271546 p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ w271546 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact w596396 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    w519390 m j a (w577835 j (mem_support_iff.1 ha)) lam mu

theorem w652361 (m : ℕ) (c : v129527 K dep) (lam : ℝ) (hc : c ∈ w271546 p dep K ω (lam / p ^ m))
    (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ w271546 p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem w004563 (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* v129527 K dep) c).coeff j ∈ w271546 p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact w879107 _

theorem w825008 (v : v973332 dep) : (X v : v129527 K dep) ∈ w271546 p dep K ω (ω v.1.1 * w269440 p v) := by
  classical
  refine w606670.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [v957260, Finsupp.weight_apply]

theorem w605954 (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (w317477 p dep K l).coeff j ∈ w271546 p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (w317477 p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : v129527 K dep) := by
    simp only [w317477, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine w579604 (le_of_eq ?_) (w825008 _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end w685179

open w685179 in
theorem w363238 : w685179 := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨w561240 m j hj x y lam mu hx hy, w513258 m j hj x y lam mu hx hy,
        w869346 m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => w652361 m c lam hc j,
    fun c j => w004563 c j,
    fun l hl j hj => w605954 m l hl j hj⟩

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w453764

section w290419
variable {σ K : Type} [CommRing K]

def w112626 (w : σ → ℕ) : w548559.w560912 (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end w290419

theorem w911650 {S : Type} [CommRing S] (Φ : w548559.w560912 S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

theorem w656207 {S τ : Type} [CommRing S] (Φ : w548559.w560912 S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {w103486 : κ → ℕ} {K : Type} [CommRing K]

theorem w860551 (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp

theorem w579604 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : v129527 K dep} (h : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem w584432 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → v129527 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ w271546 p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ w271546 p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w860551 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact w294710 (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem w975539 {m : ℕ} (w578199 : ∀ l, dep l = m + 1) (a : v174850 dep) :
    v957260 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w269440, w578199, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem w560351 {m : ℕ} (w578199 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : w300491 p ι (v129527 K w103486))
    (hx : ∀ v : v973332 dep, (x v.1.1).coeff v.1.2 ∈ w271546 p w103486 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : v174850 dep) : ev K dep x (monomial a 1) ∈ w271546 p w103486 K ω' (Λ * v957260 p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, w975539 w578199, Finset.mul_sum]
  refine w584432 _ _ _ fun v _ => ?_
  convert w539713 (hx v) (a v) using 2
  ring

theorem w435199 {m : ℕ} (w578199 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : w300491 p ι (v129527 K w103486))
    (hx : ∀ v : v973332 dep, (x v.1.1).coeff v.1.2 ∈ w271546 p w103486 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K 1 γ) : ev K dep x Q ∈ w271546 p w103486 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (w579604 (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (w560351 w578199 x hx a))

end degrees

section w960936
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev w646525 : Type := v973332 (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def w479713 : w646525 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def w695577 : w646525 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def w291047 (j₀ : Fin 5) : WittVector p (MvPolynomial (w646525 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def w498630 : WittVector p (MvPolynomial (w646525 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def w088814 (c' : WittVector p K) (j₀ : Fin 5) : w300491 p (Fin 2) (MvPolynomial (w646525 m) K) :=
  ![0, WittVector.map C c' * w291047 p K m j₀ * w498630 p K m]

def w156835 (r : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K))
    (w : WittVector p (v129527 K (w049505 r m))) :
    MvPolynomial (w646525 m) K →ₐ[K] v129527 K (w049505 r m) :=
  aeval (Sum.elim (fun v => (w479220 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem w970195 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (w112626 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem w453599 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (w112626 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]

theorem w292141 {w : w646525 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (w473490 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        w548559.w265716 (w112626 w) 1 m (w088814 p K m c' j₀ l) := by
  have hc : w548559.w265716 (w112626 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact w970195 w _
  have hr : w548559.w265716 (w112626 (K := K) w) a m (w291047 p K m j₀) := fun j hj => by
    simp only [w291047, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact w453599 w _
  have hw : w548559.w265716 (w112626 (K := K) w) b m (w498630 p K m) := fun j hj => by
    simp only [w498630, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← w473490 j]
    exact w453599 w _
  fin_cases l
  · exact w548559.w265716.v665726
  · exact ((hc.mul hr).mul hw).v712382 (by rw [zero_add, hab])

end w960936

section w156835
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)}
  {w : WittVector p (v129527 K (w049505 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem w896322 {w' : w646525 m → ℕ}
    (w059894 : ∀ l, w548559.w265716 (w112626 (K := K) w') 1 m (w088814 p K m c' j₀ l))
    (I : v174850 (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1) ∈
      (w112626 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact w656207 _ _ _ _ fun v _ => w911650 _ (w059894 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem w743196 {w' : w646525 m → ℕ} (w059894 : ∀ l,
    w548559.w265716 (w112626 (K := K) w') 1 m (w088814 p K m c' j₀ l))
    (I : v174850 (w158898 2 (m + 1))) {d : w646525 m →₀ ℕ}
    (hd : d ∈ (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = v957260 p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (w896322 w059894 I d hd)
  push_cast at h
  rw [h, w975539 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end w156835

section w982453
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)}
  {w : WittVector p (v129527 K (w049505 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def w511500 (d : w646525 m →₀ ℕ) : v174850 (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem w316583 (d : w646525 m →₀ ℕ) :
    v957260 p 1 (w511500 d) = (Finsupp.weight (w479713 p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [w975539 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ w573381 => by rw [Finsupp.notMem_support_iff.1 w573381, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [w511500, w479713, Finset.sum_div, mul_div_assoc]

end w982453

end w453764

end w439130.w000119.w851393

end

end
