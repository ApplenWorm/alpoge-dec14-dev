module
public import P.M43982
public import P.M79885

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w685179

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem w579604 {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) : Q ∈ w271546 p dep K ω γ' :=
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
    (h : ∀ v ∈ s, f v ∈ w271546 p dep K ω (c v)) : ∏ v ∈ s, f v ^ e v ∈ w271546 p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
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
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (v129527 K dep)) (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ w271546 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ w271546 p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ w271546 p dep K ω γ := by
  refine w206469 φ _ _ γ (fun v w573381 => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hφ w573381)).2)).trans hj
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
    IsWeightedHomogeneous (w439130.w966260.w451509.Loc.w176423 p 1 1) (WittVector.wittSub p n) (1 * p ^ n) := by
  refine w439130.w966260.w451509.Loc.w200606 p (w439130.w966260.w451509.Loc.w176423 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := w439130.w966260.w451509.Loc.w601389 p 1 1 0 n
    have h1 := w439130.w966260.w451509.Loc.w601389 p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0) ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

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
  refine w596396 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha => le_of_eq ?_
  have e0 := w766811 (p := p) 1 0 a
  have e1 := w766811 (p := p) 0 1 a
  rw [w439130.w966260.w451509.Loc.w362952 p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [w439130.w966260.w451509.Loc.w362952 p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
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
    w519390 m j a (w439130.w966260.w451509.Loc.w679742 p 1 j (mem_support_iff.1 ha)) lam mu

theorem w869346 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (v129527 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ w271546 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ w271546 p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ w271546 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact w596396 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    w519390 m j a (w577835 j (mem_support_iff.1 ha)) lam mu

theorem w652361 (m : ℕ) (c : v129527 K dep) (lam : ℝ) (hc : c ∈ w271546 p dep K ω (lam / p ^ m)) (j : ℕ) :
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
