import P.M48376
import P.M97268
import P.M08935

set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix Finset
open w399838 (w384056)
open w399838.B (w276613 w023567 w942054)
open w299695 (w524132 E w718892)
open scoped Pointwise
def w361084 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), w524132 R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, w384056 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, w384056 (E 1 R) (G i j)
def w391041 {α β : Type} (k Q : ℕ) (x : Matrix α β ℚ) : Prop := ∀ i j, w384056 (E k Q) (x i j)
variable {n k l Q : ℕ} {α β γ : Type} {ψ a : M n ℚ} {U : Submodule ℚ (M n ℚ)} {S : Set (M n ℚ)}
theorem w391041.mono {x : Matrix α β ℚ} (h : w391041 k Q x) (e : k ≤ l := by omega) : w391041 l Q x := fun i j => w942054 (h i j) (w299695.w848451 e Q)
theorem w391041.v080706 {x : Matrix α β ℚ} (h : w391041 k Q x) : w023567 0 (E k Q) x := fun i j => .v570375 (h i j) le_rfl
theorem w779472.v745273 {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : w779472 U b b') (h' : w779472 U d d') {N : Type}
    [AddCommGroup N] [Module ℚ N] (β : M n ℚ →ₗ[ℚ] M n ℚ →ₗ[ℚ] N) : ∑ i, β (b i) (b' i) = ∑ j, β (d j) (d' j) := by
  rw [sum_congr rfl fun i _ => congrArg (β · (b' i)) (h'.e _ (h.m i)).symm, sum_congr rfl fun j _ => congrArg (β (d j)) (h.e' _ (h'.m' j)).symm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, trace_mul_comm (b _)]
  exact sum_comm
theorem w779472.w333256 {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : w779472 U b b') (h' : w779472 U d d') (y : M n ℚ) :
    ∑ i, b i * y * b' i = ∑ j, d j * y * d' j := h.v745273 h' (LinearMap.mul ℚ _ ∘ₗ LinearMap.mulRight ℚ y)
theorem w962462 (S : Set (M n ℚ)) : Submodule.span ℚ (insert 1 S ^ (n * n)) = (Algebra.adjoin ℚ S).toSubmodule :=
  le_antisymm (Submodule.span_le.2 (w077945 (P := fun _ x => x ∈ Algebra.adjoin ℚ S) (one_mem _) (fun _ _ _ r p =>
    mul_mem p (r.elim (fun e => e ▸ one_mem _) fun e => Algebra.subset_adjoin e)) _)) (w006465 S (by simp [Module.finrank_matrix]))
variable (g : w524132 Q)
include g
theorem w411932 {x : Matrix α β ℚ} {j : ℕ} (h : w023567 j (E k Q) x) (e : j ≤ 99 := by omega) : w391041 (k + 1) Q x := fun i j => (h i j).v791119 g e
theorem v387158 [Fintype β] (c : Fintype.card β ≤ Q) {x : Matrix α β ℚ} {y : Matrix β γ ℚ} (u : w391041 k Q x) (v : w391041 k Q y) :
    w391041 (k + 1) Q (x * y) := w411932 g (w023567.mul (g.E k) (w718892 k c) u.v080706 v.v080706)
theorem v648556 {r : ℕ} (c : r ≤ Q) {f : Fin r → Matrix α β ℚ} (u : ∀ i, w391041 k Q (f i)) : w391041 (k + 1) Q (∑ i, f i) :=
  w411932 g (w023567.v078602 (g.E k) (w718892 k ((Fintype.card_fin r).trans_le c)) fun i => (u i).v080706)
theorem w313712 [DecidableEq α] : w391041 (k + 1) Q (1 : Matrix α α ℚ) := w411932 g (w023567.v122109 (j := 0))
theorem w067874 (lin : w361084) [Fintype α] [Fintype β] (c : Fintype.card α ≤ Q) (d : Fintype.card β ≤ Q) {A : Matrix α β ℚ} (h : w391041 k Q A) :
    ∃ G : Matrix β α ℚ, A * G * A = A ∧ w391041 (k + 1) Q G := lin _ _ _ A (g.E k) (w718892 k c) (w718892 k d) h
variable (w824767 : n * n ≤ Q)
include w824767
omit g in
theorem v990159 : Fintype.card (Fin n) ≤ Q := (Fintype.card_fin n).trans_le ((Nat.le_mul_self n).trans w824767)
theorem v817012 {x y : M n ℚ} (u : w391041 k Q x) (v : w391041 k Q y) : w391041 (k + 1) Q (x * y) := v387158 g (v990159 w824767) u v
theorem w592256 {x : M n ℚ} (u : w391041 k Q x) : w384056 (E (k + 1) Q) x.trace :=
  (w276613.v078602 (g.E k) (.v570375 (w718892 k (v990159 w824767))) fun i => u.v080706 i i).v791119 g
theorem v489123 (h : ∀ s ∈ S, w391041 0 Q s) : ∀ x ∈ insert 1 S ^ (n * n), w391041 2 Q x := fun x p i j => w942054
  ((w077945 (P := fun j x => w023567 (4 * j) Q x) w023567.v122109 (fun _ _ _ r p => w023567.mul g (v990159 w824767) p (r.elim (fun e => e ▸ w023567.v122109) fun e =>
    (h _ e).v080706.mono (Nat.zero_le _))) _ x p i j).v651521 g) ((w299695.w249048 (by omega) Q).trans (w299695.v480059 g w824767))
variable (lin : w361084)
include lin
theorem w182163 {T : Set (M n ℚ)} (e : Submodule.span ℚ T = U) (nd : w982008 U) (h : ∀ x ∈ T, w391041 k Q x) :
    ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, w779472 U b b' ∧ ∀ i, b i ∈ T ∧ w391041 (k + 5) Q (b' i) := by
  obtain ⟨r, l, v, m, rfl⟩ : ∃ r ≤ Q, ∃ v : Fin r → M n ℚ, (∀ i, v i ∈ T) ∧ Submodule.span ℚ (Set.range v) = U :=
    (Submodule.exists_fun_fin_finrank_span_eq ℚ T).elim fun v p => ⟨_, (Submodule.finrank_le _).trans
      (by simpa [Module.finrank_matrix] using w824767), v, p.1, p.2.1.trans e⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : M r ℚ, Γ = of fun i j => (v i * v j).trace := ⟨_, rfl⟩
  have c := (Fintype.card_fin r).trans_le l
  obtain ⟨G, g1, g2⟩ := w067874 g lin c c (A := Γ) (k := k + 2) (by subst hΓ; exact fun i j => w592256 g w824767 (v817012 g w824767 (h _ (m i)) (h _ (m j))))
  have s : ∀ c : Fin r → ℚ, ∑ i, c i • v i ∈ Submodule.span ℚ (Set.range v) := fun c =>
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have t : ∀ (c : Fin r → ℚ) j, (v j * ∑ i, c i • v i).trace = (Γ *ᵥ c) j := fun c j => by
    simp only [hΓ, mul_sum, mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (c _)]
  have z : ∀ (G : M r ℚ) c, Γ * G * Γ = Γ → ∑ i, (G *ᵥ Γ *ᵥ c) i • v i = ∑ i, c i • v i := fun G c p => sub_eq_zero.1
    (nd _ (sub_mem (s _) (s _)) fun y r => by
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 r
      rw [trace_mul_comm, sum_mul, trace_sum]
      exact sum_eq_zero fun j _ => by
        rw [smul_mul_assoc, trace_smul, mul_sub, trace_sub, t, t, mulVec_mulVec, mulVec_mulVec, p, sub_self, smul_zero])
  refine ⟨r, l, v, fun i => ∑ j, G i j • v j, ⟨fun i => Submodule.subset_span ⟨i, rfl⟩, fun i => s _, fun x p => ?_, fun x p => ?_⟩,
    fun i => ⟨m i, v648556 g l fun j => w411932 g (w023567.smul (g2.v080706 i j) ((h _ (m j)).mono (l := k + 3)).v080706)⟩⟩ <;>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 p
  · refine (sum_congr rfl fun i _ => congrArg (· • v i) ?_).trans (z G c g1)
    rw [sum_mul, trace_sum]
    exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, t]; rfl
  have y : Γᵀ = Γ := hΓ ▸ Matrix.ext fun i j => trace_mul_comm (v j) (v i)
  refine Eq.trans ?_ (z Gᵀ c (by simpa only [transpose_mul, y, Matrix.mul_assoc] using congrArg transpose g1))
  simp only [t]
  generalize Γ *ᵥ c = u
  simp only [smul_sum, smul_smul, mulVec, dotProduct, transpose_apply, sum_smul, mul_comm (u _)]
  exact sum_comm
theorem w069840 (nd : w982008 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, w391041 0 Q s) : ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ,
    w779472 (Algebra.adjoin ℚ S).toSubmodule b b' ∧ ∀ i, b i ∈ insert 1 S ^ (n * n) ∧ w391041 7 Q (b i) ∧ w391041 7 Q (b' i) := by
  obtain ⟨r, l, b, b', c, p⟩ := w182163 g w824767 lin (w962462 S) nd (v489123 g w824767 h)
  exact ⟨r, l, b, b', c, fun i => ⟨(p i).1, (v489123 g w824767 h _ (p i).1).mono, (p i).2⟩⟩
theorem w266718 (f : w409063 ψ a) {r : ℕ} (l : r ≤ Q) {b b' : Fin r → M n ℚ} (h : w779472 (B a).toSubmodule b b') (p : ∀ i, w391041 7 Q (b i) ∧ w391041 7 Q (b' i)) :
    ∃ ν, (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ (∀ x ∈ B a, Commute x ν) ∧ w391041 13 Q ν := by
  obtain ⟨_, d, d', ν, c, n1, w570428⟩ := f.v885041
  have e : ∑ k, (∑ i, b i * d k * b' i) * d' k = ∑ k, (∑ i, b i * b k * b' i) * b' k := by
    simpa [sum_mul] using c.v745273 h (LinearMap.mul ℚ _ ∘ₗ ∑ i, LinearMap.mulLeftRight ℚ (b i, b' i))
  simp only [c.w333256 h, e] at n1
  obtain ⟨G, g1, g2⟩ := w067874 g lin (v990159 w824767) (v990159 w824767) (v648556 g l fun k => v817012 g w824767 (v648556 g l fun i =>
    v817012 g w824767 (v817012 g w824767 (p i).1 (p k).1) (p i).2.mono) (p k).2.mono)
  refine ⟨ν, n1, w570428, (?_ : G = ν) ▸ g2⟩
  have := congrArg (ν * · * ν) g1
  simp only [← mul_assoc, mul_eq_one_comm.1 n1, one_mul] at this
  rwa [mul_assoc, n1, mul_one] at this
theorem w036972 (le : Algebra.adjoin ℚ S ≤ B a) (nd : w982008 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, w391041 0 Q s) {x : M n ℚ}
    (p : x ∈ Algebra.adjoin ℚ S) (s : w391041 15 Q x) {c : ℕ} (l : E 17 Q < c) (R : Type) [Ring R] [Algebra ℚ R] (Λ : Subring R)
    (κ : M n ℚ →ₗ[ℚ] R) (q : ℕ) (o : κ 1 = 1) (k : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y) (d : c.factorial ∣ q)
    (u : ∀ s ∈ S, q • κ s ∈ Λ) : q ^ c • κ x ∈ Λ := by
  obtain ⟨r, -, b, b', e, w⟩ := w069840 g w824767 lin nd h
  rw [← e.e x p, map_sum, smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := w306437 ((w592256 g w824767 (v817012 g w824767 (w i).2.2.mono s)).2.trans l.le)
  obtain ⟨t, ht⟩ : c.factorial * q ^ (n * n) ∣ q ^ c := (Nat.mul_dvd_mul_right d _).trans
    ((pow_succ' q _).symm.dvd.trans (pow_dvd_pow q ((w718892 17 w824767).trans_lt l)))
  have := (w077945 (P := fun j x => x ∈ B a ∧ q ^ j • κ x ∈ Λ) ⟨one_mem _, by rw [pow_zero, one_smul, o]; exact one_mem _⟩ (fun j x s r p => by
    have v : s ∈ B a ∧ q • κ s ∈ Λ := r.elim (fun e => e ▸ ⟨one_mem _, o ▸ nsmul_mem (one_mem _) q⟩) fun e =>
      ⟨le (Algebra.subset_adjoin e), u s e⟩
    exact ⟨mul_mem p.1 v.1, by simpa only [k p.1 v.1, smul_mul_smul_comm, pow_succ] using mul_mem p.2 v.2⟩) _ _ (w i).1).2
  rw [ht, mul_comm, mul_smul, mul_smul, map_smul, smul_comm (q ^ (n * n)), ← smul_assoc c.factorial, hz, Int.cast_smul_eq_zsmul]
  exact nsmul_mem (zsmul_mem this z) t
theorem w070517 {ι : Type} [Fintype ι] (c : Fintype.card ι * (n * n) ≤ Q) {s : ι → M n ℚ} (h : ∀ i, w391041 0 Q (s i)) {x : M n ℚ}
    (p : x ∈ Subalgebra.centralizer ℚ (Set.range s)) :
    x ∈ Submodule.span ℚ {y | y ∈ Subalgebra.centralizer ℚ (Set.range s) ∧ w391041 6 Q y} := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (ι × Fin n × Fin n) (Fin n × Fin n) ℚ,
    A = of fun i p => (s i.1 * single p.1 p.2 1 - single p.1 p.2 1 * s i.1 : M n ℚ) i.2.1 i.2.2 := ⟨_, rfl⟩
  have o : ∀ i j, w391041 1 Q (single i j 1 : M n ℚ) := fun i j => w411932 g (j := 0) fun _ _ => w276613.v947633 _ w276613.v122109
  have c' : Fintype.card (ι × Fin n × Fin n) ≤ Q := by simpa using c
  obtain ⟨G, g1, g2⟩ := w067874 g lin c' (by simpa using w824767) (A := A) (k := 3) (hA ▸ fun i p =>
    w411932 g (w023567.v121055 (v817012 g w824767 (h _).mono (o _ _)).v080706 (v817012 g w824767 (o _ _) (h _).mono).v080706) (by omega) _ _)
  have a3 : w391041 4 Q A := hA ▸ fun i p => (w411932 g (w023567.v121055 (v817012 g w824767 (h _).mono (o _ _)).v080706 (v817012 g w824767 (o _ _) (h _).mono).v080706)).mono
    (by omega) _ _
  have w691979 : ∀ y : M n ℚ, y ∈ Subalgebra.centralizer ℚ (Set.range s) ↔ A *ᵥ (fun p => y p.1 p.2) = 0 := fun y => by
    have : ∀ i, (A *ᵥ fun p => y p.1 p.2) i = (s i.1 * y - y * s i.1 : M n ℚ) i.2.1 i.2.2 := fun i => by
      have e : y = ∑ p : Fin n × Fin n, y p.1 p.2 • single p.1 p.2 (1 : ℚ) := by
        simpa [Fintype.sum_prod_type] using matrix_eq_sum_single y
      conv_rhs => rw [e]
      simp only [hA, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub, Matrix.sum_apply, Matrix.smul_apply,
        mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _ _)]
    exact ⟨fun r => funext fun i => (this i).trans (congrFun₂ (sub_eq_zero.2 (r _ ⟨i.1, rfl⟩)) _ _), fun r => Set.forall_mem_range.2
      fun i => sub_eq_zero.1 (Matrix.ext fun u v => (this (i, u, v)).symm.trans (congrFun r _))⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - G * A := ⟨_, rfl⟩
  have e1 : A * P = 0 := by rw [hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, g1, sub_self]
  have e2 : P *ᵥ (fun p => x p.1 p.2) = fun p => x p.1 p.2 := by
    rw [hP, sub_mulVec, one_mulVec, ← mulVec_mulVec, (w691979 x).1 p, mulVec_zero, sub_zero]
  have w694113 : w391041 6 Q P := hP ▸ w411932 g (w023567.v121055 w023567.v122109 (v387158 g c' g2 a3).v080706)
  rw [show x = ∑ q : Fin n × Fin n, x q.1 q.2 • of fun i j => P (i, j) q from Matrix.ext fun i j => (congrFun e2 (i, j)).symm.trans (by
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_comm (x _ _)])]
  exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(w691979 _).2 (funext fun i => congrFun₂ e1 i q), fun _ _ => w694113 _ _⟩)

end w581521.w011635
