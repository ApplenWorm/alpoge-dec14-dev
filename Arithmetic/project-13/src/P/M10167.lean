import P.M69152
import P.M26543

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

abbrev w049505 (r m : ℕ) : w667447 r → ℕ := fun _ => m + 1

def v224228 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def w479220 (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) :
    w300491 p (Fin 5) (v129527 K (w049505 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w317477 p (w049505 r m) K) (ρ j)

end

section w738162
variable (K : Type) [Field K] (d r : ℕ)

def w368838 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (w667447 r × Fin d) K :=
  aeval ![X (w667447.w136368, i), X (w667447.v198511, i)] (h i)

def w058155 (c : K) (i : Fin d) : MvPolynomial (w667447 r × Fin d) K :=
  X (w667447.w073645, i) * X (w667447.w136368, i) + X (w667447.w214677, i) * X (w667447.v198511, i) - C c

end w738162

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

def w724118 (p : ℕ) {ι : Type} (dep : ι → ℕ) : v973332 dep → ℕ := fun v => p ^ v.1.2

def w293803 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : v129527 K (w158898 2 (m + 1))) (x e : w300491 p (Fin 2) S) : S :=
  ∑ I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1),
    ev K (w158898 2 (m + 1)) x (D p K I P) * ev K (w158898 2 (m + 1)) e (monomial I 1)

def w204510 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (N : ℕ), P ∈ w922033 p K m θ R l T s →
    weightedHomogeneousComponent (w724118 p (w158898 2 (m + 1))) N P ∈ w922033 p K m θ R l T s

def w473662 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : w300491 p ι S) (c : S) (N : ℕ) (P : v129527 K dep), P.IsWeightedHomogeneous (w724118 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def w434807 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (v129527 K dep)), ∃ w : WittVector p (v129527 K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ w271546 p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ w271546 p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : v973332 dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def w685179 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (v129527 K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ w271546 p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ w271546 p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ w271546 p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ w271546 p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ w271546 p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : v129527 K dep) (lam : ℝ), 0 ≤ lam → c ∈ w271546 p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ w271546 p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* v129527 K dep) c).coeff j ∈ w271546 p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (w317477 p dep K l).coeff j ∈ w271546 p dep K ω (ω l * p ^ j / p ^ m)

def w538738 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : w300491 p (Fin n) (v129527 K dep)) (Λ D' : ℝ) (Q : v129527 K (w158898 n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ w271546 p _ K 1 D' →
    ev K (w158898 n (m + 1)) x Q ∈ w271546 p dep K ω (Λ * D')

def w378666 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (x e : w300491 p (Fin 2) (v129527 K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ w271546 p _ K 1 D' → w293803 p K m P x e ∈ w271546 p dep K ω (Λ * D')

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

def w022056 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (w667447 r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (w667447.w136368, i) ^ δ i =
        w368838 K d r h i * Q₁ + X (w667447.w136368, i) ^ G * Q₂ + w058155 K d r c i * Q₃

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

def w153624 (q r s l m κ : ℕ) : ℕ := w336478 1 q r s l m κ / 16

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w538738

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem w282860 {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w285005 {σ : Type} (s : Finset σ) (f : σ → v129527 K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ w271546 p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ w271546 p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539713 (p := p) (ω := ω) (γ := 0) (Q := (0 : v129527 K dep)) (zero_mem _) 0
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact w294710 (w539713 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem w261534 {n m : ℕ} (v : v973332 (w158898 n (m + 1))) : w269440 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w269440]
  simp only [w158898]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem w166392 {n m : ℕ} (a : v174850 (w158898 n (m + 1))) :
    v957260 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, w261534]

end w538738

open w538738 in
theorem w751511 : w538738 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (w282860 ?_ (w285005 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * v957260 p 1 a := by
        rw [w166392, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (w606670.1 hQ a ha) hΛ

end w439130.w000119.w851393

end

end

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w378666

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem w333856 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans hγ

theorem w203962 (m : ℕ) (v : v973332 (w158898 2 (m + 1))) (k : ℕ) :
    v957260 p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, w269440]
  congr 1
  simp only [w158898, pow_succ]
  field_simp

theorem w942560 (m : ℕ) (x : w300491 p (Fin 2) (v129527 K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m))
    (a : v174850 (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) x (monomial a 1) ∈ w271546 p dep K ω (Λ * v957260 p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, v957260, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have w573381 : ev K (w158898 2 (m + 1)) x (X v) ∈ w271546 p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := w294710 (w539713 w573381 k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [w763942, w203962]
    refine w333856 (le_of_eq ?_) h
    ring

theorem w047497 (m : ℕ) (x : w300491 p (Fin 2) (v129527 K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m))
    (Q : v129527 K (w158898 2 (m + 1)))
    (hQ : Q ∈ w271546 p _ K 1 δ) : ev K (w158898 2 (m + 1)) x Q ∈ w271546 p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (w333856 (mul_le_mul_of_nonneg_left (w606670.1 hQ a ha) hΛ) (w942560 m x Λ hx a))

end w378666

open w378666 in
theorem w646540 : w378666 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := w294710
    (w047497 m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (w780248 I hP))
    (w047497 m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (w606670.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end w439130.w000119.w851393

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w473662

variable (p : ℕ) [Fact p.Prime]

theorem w003515 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have w660186 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' w660186]
  ring

theorem w335555 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using w003515 p

theorem w629162 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (w335555 p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem w533175 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end w473662

open w473662 in
theorem w039448 : w473662 := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := w533175 (w724118 p dep)
      (fun v : v973332 dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, w724118] at h ⊢
  have hf : (fun v : v973332 dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => w629162 p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w792518

theorem w059951 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    w199037 p dep K f ∈ w271546 p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine w606670.2 fun b hb => ?_
  rw [w423200.1 (w952297 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end w792518

end w439130.w000119.w851393

end

end
