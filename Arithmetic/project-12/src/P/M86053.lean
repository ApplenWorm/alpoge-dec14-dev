module
public import P.M06456
public import P.M58801
public import P.M08473
public import P.M44118
public import P.M28137
public import Q.M31110

@[expose] public section

noncomputable section
namespace w439130.V.v621234.w731818
open w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973)

section weights

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : v973332 dep) : ℤ := (p : ℤ) ^ v.1.2

theorem w948664 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem w415493 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) :
    0 ≤ Finsupp.weight (w724118 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [w724118, nsmul_eq_mul]; positivity

theorem w092448 {ι : Type} {dep : ι → ℕ} {a : v174850 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (w724118 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have w573381 := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • w724118 p w := fun w _ => by
    simp only [w724118, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [w724118, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 w573381
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem w615456 {ι : Type} {n : ℕ} (hn : 0 < n) (a : v174850 fun _ : ι => n) :
    v957260 p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (w724118 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [w763942, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [v957260, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, w269440, w724118, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem w463160 {ι : Type} {n : ℕ} (hn : 0 < n) {a : v174850 fun _ : ι => n} {c : ℕ}
    (h : v957260 p 1 a ≤ c) : Finsupp.weight (w724118 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := w615456 (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (w724118 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem w601685 {ι : Type} {n : ℕ} (hn : 0 < n) {a : v174850 fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (w724118 p) a ≤ c * (p : ℤ) ^ (n - 1)) : v957260 p 1 a ≤ c := by
  have h1 := w615456 (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (w724118 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem w420796 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : w007973 K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (w548559.w178168 K (w724118 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ w271546 p _ K 1 c :=
  w606670.2 fun a ha => w601685 hn ((w548559.w731466.1 hf a ha).trans hx)

end weights

section w739323
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def w739323 : w548559.w560912 (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (w548559.w178168 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (w548559.w178168 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (w548559.w178168 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem w405972 : Monotone (w739323 K wz ws).F := by
  intro x y hxy f hf b
  exact w548559.w957124 wz (sub_le_sub_right hxy _) (hf b)

theorem w890533 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (w548559.w178168 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (w739323 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem w300543 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (w739323 K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (w548559.w178168 K wz).one
  · exact zero_mem _

end w739323

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w850502 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : w300491 p ι B)
    (R : v129527 K dep) : ev K dep (w300491.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := w968919 (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem w122161 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : v174850 dep) :
    ev K dep (w317477 p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := w323136 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem w772152 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : w300491 p ι B)
    (R : v129527 K dep) (I : v174850 dep) :
    (ev K dep (w300491.map (C : B →+* v129527 B dep) x + w317477 p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [v393700 (w300491.map C x) (w317477 p dep B) R (s := insert I (w073250 p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [w850502, w122161, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ w513829
    rw [w850502, w122161, coeff_C_mul, coeff_monomial, if_neg w513829, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem w753978 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : w548559.w560912 (v129527 R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : v973332 dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    w548559.w265716 Φ γ m (w317477 p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (w317477 p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [w317477, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (w317477 p dep R l).coeff j = 0 := by simp [w317477, hj]
    rw [hc]
    exact zero_mem _

theorem w942560 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p ι S} {γ : ℤ} (hz : ∀ l, w548559.w265716 Φ γ (n - 1) (z l))
    (a : v174850 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (w724118 p) a) := by
  unfold ev
  refine Φ.w380315 hm hK (fun v => γ * w724118 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), w948664]

end taylor

end w439130.V.v621234.w731818
