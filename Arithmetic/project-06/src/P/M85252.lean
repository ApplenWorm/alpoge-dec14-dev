module
public import P.M43982

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w204510

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def w462715 (v : v973332 (w158898 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem w753978 (σ : ℤ) (t : Fin 3) :
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) (if t = 1 then 0 else σ) m (w317477 p (w158898 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < w158898 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : v973332 (w158898 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (w317477 p (w158898 3 (m + 1)) K t).coeff j = X w := by
    rw [w317477, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * w462715 p m w := by
    by_cases ht : t = 1 <;> simp [w462715, w, ht]
  rw [hc, hw]
  exact w548559.w901833 (R := K) (fun v => σ * w462715 p m v) w

private theorem w014963 (σ : ℤ) (θ : WittVector p K) :
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) 0 m (WittVector.map (C : K →+* v129527 K (w158898 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact w548559.w789809 _ _

private theorem w858477 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) σ m (w699512 p K m θ e i) := by
  have h0 := w753978 (p := p) (K := K) (m := m) σ 0
  have h1 := w753978 (p := p) (K := K) (m := m) σ 1
  have h2 := w753978 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((w014963 σ θ).mul h0).v712382 (zero_add σ)
  have hl := ((h1.pow e).mul h2).v712382 (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem w514057 {θ : WittVector p K} {e : ℕ} {a : v174850 (w158898 2 (m + 1))} {c : K}
    {b : v174850 (w158898 3 (m + 1))} (hb : b ∈ (ev K _ (w699512 p K m θ e) (monomial a c)).support) :
    Finsupp.weight (w462715 p m) b = ∑ i, (w731930 p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (w462715 p m) b ≤ σ * ∑ i, (w731930 p a i : ℤ) := by
    intro σ
    have w000881 : ev K _ (w699512 p K m θ e) (monomial a c) ∈
        (w548559.w178168 K fun v => σ * w462715 p m v).F (σ * ∑ i, (w731930 p a i : ℤ)) := by
      refine w566167 (K := K) (dep := w158898 2 (m + 1)) (w548559.w178168 K fun v => σ * w462715 p m v) (w548559.w957124 _)
        (fun c => ?_) (z := w699512 p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact w548559.w789809 _ c
      · exact w858477 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := w548559.w731466.1 w000881 b hb
    have hσ : Finsupp.weight (fun v => σ * w462715 p m v) b = σ * Finsupp.weight (w462715 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem w389117 (a : v174850 (w158898 2 (m + 1))) :
    Finsupp.weight (w724118 p (w158898 2 (m + 1))) a = ∑ i, w731930 p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w731930]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [w731930]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [w731930, w724118, Finsupp.weight_single]
    · intro i _ hi
      simp [w731930, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem w345181 {θ : WittVector p K} {e : ℕ} {I : v174850 (w158898 2 (m + 1))}
    {P : v129527 K (w158898 2 (m + 1))} {b : v174850 (w158898 3 (m + 1))}
    (hb : b ∈ (ev K _ (w699512 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (w724118 p (w158898 2 (m + 1))) a : ℤ) =
      Finsupp.weight (w462715 p m) b + Finsupp.weight (w724118 p (w158898 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, w895881⟩ := w166669 ha'
  refine ⟨a, ha, ?_⟩
  rw [w514057 hb', w389117, w389117, w895881]
  simp [Finset.sum_add_distrib]

private theorem w868596 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P P' : v129527 K (w158898 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ w579027 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (w724118 p (w158898 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (w724118 p (w158898 2 (m + 1))) a ≠ N) :
    P ∈ w579027 p K m θ e g := by
  simp only [w579027, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (w699512 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * v957260 p 1 I ≤ (b (v514491 m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (w699512 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * v957260 p 1 I ≤ (b (v514491 m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (w699512 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := w345181 hb
    obtain ⟨a', ha', hd'⟩ := w345181 hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end w204510

open w204510 in
theorem w656437 : w204510 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (w724118 p (w158898 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (w724118 p (w158898 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (w724118 p (w158898 2 (m + 1))) a = N ∧ a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have w220781 : ∀ a ∈ (P - P₁).support, Finsupp.weight (w724118 p (w158898 2 (m + 1))) a ≠ N := fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [w922033, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨w606670.2 fun a ha => w606670.1 h.1 a (hsupp a ha).2, fun v e he w270717 => ?_⟩
  refine w868596 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) w220781
  rw [add_sub_cancel]
  exact h.2 v e he w270717

end w439130.w000119.w851393
