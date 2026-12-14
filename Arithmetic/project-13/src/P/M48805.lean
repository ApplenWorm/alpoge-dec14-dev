import P.M80774
import P.M40608
import P.M85002

section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w204510

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def w462715 (v : v973332 (w158898 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem w753978 (σ : ℤ) (t : Fin 3) :
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) (if t = 1 then 0 else σ) m
        (w317477 p (w158898 3 (m + 1)) K t) := by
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
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) 0 m
        (WittVector.map (C : K →+* v129527 K (w158898 3 (m + 1))) θ) := by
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
      refine w566167 (K := K) (dep := w158898 2 (m + 1)) (w548559.w178168 K fun v => σ * w462715 p m v)
          (w548559.w957124 _)
        (fun c => ?_) (z := w699512 p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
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

private theorem w009319 {θ : WittVector p K} {e : ℕ} {I : v174850 (w158898 2 (m + 1))}
    {P : v129527 K (w158898 2 (m + 1))} {b : v174850 (w158898 3 (m + 1))}
    (hb : b ∈ (ev K _ (w699512 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      v957260 p 1 a = (Finsupp.weight (w462715 p m) b : ℤ) *
              ((p : ℝ) / (p : ℝ) ^ (m + 1)) + v957260 p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, w895881⟩ := w166669 ha'
  refine ⟨a, ha, ?_⟩
  rw [w514057 hb']
  simp only [w723958, w895881, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem w868596 {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : v129527 K (w158898 2 (m + 1))}
    (h : P + P' ∈ w579027 p K m θ e g) (hP : ∀ a ∈ P.support, v957260 p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, v957260 p 1 a ≠ γ) : P ∈ w579027 p K m θ e g := by
  simp only [w579027, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (w699512 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * v957260 p 1 I ≤ (b (v514491 m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (w699512 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * v957260 p 1 I ≤ (b (v514491 m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (w699512 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := w009319 hb
    obtain ⟨a', ha', hd'⟩ := w009319 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end w204510

open w204510 in
theorem w656437 : w204510 := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * w269440 p v) (v957260 p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if v957260 p 1 a = v957260 p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, v957260 p 1 a = v957260 p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have w220781 : ∀ a ∈ (P - P₁).support, v957260 p 1 a ≠ v957260 p 1 a₀ := fun a ha w795580 => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left w795580, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, v957260 p 1 a₀, fun hz => ?_, ?_, w423200.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [w922033, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨w606670.2 fun a ha => w606670.1 h.1 a (hsupp a ha).2, fun v e he w270717 => ?_⟩
  refine w868596 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) w220781
  rw [add_sub_cancel]
  exact h.2 v e he w270717

end w439130.w000119.v692232

end

end

namespace w439130.w000119.v692232

theorem w667523 (m N : ℕ) (hN : 2 * m + 3 ≤ N) : w311432 m N ((N + 1) ^ (4 * m + 2)) := by
  have le : w846084.w858573 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := w846084.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem w568179 (q : ℕ) : w316428 q (w697493 q) (w671148 q) (w195883 q) :=
  w151361 (w974514 (w458022 w578031) w987830)
      (w103239 w961674 w656437)
    (fun q l => w439130.E.v692232.w727035.w162354 2 q _ _ l
      (w439130.E.v692232.w727035.w128818 2 (q + 1) (w030278 q) (w521774 q) (w500101 q).1
          (w500101 q).2 l))
    w667523 q

end w439130.w000119.v692232
