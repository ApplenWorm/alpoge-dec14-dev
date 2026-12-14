import P.M46214

open MvPolynomial
noncomputable section
namespace w403962.w233010.w854193
open w439130
open w357961.w560388.w846893
open w357961.w080701 (w702044)

private theorem w294671 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : v129527 K (w158898 2 (m + 1))} (h : P ∈ w530030 p K m v e g) (hg : g' ≤ g) :
        P ∈ w530030 p K m v e g' := by
  refine w201001.2 fun I => ?_
  have hI := w201001.1 h I
  rw [w755000, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem w322377 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : v129527 K (w158898 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ w548977 p _ K 1 N)
    (w855329 : ∀ j : Fin 2, P ∈ w271546 p _ K (w502878 {j}) (N - d - i))
    (w403388 : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ w530030 p K m v e ((e - 1) * d))
    {I : v174850 (w158898 2 (m + 1))} (hI : v957260 p 1 I ≤ 4 * m + 3) :
        D p K I P ∈ w096497 p K r m d N := by
  have h1 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [w096497, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he w270717 => ?_⟩
  · have hD := w780248 I (w606670.2 fun a ha => (w423200.1 hPN a ha).le)
    exact w606670.2 fun a ha => (w606670.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ v957260 p (w502878 {j}) I := w073840
      (fun l => by unfold w502878; split_ifs <;> norm_num) I
    have hD := w780248 I (w855329 j)
    exact w606670.2 fun a ha => (w606670.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine w294671 (w584588 (w403388 v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem w473868 : w265599 := by
  intro aux elim r m d i N T hT hm hi hN w080981 p _ hr hκ
  obtain ⟨P, hP0, hPN, w855329, w403388⟩ := aux p (w702044 p) m d i N T hT hm hi w080981
  obtain ⟨h, δ, w767044, hh, hδ, hI⟩ := elim p (w702044 p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, w767044, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (w202732 hPN (w952297 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (w322377 hr hi hPN w855329 w403388 ?_) hA
  push_cast at hIc
  linarith

end w403962.w233010.w854193
