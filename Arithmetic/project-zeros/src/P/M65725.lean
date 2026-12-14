module

public import P.M13121
public import P.M07286
public import P.M14576
public import P.M17583

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w920300.w502244.w894803.w434618

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

namespace w570707

theorem w261869 {A : v746865} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := w224828 (0 : ℝ≥0) 1 x
  rwa [w903466.zero_smul', one_smul, zero_add, one_smul] at h

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ)

def w035992 (a : ℕ) (q : σ → ℕ) (S : Finset Pl) (c : Pl → Fin 3) : Pl → ℤ := fun π =>
  if π ∈ S then -((a : ℤ) * q (e.up π) * w879381 (c π)) else 0

theorem w488926 (a : ℕ) (q : σ → ℕ) (c : Pl → Fin 3) : w035992 e a q ∅ c = 0 := by
  funext π
  simp [w035992]

theorem w581928 : Function.Injective e.up := by
  intro π π' h
  simpa [w561867.up] using h

end w570707

theorem v583211 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype w776805] {e : w561867 Pl w776805 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a q) (w468052 : e.w077896 a Q) (w158765 : a ≤ 2)
    (hT : w648824.w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (w691000 : 1 ≤ Hn) (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (w513829 : 4 ≤ J)
    (w476212 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α)) (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π))) :
    Le (fun b c => w137891 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.w922134 a wi c π)) b)
      (w655110 e w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322))
      (w062687 1 (e.w898953 a wi) (v665726 : w889322 w (Box (e.w342685 a q))))
      (w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ)) := by
  refine ⟨fun d => w241410 e _, fun A X w611673 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, w333160⟩ := w250976.mp w611673
  set β : w131897 → Pl → Fin 3 := fun o => e.w898953 a wi (X o) with w675720
  have w162731 : w704569 β X := fun ω ω' h => by simp only [w675720, h]
  have w196809 : Loc β := hX.1.w966344 w162731
  set w196953 := w655110 e w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322) with w617340
  set c0 : ℝ := 50 * sc.e + 20 * w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T with hc0
  have hy : (w062687 1 (e.w898953 a wi) (v665726 : w889322 w (Box (e.w342685 a q)))).Y X = w851296 w.A.tow058570 β := by
    show (0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 β = w851296 w.A.tow058570 β
    rw [one_smul, w570707.w261869]
  set B : Finset Pl → w131897 → Box (e.w342685 a Q) :=
    fun S o => w137891 e 0 (w570707.w035992 e a q S (β o)) (A o) with w259668
  have hact : (fun o => w137891 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.w922134 a wi (X o) π)) (A o)) =
      B Finset.univ := by
    funext o
    simp only [w259668]
    congr 1
    funext π
    simp only [w570707.w035992, Finset.mem_univ, if_true, w675720]
    rw [w113959 e ha.1 w158765 hw hwH w691000 w328243 w513829 (X o) π]
  rw [hy, hact]
  have w955620 : ∀ S, w369767 (B S) ∧ Indep β (B S) := by
    intro S
    have h := Indep.w381272 hA w333160 (fun x : Box (e.w342685 a q) =>
      Equiv.ofBijective _ (w241410 e (Q' := e.w342685 a Q) (w570707.w035992 e a q S (e.w898953 a wi x))))
    exact ⟨h.1, (h.2.mono (fun _ _ h => h) w162731).symm⟩
  have w435952 : Fintype.card Pl ≤ Fintype.card σ := Fintype.card_le_of_injective _ (w570707.w581928 e)
  have hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by exact_mod_cast w435952) hσ
  have hH : H β ≤ sc.G := w820118 w196809 sc hT hPl
  have w216720 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.w487912 10)
  have w242663 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) w216720
    simpa [one_div] using h1
  have hκ : ∀ (π₀ : Pl) (c : Pl → Fin 3), |(((-((a : ℤ) * q (e.up π₀) * w879381 (c π₀))) : ℤ) : ℝ)| ≤
      (sc.T ^ 10)⁻¹ * (e.w342685 a Q (e.up π₀) : ℝ) := by
    intro π₀ c
    have hd : |((w879381 (c π₀) : ℤ) : ℝ)| ≤ 1 := by
      generalize c π₀ = i
      fin_cases i <;> simp [w879381]
    have hq : (q (e.up π₀) : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q (e.up π₀) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [hQ (e.up π₀)]
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have w190203 : (0 : ℝ) ≤ q (e.up π₀) := by positivity
    rw [w770412 e a Q π₀]
    push_cast
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg w190203]
    calc (a : ℝ) * q (e.up π₀) * |((w879381 (c π₀) : ℤ) : ℝ)| ≤ a * q (e.up π₀) * 1 := by gcongr
      _ ≤ a * ((sc.T ^ 10)⁻¹ * Q (e.up π₀)) := by rw [mul_one]; gcongr
      _ = (sc.T ^ 10)⁻¹ * (a * Q (e.up π₀)) := by ring
  have w424931 : ∀ (S : Finset Pl) (π₀ : Pl), π₀ ∉ S →
      dist (w196953.Y (B S) ⊞₂ w851296 w.A.tow058570 β) (w196953.Y (B (insert π₀ S)) ⊞₂ w851296 w.A.tow058570 β) ≤ c0 := by
    intro S π₀ hπ₀
    set k : (Pl → Fin 3) → ℤ := fun c => -((a : ℤ) * q (e.up π₀) * w879381 (c π₀)) with w453312
    have hk : ∀ c, (a : ℤ) ∣ k c := fun c => by
      simp only [w453312]
      exact (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _).neg_right
    have hB' : B (insert π₀ S) = fun o => w137891 e 0 (fun π => if π = π₀ then k (β o) else 0) (B S o) := by
      funext o
      simp only [w259668]
      rw [w451117]
      congr 1
      funext π
      simp only [w453312, Pi.add_apply, w570707.w035992, Finset.mem_insert]
      by_cases hπ : π = π₀
      · rw [hπ]
        simp [hπ₀]
      · simp [hπ]
    refine (w375314 w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322) w196809
      (w955620 S).1 (w955620 _).1 (w955620 S).2 (w955620 _).2 π₀ k hk hB').trans ?_
    have hU : w369767 (fun o => B S o (e.up π₀)) := w369767.comp (w955620 S).1 (w370506 (Q := e.w342685 a Q) (e.up π₀))
    have w882087 : Indep (fun o => B S o (e.up π₀)) β :=
      (w955620 S).2.symm.mono (fun ω ω' h => congrFun h _) (fun _ _ h => h)
    exact w178017.w514595.w703757 w (J' (e.up π₀)) hU w196809 w882087 hH k w242663 (hκ π₀)
  have hchain : ∀ S : Finset Pl,
      dist (w196953.Y A ⊞₂ w851296 w.A.tow058570 β) (w196953.Y (B S) ⊞₂ w851296 w.A.tow058570 β) ≤ S.card * c0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : B ∅ = A := by
        funext o
        simp only [w259668, w570707.w488926, w370426]
      rw [h0, dist_self]
      simp
    · intro π₀ S hπ₀ ih
      calc dist (w196953.Y A ⊞₂ w851296 w.A.tow058570 β) (w196953.Y (B (insert π₀ S)) ⊞₂ w851296 w.A.tow058570 β)
          ≤ dist (w196953.Y A ⊞₂ w851296 w.A.tow058570 β) (w196953.Y (B S) ⊞₂ w851296 w.A.tow058570 β) +
            dist (w196953.Y (B S) ⊞₂ w851296 w.A.tow058570 β) (w196953.Y (B (insert π₀ S)) ⊞₂ w851296 w.A.tow058570 β) :=
            dist_triangle _ _ _
        _ ≤ S.card * c0 + c0 := add_le_add ih (w424931 S π₀ hπ₀)
        _ = (insert π₀ S).card * c0 := by
            rw [Finset.card_insert_of_notMem hπ₀]
            push_cast
            ring
  refine (hchain Finset.univ).trans ?_
  rw [Finset.card_univ]
  exact w455050 sc hT w435952 Fintype.card_pos hσ

end w920300.w502244.w894803
