import P.M87340
import P.M74584
import P.M58352
import P.M77392

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.w561525.w099478
open w581521 w399838.K MvPolynomial
theorem w824947 {σ : Type} [Fintype σ] {j : ℕ} {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by rw [← p (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w770556 {Z r : ℕ} {P : MvPolynomial (Fin r) ℂ} (z : w524132 Z) (l : r ≤ Z) (p : v071449 Z P) {x : Fin r → ℂ} (s : ∀ i, w123946 Z (x i)) :
    w123946 (A 1 Z) (eval x P) := by
  have : w219439 (w407511 z) r 0 := ⟨l⟩
  have : w779472 ℂ (w407511 z) x 0 := ⟨fun y => s y.1⟩
  have := v921748.w130823 (s := w407511 z) p
  exact w203318 (K.v015092 (K := ℂ) (w407511 z) 99 (b := eval x P) (by decide) ()) (w102175 z 99)
theorem w136577 {Z j r : ℕ} (z : w524132 Z) (l : j ≤ Z) {x : Fin r → ℂ} (s : ∀ i, w123946 Z (x i)) (I : Fin j → Fin r) :
    w123946 (A 1 Z) (∏ l, x (I l)) := by
  have : w219439 (w407511 z) j 0 := ⟨l⟩
  have : ∀ i, w779472 ℂ (w407511 z) (x i) 0 := fun i => ⟨fun _ => s i⟩
  exact w203318 (K.v015092 (K := ℂ) (w407511 z) 99 (b := ∏ l, x (I l)) (by decide) ()) (w102175 z 99)
theorem w360317 (w925231 : w006228) (w059037 : w632733.w363655) (pr : w926680.w487890) (w744003 : w831318) {F : ℕ → ℕ} (g : w265480 F) (wr : w580855 F) : w946095 F := by
  intro D R q h B l M m v m0 w734432
  obtain ⟨w, r, η, d, sz, w338389, va⟩ := h B l M m v m0 w734432
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, c⟩ := w632733.K.ex w059037 hβ
  obtain ⟨t, P, t0, hP⟩ := wr D R q h (F B) (l.trans (w963061 g B)) M w r η β (w962210 v (w963061 g B)) sz w338389
    (fun B' b => va B' ((w963061 g B).trans b)) hβ
  have w139606 : w265480 (w733626 F) := w806650 g (j := 99) (by omega)
  have w605166 : ∀ x, F x ≤ w733626 F x := w429721 g (j := 1) (k := 99) (by omega)
  generalize w733626 F = G at hP w139606 w605166 ⊢
  have a1 : ∀ x, A 1 x ≤ G x := fun x => (w599283 (by omega) x).trans (w139606.le x)
  have top : ∀ x, G (G (G x)) ≤ w733626 G x := w429721 w139606 (j := 3) (k := 99) (by omega)
  have nz : ∀ y ∈ D.X, ∃ I, eval (η y) (P I) ≠ 0 := fun y x => (w523430.w729444 c w925231 v.1 v.2.1 w338389.2 x).imp fun I n =>
    right_ne_zero_of_mul (((hP I).2.2 y x).symm.trans_ne (pow_ne_zero w n))
  obtain ⟨k, w456038, e, u, θ, u0, w791763, hθ⟩ := w523430.w689369 w744003 v.1 v.2.1 w338389.2 (Nat.succ_pos _) (Q := P) (fun I => ⟨(hP I).1, fun t' =>
    w523430.w788416 (pr D M w r η β I v.1 v.2.1 (w523430.w162713 w338389.2) hβ).2.1 (t' / t) fun y x =>
      ((congrArg (t' / t * ·) ((hP I).2.2 y x)).trans (by rw [← mul_assoc, div_mul_cancel₀ _ t0])).symm⟩) nz
  have b : w524132 (F B) := q.sd.1.trans (l.trans (w963061 g B))
  have : w219439 (w407511 b) w 0 := ⟨le_of_add_le_left sz⟩
  have : w219439 (w407511 b) r 0 := ⟨le_of_add_le_right sz⟩
  have : w219439 (w407511 b) (W.v426578 D) 0 := ⟨((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans (q.sd.2.1.1.trans (l.trans (w963061 g B)))⟩
  have n1 : w * (W.v426578 D + 1) + 1 ≤ A 1 (F B) := w294069 b _
  have w570428 : w * (w * (W.v426578 D + 1) + 1) + (Fintype.card (Fin (W.v426578 D + 1) → Fin r) + r ^ (w * (W.v426578 D + 1) + 1)) ≤ A 1 (F B) := w294069 b _
  refine ⟨_, k, θ, d.mul_right _, (((Nat.add_le_add_left w456038 _).trans w570428).trans (a1 _)).trans
    ((w139606.mono ((w605166 B).trans (w963061 w139606 _))).trans (top B)), w791763, fun B' l' y cm => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨I, n⟩ := nz y cm.1.1
    obtain ⟨Q, w087246, w105579⟩ := w791763.1.2.2.2.2 1 (fun y => eval (η y) (P I)) (by rw [mul_one]; exact w523430.w029398 (w523430.w162713 w338389.2) (hP I).1)
    refine n ((w105579 y cm.1.1).trans ?_)
    rw [z, eval_zero]
    exact w087246.coeff_eq_zero (by simp)
  obtain ⟨-, s, s0, hs⟩ := va B' l' y cm
  have m1 : G (F B) ≤ G (F B') := w139606.mono (g.mono l')
  have z : w524132 (G (F B')) := b.trans ((w963061 w139606 _).trans m1)
  have hs' := fun i => w203318 (hs i) (w963061 w139606 _)
  refine ⟨s ^ (w * (W.v426578 D + 1) + 1) / u, div_ne_zero (pow_ne_zero _ s0) u0, fun i =>
    w203318 (R := A 1 (G (F B'))) ?_ ((a1 _).trans ((w139606.mono (w139606.mono (w605166 B'))).trans (top B')))⟩
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ u0]
  rcases e i with I | I
  · rw [Sum.elim_inl, ← w824947 (hP I).1]
    exact w770556 z ((le_of_add_le_right sz).trans ((w963061 w139606 _).trans m1))
      ⟨(hP I).1.totalDegree_le.trans (n1.trans ((a1 _).trans m1)), fun μ => w203318 ((hP I).2.1 μ) m1⟩ hs'
  · have := w136577 z (n1.trans ((a1 _).trans m1)) hs' I
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    simpa only [Sum.elim_inr, map_prod, eval_X] using this

end w399838.w561525.w099478
