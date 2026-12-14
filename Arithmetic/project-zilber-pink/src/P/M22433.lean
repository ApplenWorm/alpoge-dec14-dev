import P.M96702
import P.M24906

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace w399838.w561525.w337339
open w581521 w399838.K Matrix MvPolynomial
open w926680.J (w182496 w441847)
variable {D : w063846} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : w581521.F.w249175) (w925231 : w006228) (it : v568754.w299484) (ho : v568754.w444342)
open w240050.w400646 (w912113 w359074 w007183)
open v783488.w851393 (w206181)
open w060607 K.P

omit [Fintype κ] in
theorem w408068 {x : κ → ℂ} {c : ℂ} (h : w119390 Z x) (n : c ≠ 0) : w119390 Z fun i => c * x i :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left n), s * c⁻¹, mul_ne_zero a (inv_ne_zero n), fun i => by
    rw [mul_assoc, inv_mul_cancel_left₀ n]; exact b i⟩
theorem v481252 {G : Matrix (Fin r) (Fin r) ℝ} {y : Fin r → ℝ} (z : w524132 Z) (l : r ≤ Z) (a : w436018 ℝ Z G) (b : w436018 ℝ Z y) :
    w436018 ℝ (A 1 Z) (G *ᵥ y) :=
  have : w219439 (w407511 z) r 0 := ⟨l⟩
  have : w779472 ℝ (w407511 z) G 0 := ⟨a⟩
  have : w779472 ℝ (w407511 z) y 0 := ⟨b⟩
  w914524 (K.v015092 (w407511 z) 99) (w102175 z 99)
variable (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020)
include lv w924829 w599009 w059456
theorem w712161 {γ : w473129 D.n} {y} (z : w524132 Z) (n : D.n ≤ Z) (h : γ ∈ D.w499190 M) (s : ∀ i j, |γ.1 i j| ≤ Z) (c : w145145 D Z y) :
    w145145 D (A 1 Z) (v089970 γ y) := by
  obtain ⟨-, -, a, b, -⟩ := w599009 D D _ _ y ((lv D 3).2 γ (w206181 h))
    (L.w115923 (w924829 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩).2.2.2.2.1)
  rw [show w343542 (w430843 γ) = L.w656176 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨((w059456 D).2.1 _ (v568754.w893910 lv h c.1.1)).2 ((congrArg (D.w457948 · _) b).trans (a.trans (((w059456 D).2.1 y c.1.1).1 c.1))),
    v481252 z n (fun x => w511838 (s x.1 x.2.1) (le_trans (by decide) z)) c.2⟩
include w925231 it ho
theorem w950836 (cn : w964983.w731612) (w537118 : w964983.w388141) (g : w265480 F) : w550012 F := fun D R q B b M w r η m l u v γ h => by
  have z : w524132 B := le_trans q.sd.1 b
  have a1 := w963061 g B
  have a2 := w963061 g (F B)
  have a3 := w963061 g (F (F B))
  have w560602 := w963061 g (F (F (F B)))
  have w330885 : ∀ i, D.w387038 M w (η · i) := fun i => by
    have := (u.2.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
    rwa [mul_one] at this
  have w414664 : D.w499190 M ≤ D.w499190 3 := w912113 m.2.1
  obtain ⟨δ, t1, t2, w823203⟩ : ∃ δ ∈ D.w499190 3, γ * δ⁻¹ ∈ D.w499190 M ∧ ∀ i j, |δ.1 i j| ≤ F B :=
    let ⟨t, a, _, c⟩ := (q.gen B b M m).2 γ⁻¹ (w912113 (one_dvd 3) (inv_mem h))
    ⟨t⁻¹, inv_mul_cancel_right t⁻¹ γ ▸ mul_mem (w414664 c) h, inv_mem_iff.1 (by rwa [_root_.mul_inv_rev, inv_inv]), fun i j => (a i j).2⟩
  have w160708 : ∀ β y, (fun i => w964983.v276258 D β w (η · i) y) = fun i => (D.w825404 (w964983.v930430 D β) y ^ w)⁻¹ * η (v089970 β y) i := fun β y =>
    funext fun i => div_eq_inv_mul _ _
  have : w219439 (w407511 z) w 0 := ⟨le_trans (by omega) l⟩
  have z' : 65536 ≤ B := z
  obtain ⟨τ, P, -, hP⟩ := w537612 lv w925231 it ho (Z := F (F (F (F B)))) (j := 1) (f := fun y i => w964983.v276258 D γ w (η · i) y) m.1
    (le_trans z (by omega)) (by rw [Fintype.card_fin]; omega) u.2 
    (fun i => by rw [mul_one]; exact ((w537118 D).2.2 _ _ _ (w206181 h)).2.1 _ (w330885 i))
    ⟨by simpa using u.2.1, fun j φ a => by
      rw [mul_one] at a
      obtain ⟨P, p1, p2⟩ := (u.2.2 j φ).1 ⟨a.1, fun β e => a.2 β (w414664 e)⟩
      refine (hb p1).imp fun C c y e => le_of_eq_of_le (congrArg _ ?_) (c _)
      simp only [w160708]
      rw [hom p1, ← p2 _ (v568754.w893910 lv h e), ← w359074 cn a h e, w964983.v276258, inv_pow, ← pow_mul, div_eq_inv_mul]⟩
    (fun k e _ => w345994 lv g q b m (e.trans (v191352 g (w294069 z _)))) fun y c => ⟨c.1.1, (v _ (by omega) y c).mono w560602, by
      rw [← funext fun i => w007183 cn (w330885 i) t1 t2 c.1.1, w160708]
      exact w408068 (v _ (by omega) _ ((w712161 lv w924829 w599009 w059456 (le_trans z (by omega)) (q.sd.2.1.1.trans (by omega)) t1
        (fun i j => (w823203 i j).trans (Nat.cast_le.2 a2)) c).mono (v191352 g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (w964983.P.w733844 cn (w206181 t1) c.1.1).1))⟩
  obtain ⟨N, n1, w570428⟩ : ∃ N : Matrix (Fin r) (Fin r) ℂ, (∀ i a, w123946 (A 4 (F (F (F (F B))))) (N i a)) ∧
      ∀ y ∈ D.X, ∀ i, w964983.v276258 D γ w (η · i) y = ((τ • N) *ᵥ η y) i :=
    ⟨fun i a => (P i).coeff (.single a 1), fun i a => (hP i).2.1 _, fun y e i => ((hP i).2.2 y e).trans (by
      rw [v642264 (hP i).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)⟩
  have w857491 : ∀ n, ∀ y ∈ D.X, ∀ i, w964983.v276258 D (γ ^ n) w (η · i) y = ((τ • N) ^ n *ᵥ η y) i := fun n => by
    induction n with
    | zero => exact fun y e i => by rw [pow_zero, pow_zero, one_mulVec]; exact w359074 cn (w330885 i) (one_mem _) e
    | succ n ih =>
      intro y e i
      rw [pow_succ, ← w240050.K.w056069 cn _ h e, w964983.v276258, ih _ (v568754.w893910 lv h e), pow_succ, ← mulVec_mulVec, ← funext (w570428 y e)]
      simp only [w964983.v276258, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  obtain ⟨n, n0, w110838, nm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (w441847 lv m.1).2.1.ne' h
  have dt := congrArg det (show (τ • N) ^ n = 1 from Matrix.ext fun i a => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 u.1 (((τ • N) ^ n - 1) i) (funext fun y => (Finset.sum_apply _ _ _).trans
      ((congrFun (sub_mulVec _ _ (η y)) i).trans (sub_eq_zero.2 ((w857491 n y y.2 i).symm.trans
        ((w359074 cn (w330885 i) nm.1.1 y.2).trans (congrFun (one_mulVec _) i).symm))))) a))
  rw [det_pow, det_smul, det_one, Fintype.card_fin] at dt
  replace w110838 := w110838.trans ((w441847 lv m.1).2.2.trans (w899098 g (w892406 q.sd b) m))
  have w531508 := w561525.w214441 4 (F (F (F (F B))))
  have e : A 5 (A 4 (F (F (F (F B))))) ≤ F^[9] B := (w541192 _ _ _).trans_le ((g.le _).trans (w429721 g (j := 5) (k := 9) (by omega) B))
  generalize A 4 _ = Y at n1 w531508 e
  have y : w524132 Y := le_trans z (by omega)
  refine ⟨τ • N, fun i a => ?_, w570428⟩
  have : w219439 (w407511 y) r 0 := ⟨show r ≤ Y by omega⟩
  have : w219439 (w407511 y) n 0 := ⟨show n ≤ Y by omega⟩
  have : w779472 ℂ (w407511 y) N 0 := ⟨fun x => n1 x.1 x.2.1⟩
  have w613781 : w704041 ℂ ((w407511 y).v836415 99) fun p : Unit × ℂ => (p.2 ^ r * N.det) ^ n - 1 := v132842 _ 99
  have : w779472 ℂ (w975141 y) τ 2 := ⟨w914524 (v783589.w761550.1 Unit ℂ _ ((w407511 y).w774495 99) (Nat.zero_le _) (o097893 _ _ 99) () τ (·.elim)
    (w272860 w613781 (sub_eq_zero.2 dt) ⟨0, by simp [i.pos.ne', n0.ne']⟩)) ((w676590 1 (w102175 y 99)).trans_eq (w541192 1 1 Y))⟩
  have : w779472 ℂ (w975141 y) (N i a) 0 := ⟨fun _ => n1 i a⟩
  have := K.v015092 (K := ℂ) (w975141 y) 5 (b := τ * N i a)
  exact w203318 (this ()) e

end w399838.w561525.w337339
