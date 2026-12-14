import P.M82182
import P.M90594

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w632733.H.w643057
open MvPolynomial W V K Matrix w226393
open w703024 (w048350 w255593)
open w438850 (w986837)
open w810138.F (w340002)
theorem w829146 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e a b c : ℕ} (_ : e ≤ w608293) (_ : a ≤ w608293) (_ : b ≤ w608293) (_ : c ≤ w608293) : w399838.w447439.w497977 (w399838.A 20 w608293) fun x => w296653 e a b c x := by
  simp only [w296653, w462446, v385319]
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
theorem w982193 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {a b : ℕ} (_ : a ≤ w608293) (_ : b ≤ w399838.A 20 w608293) : w399838.w447439.w497977 (w399838.A 21 w608293) fun x => ((x + 3) ^ a + 1 + x + 2) ^ b := by
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
end w581521.w632733.H.w643057
namespace w581521.w632733.H.w643057
open MvPolynomial W V K Matrix w226393
open w703024 (w048350 w255593)
open w438850 (w986837)
open w810138.F (w340002)
set_option maxHeartbeats 800000 in
theorem w421114 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (bs : w006228) (w059037 : w363655) (pr : w926680.w487890) (w807418 : w050716) (w464246 : w787185) {n : ℕ} (h0 : n ≤ w608293)
    (w731930 : ∀ e ≤ n, ∃ c ≤ w608293, w399838.w447439.w236842 (fun h : w845065 => h e) c) (ch : ∃ c ≤ w608293, w399838.w447439.w236842 (fun h : w632733.w831040 => h n) c)
    (w785338 : ∃ c ≤ w608293, w399838.w447439.w236842 (fun h : w846414 => h n) c) (w553964 : ∀ e ≤ n, ∃ c ≤ w608293, w399838.w447439.w236842 (fun h : w062234 => h e (e + 2)) c) :
    ∃ c ≤ w399838.A 21 w608293, w399838.w447439.w236842 (fun h : H.w206699 => h n) c := by
  classical
  obtain ⟨c₁, s₁, ch⟩ := ch
  obtain ⟨c₃, s₃, w785338⟩ := w785338
  choose! c₂ s₂ w731930 using w731930
  choose! c₄ s₄ w553964 using w553964
  replace ch := fun D => ch D
  replace w785338 := fun D => w785338 D
  obtain ⟨w319233, s₅, h₅⟩ : ∃ c ≤ w399838.A 20 w608293, ∀ e ≤ n, ∀ x : ℝ, x ≥ 0 → |w296653 e (c₂ e) c₃ (c₄ e) x| ≤ (x + 2) ^ c :=
    ⟨_, le_rfl, fun e l => w829146 w774495 (l.trans h0) (s₂ e l) s₃ (s₄ e l)⟩
  obtain ⟨c, s₆, h₆, l₁⟩ : ∃ c ≤ w399838.A 21 w608293, (∀ x : ℝ, x ≥ 0 → |((x + 3) ^ c₁ + 1 + x + 2) ^ w319233| ≤ (x + 2) ^ c) ∧ c₁ ≤ c :=
    ⟨_, le_rfl, w982193 w774495 s₁ s₅, w399838.w693945.v381367 s₁⟩
  refine ⟨c, s₆, fun D r M w z Δ hn hM E β lam B w858269 ⟨l1, w702372, S, w079641, w166225⟩ => ?_⟩
  have en : v426578 D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₁ s₂ s₃ s₄ s₅ s₆ h0 w774495
  obtain ⟨cd, cc⟩ := ex w059037 l1
  obtain ⟨s, P, ⟨⟨A₀, a1, a2⟩, ⟨d₁, w701588, w932646, w714907⟩, p1, p2, w042049, w182631, w511153⟩, ⟨h, -, -, w682313⟩, d₂, w068713, w374175, w783422⟩ := ch D r M w z Δ hn hM E β lam
    B w858269 ⟨l1, w702372, S, ⟨w079641.1, fun k u => w079641.2 k (u.trans (Nat.pow_le_pow_right (by omega) l₁))⟩, w166225⟩ {D.y₀} (by simpa using w964983.P.w350410)
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y : ℕ, (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ ≤ Y ∧ Δ ≤ Y ∧
      w296653 (v426578 D) (c₂ (v426578 D)) c₃ (c₄ (v426578 D)) Y ≤ (Δ + B + 2) ^ c := by
    have a := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have b := Real.log_nonneg (one_le_two (α := ℝ))
    refine ⟨⌈((Δ : ℝ) + B + 3) ^ c₁⌉₊ + Δ, ?_, Nat.le_add_left _ _, (le_abs_self _).trans ((h₅ _ ((Nat.div_le_self _ _).trans
      ((rank_le_width _).trans hn)) _ (Nat.cast_nonneg _)).trans (le_trans ?_ ((le_abs_self _).trans (h₆ _ (by positivity)))))⟩
    · rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Nat.cast_add]
      exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right Δ.cast_nonneg))
    · rw [Nat.cast_add]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ ((Δ : ℝ) + B + 3) ^ c₁ by positivity)]) _
  generalize (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ = B₁ at *
  generalize ((Δ : ℝ) + B + 2) ^ c = F at *
  clear h₅ h₆ ch w079641 w166225
  obtain ⟨-, M0, -, w579066, wr'⟩ := E.pos
  replace w182631 := w182631 _ (Finset.mem_singleton_self _)
  obtain ⟨p, p0, w734003, w868376, w849435⟩ := w754557 p2 (fun z => w182631 (by rw [z, map_zero])) w042049
  obtain ⟨U, q₀, u1, w780697, w991243, u4⟩ := w731930 _ en p Y (Y + Y) p0 (w734003.trans (Nat.cast_le.1 (p1.trans w223984))) (by positivity)
    fun μ => w249835.mono (w868376 μ) (by linarith)
  obtain ⟨q, hq⟩ := v758983 w991243
  obtain ⟨T, T', t1, t2, w823203, w748634⟩ := w683382 U u1 (c := (Y + 2) ^ c₂ (v426578 D)) (Nat.one_le_pow _ _ (by omega)) fun i j => by
    exact_mod_cast w780697 i j
  have mm : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (X' : Matrix (Fin b) (Fin c) ℤ) (v : Fin c → ℂ),
      X.map Int.cast *ᵥ X'.map Int.cast *ᵥ v = (X * X').map Int.cast *ᵥ v := fun X X' v =>
    (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (Matrix.map_mul (f := Int.castRingHom ℂ)).symm)
  have w674330 : ∀ v : _ → ℂ, T.map Int.cast *ᵥ T'.map Int.cast *ᵥ v = v := fun v => by
    rw [mm, t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  obtain ⟨A, w564880, e1⟩ : ∃ A : Fin (v426578 D + 1) → Fin r → ℂ, (∀ j i, A j i ∈ w340002) ∧ ∀ y, w975141 z A y = T'.map Int.cast *ᵥ s y :=
    ⟨fun j i => (T' * A₀) j i, fun _ _ => intCast_mem _ _, fun y => ((congrArg _ (a2 y)).trans (mm T' A₀ _)).symm⟩
  have e2 : ∀ y, s y = T.map Int.cast *ᵥ w975141 z A y := fun y => by rw [e1, w674330]
  have w784294 : ∀ y ∈ D.X, v778588 D β (w975141 z A) y = v778588 D β s y := fun y m => by
    rw [funext e2, w180761 cc (fun j => (w549861 E A j).1.1) _ m, ← Int.cast_det, t2, Int.cast_one, one_mul]
  have w279962 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have w117776 : w * (v426578 D + 1) + 1 ≤ Y * (v426578 D + 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  have w962793 : (r : ℝ) ≤ Y := Nat.cast_le.2 (by omega)
  have n1 : (0 : ℝ) ≤ v426578 D * (Y + 2) ^ c₂ (v426578 D) + (Y + (Y + Y) + 2) ^ c₂ (v426578 D) := by positivity
  have w570428 : (0 : ℝ) ≤ Y + (Y * (v426578 D + 1) + 1) * (v426578 D + 1 + (Y + 2) ^ c₂ (v426578 D)) := by positivity
  have up : ∀ k a, k ≤ Y * (v426578 D + 1) + 1 → v441415 D.X B₁ k a s → v441415 D.X (w462446 (v426578 D) (c₂ (v426578 D)) Y) k a (w975141 z A) := fun k a l u => by
    have := (w255593 _ _ _ _ _ _ k 1 a s (w975141 z A) one_pos u).1 fun j => w468087 (w374377 (T j) fun i => (w823203 j i).1)
      fun y _ => congrFun (e2 y) j
    rw [mul_one, Fintype.card_fin] at this
    refine w986837 this (le_add_of_nonneg_of_le n1 (add_le_add w223984 ?_))
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
  replace w714907 := fun i => up _ _ (Nat.le_add_left _ _) (w714907 i)
  replace w783422 := w468087 (up _ _ w117776 w783422) fun y m => congrArg (fun t => d₂ * (lam * t ^ w)) (w784294 y m)
  have w379032 : w049370 z A := fun i => w745598 (w714907 i) w701588
  have w605166 := w793679 lam (w638585 (w514545 pr E l1 A) w)
  have w477336 : ∀ {B d}, w134706 B d → d ∈ w340002 := fun h => w432230 ⟨_, h.1⟩
  have w277002 : 0 ≤ w462446 (v426578 D) (c₂ (v426578 D)) Y := add_nonneg n1 w570428
  have sz : ∀ j, w117227 (w462446 (v426578 D) (c₂ (v426578 D)) Y) (v385319 (v426578 D) (c₂ (v426578 D)) c₃ Y) (q j) := fun j => (hq j).2.1.le
    (by push_cast; exact le_add_of_nonneg_right w570428) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have w634411 : Y * (v426578 D + 1) + 1 ≤ v385319 (v426578 D) (c₂ (v426578 D)) c₃ Y := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have w600159 : ∀ k ≤ Y * (v426578 D + 1) + 1, (Δ + M + k + 2) ^ c₃ ≤ v385319 (v426578 D) (c₂ (v426578 D)) c₃ Y := fun k l =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (add_le_add (add_le_add y2 (hM.trans y2)) l) 2) _).trans (Nat.le_add_left _ _)
  rw [w296653, show v385319 (v426578 D) (c₂ (v426578 D)) c₃ (Y : ℝ) = (v385319 (v426578 D) (c₂ (v426578 D)) c₃ Y : ℕ) by simp [v385319]] at w501625
  generalize v385319 (v426578 D) (c₂ (v426578 D)) c₃ Y = Q at *
  generalize w462446 (v426578 D) (c₂ (v426578 D)) Y = B₃ at *
  have w022064 := fun y (v : w245186 D.X (fun x (o : Option _) => o.elim (lam * v778588 D β (w975141 z A) x ^ w) (z x)) y) k (t : w340002) (o : Option _) f =>
    w785338 D r M w z Δ hn hM E A M k (fun x => t * o.elim (lam * v778588 D β (w975141 z A) x ^ w) (z x)) y w379032 M0 dvd_rfl f
      (v.v964276 1 (fun o' : Option _ => o'.elim (C t * X o) fun j => ∑ i, C ⟨_, w564880 j i⟩ * X (some i)) 0 (by simp) v.1 fun x m =>
        ⟨m, by simp, fun o' => by
          cases o' <;> simp only [Option.elim_none, Option.elim_some, map_sum, map_mul, aeval_C, aeval_X, map_one, one_pow, div_one] <;> rfl⟩)
  have f1 : ∀ (t : ℂ) i, D.w387038 M (w * 1) fun x => t * z x i := fun t i => w793679 t ((mul_one w).symm ▸ E.w357546 i)
  have w586492 : ∀ y, w245186 D.X (fun x (o : Option _) => o.elim (lam * v778588 D β (w975141 z A) x ^ w) (z x)) y → lam * v778588 D β (w975141 z A) y ^ w ≠ 0 :=
    fun y v u => mul_ne_zero w702372 (pow_ne_zero w (w784294 _ w964983.P.w350410 ▸ right_ne_zero_of_mul (w682313 _ w964983.P.w350410 ▸ w182631)))
      ((aeval_X _ none).symm.trans (v.2 (X none) ((aeval_X _ none).trans u) _ w964983.P.w350410))
  have := w933133.w430135
  have := w933133.w335936 (Option (Fin r)) w340002
  obtain ⟨y₀, v₀⟩ : ∃ y, w245186 D.X (fun x (o : Option _) => o.elim (lam * v778588 D β (w975141 z A) x ^ w) (z x)) y :=
    cc.w806244 _ (w690205 (algebraMap w340002 ℂ) fun o : Option _ => o.rec w605166.1.1 fun i => (E.w357546 i).1.1)
  obtain ⟨s0, ind, w575353⟩ := w022064 y₀ v₀ _ ⟨_, w477336 w374175⟩ none (w793679 _ w605166)
  have al : ∀ i o, w816339 Q (w975834 (w975141 z A y₀)) (w438876 w z β A lam d₁ d₂ i y₀ o) ∧ w811387 B₃ Q (w438876 w z β A lam d₁ d₂ i y₀ o) (w975834 (w975141 z A y₀)) := by
    rintro i (_ | _ | j)
    · have a := w502242 w783422 v₀.1 s0
      exact ⟨w395087 (w575353 (w033974 a)).1 (w600159 _ w117776), a.le le_rfl (w117776.trans w634411)⟩
    · have a := w502242 (w714907 i) v₀.1 s0
      have b := ((w022064 y₀ v₀ 1 ⟨_, w477336 w932646⟩ (some i) (f1 _ i)).2.2 (w033974 a)).1
      rw [pow_one] at a b
      exact ⟨w395087 b (w600159 _ (Nat.le_add_left _ _)), a.le le_rfl ((Nat.le_add_left _ _).trans w634411)⟩
    · exact ⟨w395087 (w693509 j).1 ((Nat.le_add_left _ _).trans w634411), (w693509 j).2.le w277002 ((Nat.le_add_left _ _).trans w634411)⟩
  have w012489 := div_ne_zero (mul_ne_zero w068713 (w586492 y₀ v₀)) (pow_ne_zero (w * (v426578 D + 1) + 1) s0)
  have w321856 : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • w975141 z A p.1) {x | eval (T.map Int.cast *ᵥ x) P ≠ 0} := by
    simp only [e1, ← mulVec_smul]
    exact w511153.homeomorph_comp ⟨⟨(T'.map Int.cast *ᵥ ·), (T.map Int.cast *ᵥ ·), w674330, fun v => by
      beta_reduce; rw [mm, mul_eq_one_comm.1 t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]⟩,
      continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  choose d d0 d1 d2 using fun i => w553964 _ en _ (w438876 w z β A lam d₁ d₂ i y₀) (some ∘ some) (some none) none q Q w B₃ (by simp)
    ⟨⟨Nat.succ_pos'.trans_le w634411, ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_of_succ_le w117776)).trans w634411, w277002⟩, ⟨ind, w012489⟩, al i,
      fun j => ⟨sz j, w972885 ind (hq j).1, fun v c u => by rw [(hq j).2.2.2, u]; fin_cases c <;> simp⟩,
      w513605 bs w807418 pr w464246 cc E w379032 w321856 (fun y m l u o => u (by
        rw [mulVec_smul, ← e2]
        exact (w941637.w915046 (RingHom.id ℂ) p2 l _).trans (mul_eq_zero_of_right _ ((w682313 y m).trans (by rw [← w784294 y m, o, mul_zero]))))) (C := (Y + 2) ^ c₂ (v426578 D)) (fun x u => by
        obtain ⟨ρ, ψ, a, b, c, e, f⟩ := u4 x fun j => left_ne_zero_of_mul ((hq j).2.2.2 x ▸ u j)
        refine ⟨ρ - x, ψ, fun j => ?_, b, c, fun v m o => e v m ((w849435 _).trans ((congrArg (eval · P) (w748634 (Fin.cons 1 (ψ v))).symm).trans o)),
          by simpa only [norm_prod, Pi.sub_apply, norm_sub_rev (ρ _)] using f⟩
        rw [(hq j).2.2.2, show x + Pi.single j ((ρ - x) j) = Function.update x j (ρ j) from funext fun i => by
          by_cases y : i = j <;> simp [y], a, zero_mul]) (w074465 w564880 (w477336 w932646) (w477336 w374175) v₀ s0) w012489 fun o => (al i o).2⟩
  have w810668 : 0 ≤ (Q + B₃ + 2) ^ c₄ (v426578 D) := by positivity
  generalize (Q + B₃ + 2) ^ c₄ (v426578 D) = B₄ at *
  have w623347 := mul_nonneg w279962 w810668
  have w828684 : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have d3 : ∀ I : Finset (Fin r), w134706 (Y * B₄) (∏ i ∈ I, d i) := fun I => w249835.mono (w249835.v227210 I d _ fun i _ => d1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (I.card_le_univ.trans_eq (Fintype.card_fin r))).trans w962793) w810668)
  have li := fun j => (w255593 _ _ _ D.X _ _ 1 1 _ s z one_pos (w468087 (w374377 (T' j) fun i => (w823203 j i).2) fun y _ =>
    congrFun (e1 y) j)).1 fun j => w468087 (w374377 (A₀ j) (a1 j)) fun y _ => congrFun (a2 y) j
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_mul] at li
  have w355749 : (0 : ℝ) ≤ v426578 D + 1 + (v426578 D + 1).factorial * ((Y + 2) ^ c₂ (v426578 D)) ^ (v426578 D + 1) := by positivity
  generalize (v426578 D + 1 + (v426578 D + 1).factorial * ((Y + 2) ^ c₂ (v426578 D)) ^ (v426578 D + 1) : ℝ) = w903183 at *
  refine ⟨Q, A, q, d₁ * (∏ i, d i) * d₂, ⟨mul_ne_zero (mul_ne_zero w701588 (Finset.prod_ne_zero_iff.2 fun i _ => d0 i)) w068713,
    w249835.mono (w249835.mul (w249835.mul w932646 (d3 _)) w374175) (by linarith), by linarith⟩, ⟨w379032, w564880, fun j => w986837 (li j) (by linarith)⟩,
    w986837 (w468087 (w306053 w783422 (w249835.mul w932646 (d3 _))) fun _ _ => mul_assoc _ _ _) (by linarith),
    fun j => ⟨(sz j).1, (hq j).2.2.1⟩, fun y v => ?_⟩
  obtain ⟨s1, w545244, -⟩ := w022064 y v _ 1 none (w793679 _ w605166)
  have g1 := w586492 y v
  refine ⟨g1, s1, fun j => w972885 w545244 (hq j).1, fun i => ⟨?_, ?_⟩⟩
  · have a := (isIntegral_algebraMap (x := (⟨_, le_sup_left (a := w340002) (inv_mem (w477336 w932646))⟩ : v457408 (w975834 (w975141 z A y))))).mul
      (w033974 (w502242 (w714907 i) v.1 s1))
    have b := ((w022064 y v 1 1 (some i) (f1 _ i)).2.2 ((congrArg (IsIntegral _) (show d₁⁻¹ * (d₁ * z y i / _) = 1 * z y i / _ by
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ w701588])).mp a)).1
    rw [pow_one] at b
    exact w395087 (one_mul (z y i) ▸ b :) (w600159 _ (Nat.le_add_left _ _))
  · obtain ⟨φ, w143137, w864767⟩ := v₀.v905798 v
    have w431529 : ∀ j, φ (w975141 z A y₀ j) = w975141 z A y j := fun j => (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => by
      rw [map_mul, w143137 _ (w564880 j k)]; exact congrArg _ (w864767 (some k)))
    have a := w309752 (w892362 (d2 i) φ w143137) (w249835.mul (w249835.mul w374175 (d3 (Finset.univ.erase i))) w374175)
    rw [show φ ∘ w438876 w z β A lam d₁ d₂ i y₀ ∘ some ∘ some = w975834 (w975141 z A y) from funext fun j => (map_div₀ φ _ _).trans (congrArg₂ _ (w431529 _) (w431529 _))] at a
    refine w459166 ((congrArg (w435135 q _ _ w) ?_).mp a) (by linarith)
    change _ * φ (d i * (d₁ * z y₀ i / _ / (d₂ * _ / _ ^ _))) = _
    rw [map_mul, map_div₀, map_div₀, map_div₀, map_pow, map_mul, map_mul φ d₂, w431529, w143137 _ (w477336 w932646), w143137 _ (w477336 w374175), w143137 _ (w477336 (d1 i)),
      show φ (z y₀ i) = z y i from w864767 (some i), show φ (lam * _) = lam * v778588 D β (w975141 z A) y ^ w from w864767 none,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    generalize lam * v778588 D β (w975141 z A) y ^ w = G, w975141 z A y 0 = t at g1 s1
    field_simp
    ring
end w581521.w632733.H.w643057
