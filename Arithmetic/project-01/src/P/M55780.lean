import P.M17773
import P.M14374
import P.M64586
import P.M57288

namespace w595962

open w242173.K MvPolynomial Height Module v834990

def w100696 (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def w748248 (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ w100696 g N * ((g + 2) ^ w100696 g N + w100696 g N)) +
    w100696 g N

theorem w775731 : Computable₂ w748248 := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := w823596.w686899.add .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => w100696 x.1 x.2 :=
    w823596.w686899.mul hg (w823596.w686899.pow (w823596.w686899.mul hg (w823596.w686899.pow .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ w100696 x.1 x.2 := w823596.w686899.pow (w823596.w686899.add .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := w823596.w686899.pow .snd .fst
  exact w823596.w686899.add (w823596.w686899.mul (w823596.w686899.mul hN hN) (w823596.w686899.mul hn (w823596.w686899.add hn hd))) hd

namespace v834990

theorem w725685 {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L] (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, v760179 i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j, q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (w573381 : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := w354140 d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at w573381 ha ⊢
  obtain ⟨v, v1, v2, v3, w490815⟩ := w696618 i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (w465102 fun _ => x l).trans (by simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (w573381 _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using w490815⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem w031822 (h : w421579 Ω) (hN : Even N) (f : κ → w529675 (Fin g) N) : w400591 fun a => v779970 N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (w884518.v364800 h Finset.univ
    (fun t _ => w960212 h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem w261796 (h : w421579 Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) → w529675 (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (w100696 g N) ∧ ∀ a, eval (v779970 N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := w909738 (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine w301379 _ hP hi fun hi => ?_
  have e := w884518.v728609 h hN N₀ (by positivity) (fun u => w960212 h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem w596874 [Fintype κ] (dense : w278816) (h : w421579 Ω) (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → w529675 (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, v779970 N Ω (v422919 M l) (f (m j)) = 0) (a : V (Fin g)) :
    ∑ m, ρ m * ∏ j, v779970 N Ω a (f (m j)) = 0 := by
  by_contra ha
  obtain ⟨l, hl⟩ := dense g N M d 1 Ω {∑ m, C (ρ m) * ∏ j, X (0, f (m j))} h hN M₀ hM
    (by
      rw [Finset.sum_singleton]
      refine (IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul ?_ _).totalDegree_le
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((0 : Fin 1), f (m j)))
    fun H hH => by
      rw [Finset.mem_singleton.1 hH]
      exact ⟨⟨∑ _j : Fin d, Pi.single 0 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
        (IsWeightedHomogeneous.prod _ _ _ fun j _ => isWeightedHomogeneous_X ℂ _ _).C_mul _⟩,
        fun _ => a, by simpa using ha⟩
  exact hl _ (Finset.mem_singleton_self _) (by simpa using hρ (l 0))

theorem w574179 {ι : Type} [Fintype ι] [Fintype κ] {f : κ → ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o => o.elim b f) (pderiv none Q) := by
  classical
  have c := w859042 (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem w854409 (w129731 : w028547) (dense : w278816) {L : Type} [Field L] [NumberField L]
    (z : w644027 g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (w100696 g N).factorial ∣ M)
    (e : Option (Option (Fin g)) → w529675 (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((v779970 N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (w100696 g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (v779970 N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (v779970 N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j, X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ w100696 g N * ((g + 2) ^ w100696 g N +
        w100696 g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using w129731 g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, w828684, hQ, w573381⟩ := w261796 z.w499241 hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ := w396139 (w031822 z.w499241 hN e) none free _ Q w828684 hQ w573381
  obtain ⟨v, v1, v2, v3, w490815⟩ := w725685 z.i (q := fun a => v779970 N z.Ω a ∘ e) (t := v422919 M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l)) (w596874 dense z.w499241 hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, w490815.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ w100696 g N = n
  generalize w100696 g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0, mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end v834990

theorem w375055 (kernel : w628571) (w129731 : w028547) (dense : w278816) :
    w161533 w748248 := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : w100696 g N ≤ w748248 g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := w445927 (p := v779970 N z.Ω) (v761929 N z.Ω) (w031822 z.w499241 hN id)
    (fun n Q => kernel g N n z.Ω Q z.w499241) fun a => Function.ne_iff.1 (hI _ z.w499241 a)
  choose ρ w288486 w468430 w099963 w353073 using fun b : w529675 (Fin g) N => w854409 w129731 dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((w862901 ρ w099963).trans (Finset.sum_le_sum fun b _ => w353073 b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, w574179 hb]
    exact ⟨w288486 b, w468430 b⟩

end w595962
