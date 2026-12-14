import P.M12865
import P.M04962

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

variable {g N k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (w529675 (Fin g) N) ℂ}

private theorem v325863 (hG : G.IsHomogeneous k) (c : ℂ) (x : w529675 (Fin g) N → ℂ) :
    eval (fun b => c * x b) G = c ^ k * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ b, d b = k := by
    rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem w024229 (h : w421579 Ω) (a : V (Fin g)) (b : w529675 (Fin g) N) :
    w855666 b * v159054 1 (v749107 b) (w385834 Ω) a = ex (w040329 a.1 ⬝ᵥ w443008 Ω a) * w304546 N Ω (w443008 Ω a) b := by
  have e := congrFun (w177509 (P := (Ω, w443008 Ω a)) h b) (.inl (.inl true))
  simp only [w899672, w457676, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, w393588,
    w485562, one_mul] at e
  rw [e, w284339 h.1, ← mul_assoc, ← mul_assoc, mul_comm (ex _) (w855666 b)]

private noncomputable def w295306 (N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a : V (Fin g)) : ℂ :=
  ex (((k * N ^ 2 : ℕ) : ℝ) * (w040329 a.1 ⬝ᵥ w443008 Ω a)) * f ((N : ℂ) • w443008 Ω a)

private theorem w441102 (h : w421579 Ω) (hG : G.IsHomogeneous k) (a : V (Fin g)) :
    w295306 N k Ω (fun z => eval (w352600 N Ω z) G) a =
      eval (fun b => w855666 b * v159054 1 (v749107 b) (w385834 Ω) ((N : ℝ) • a)) G := by
  simp only [w024229 h]
  rw [v325863 hG, w295306, ex, ex, ← Complex.exp_nat_mul]
  simp only [w371225, Prod.smul_fst, w024670, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 2
  ring

private theorem w296927 (h : w421579 Ω) (G : MvPolynomial (w529675 (Fin g) N) ℂ) :
    w750543 Ω (k * N ^ 2 : ℕ) (w295306 N k Ω fun z => eval (w352600 N Ω z) G) := by
  refine ⟨fun z => eval (w352600 N Ω ((N : ℂ) • z)) G, ?_, fun a => rfl⟩
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    exact hp.fun_mul ((w093723 h b).comp (differentiable_id.const_smul (N : ℂ)))

private theorem w079576 (h : w421579 Ω) (hG : G.IsHomogeneous k) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    v159054 (k * N ^ 2 : ℕ) (w502884 l) (w295306 N k Ω fun z => eval (w352600 N Ω z) G) =
      (-1 : ℂ) ^ ((k * N ^ 2 : ℕ) * (l.1 ⬝ᵥ l.2)) •
        w295306 N k Ω fun z => eval (w352600 N Ω z) G := by
  funext a
  have shift (b : w529675 (Fin g) N) : w855666 b * v159054 1 (v749107 b) (w385834 Ω) ((N : ℝ) • (a + w502884 l)) =
      ex ((N ^ 2 * (l.1 ⬝ᵥ l.2) : ℤ) - N ^ 2 * (sym (w502884 l) a : ℝ)) *
        (w855666 b * v159054 1 (v749107 b) (w385834 Ω) ((N : ℝ) • a)) := by
    obtain ⟨u, hu⟩ := w561525.w827110 b
    have e := w296844 h (v749107 b) ((N : ℝ) • a) ((N : ℤ) • l)
    rw [w561525.w586524, Int.cast_natCast, w561525.w542873 (v749107 b), ← w561525.w370283 (v749107 b), hu, w561525.w319795,
      ← w561525.w158689] at e
    rw [smul_add, e, ← w561525.w958366, ← w561525.w958366, mul_left_comm]
    congr 1
    refine w561525.w001669 (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, w561525.w370283,
      w561525.w542873]
    push_cast
    ring
  rw [v159054, Pi.smul_apply, w441102 h hG, w441102 h hG, funext shift, v325863 hG, ← mul_assoc,
    ← w561525.w158689, smul_eq_mul, ex, ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem w443367 : w963707 := by
  intro g N k τ hN hk h
  refine Module.finrank_le_of_rank_le (rank_le fun s hs => ?_)
  have form (f : s) : ∃ G : MvPolynomial (w529675 (Fin g) N) ℂ, G.IsHomogeneous k ∧
      f.1.1 = fun z => eval (w352600 N τ z) G := by
    refine Submodule.span_induction (fun _ hf => hf) ⟨0, isHomogeneous_zero _ _ _, by ext; simp⟩ ?_ ?_ f.1.2
    · rintro _ _ - - ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', by ext; simp⟩
    · rintro c _ - ⟨G, hG, rfl⟩
      exact ⟨C c * G, by simpa using (isHomogeneous_C _ c).mul hG, by ext; simp⟩
  choose G hG e using form
  have bound := w421579.v815322 h (k := k * N ^ 2) (by positivity) (F := fun f : s => w295306 N k τ f.1.1)
    (fun f => by rw [e]; exact w296927 h _) (fun f l => by rw [e]; exact w079576 h (hG f) l) ?_
  · simpa using bound
  rw [Fintype.linearIndependent_iff] at hs ⊢
  refine fun c hc => hs c (Subtype.ext (funext fun z => ?_))
  obtain ⟨P, hP⟩ := w421579.w867373 h
  obtain ⟨a, ha⟩ := P.surjective ((N : ℂ)⁻¹ • z)
  have e₁ := congrFun hc a
  rw [hP] at ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w295306, ha, Pi.zero_apply,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 hN.ne' : (N : ℂ) ≠ 0), mul_left_comm (c _), ← Finset.mul_sum] at e₁
  simpa using (mul_eq_zero.1 e₁).resolve_left (w384488 _)

end w595962
