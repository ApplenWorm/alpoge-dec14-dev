import P.M58304
import P.M15701
import P.M58716

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695
namespace w061498
open w810138 Finset Matrix w920401.A
open w920401 (w523590 W w451596)
open w810138.w468798 (w541248 w612121 sym w074208)
open scoped ContDiff Real
variable {g : ℕ}

theorem w701765 {X : Type} {P : (X → ℂ) → Prop} (hc : ∀ z, P fun _ => z) {S : X → w300491 g} (hS : ∀ i j, P fun x => S x i j)
    (a a' : Fin g ⊕ Fin g) : P fun x => (fromBlocks 1 (S x) 0 1 : v460876 g ℂ) a a' := by
  rcases a with a | a <;> rcases a' with a' | a'
  exacts [hc _, hS _ _, hc _, hc _]

theorem w744520 {X : Type} {P : (X → ℂ) → Prop} {w : X → w541248 g} (hw : ∀ p, P fun x => w x p) (i j : Fin g) :
    P fun x => sym (w x) i j := by
  obtain ⟨p, hp⟩ := w148531 i j
  simp only [hp]
  exact hw p

theorem w202605 {b : ℕ} (hg : g + 14 ≤ b) : w451596 b (w129794 g) :=
  w080211 ((w920401.A.w356135.1 _ _ _ 0).2.2.2.2.2.2.1 (w311921 g).1).1 hg

variable {M b B : ℕ} {ν : Type} [Fintype ν] {φ : ν → w541248 g → ℂ} {ψ : w541248 g → w541248 g} {δ : w612121 g → w541248 g → w541248 g}
  {G : w541248 g → v460876 g ℂ} {s : w541248 g → ℂ} {T : (w632472 g → ℝ) → w541248 g} {L : List (w523590 (w632472 g))}

theorem w562028 (w255866 : ContDiff ℝ ω T) (w842519 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => v458770 t k) t ξ • δ k (T t))
    {f : w541248 g → ℂ} {t : w632472 g → ℝ} (hf : DifferentiableAt ℂ f (T t)) (j : w632472 g) :
    w485600 j (fun t => f (T t)) t = ∑ k, w485600 j (fun t => v458770 t k) t * fderiv ℂ f (T t) (δ k (T t)) := by
  rw [w485600, (w247764 hf (w255866.differentiable (by simp) t) _).2, w842519, map_sum]
  simp only [map_smul, smul_eq_mul, w485600]

omit [Fintype ν] in
theorem w257967 (w055909 : w844193) (w975152 : ∀ t, T t ∈ w583508 g) (hφ : ∀ a, w476770 L 1 fun t => φ a (T t)) {f : w541248 g → ℂ} (hf : v921748 φ b f) :
    w476770 L b fun t => f (T t) := by
  obtain ⟨P, h1, h2⟩ := hf
  simp only [h2 _ (w975152 _)]
  exact w927711 ((w055909 _ L 1 b 0 0).2.2.2.1 ν _ P hφ h1) (mul_one b).le

theorem w586911 (w484959 : w275897) (adj : w243231) (w055909 : w844193) (h : w703904 M b φ ψ δ G s) (hg : g + 14 ≤ b) (hB : 16 * (b * b) ≤ B)
    (w255866 : ContDiff ℝ ω T) (w975152 : ∀ t, T t ∈ w583508 g ∧ T t + ψ (T t) = v458770 t)
    (w842519 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => v458770 t k) t ξ • δ k (T t)) :
    ∃ L, (∀ u ∈ w129794 g, u ∈ L) ∧ (∀ a, w476770 L 1 fun t => φ a (T t)) ∧ w451596 (3 * b) L ∧ w548221 L 5 B := by
  obtain ⟨L, a1, a2, a3, w560602⟩ := (w055909 _ (w129794 g) (3 * b) 0 0 0).2.2.2.2 ν fun a t => φ a (T t)
  have w464246 : ∀ a, ContDiff ℝ ω fun t => φ a (T t) := fun a => w701264 (fun t => h.w464246 a _ (w975152 t).1) w255866
  have w747348 : 16 * b ≤ B := by nlinarith
  have q := fun a => show ∃ q : ℕ → w929030 (w632472 g), (∀ k, w476770 (w129794 g) B (q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), q k t * φ a (T t) ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * q (k + 1) t * φ a (T t) ^ k ≠ 0 by
    obtain ⟨P, p0, p1, p2⟩ := h.alg a
    obtain ⟨R, r1, r2, ⟨k, w080042⟩, w773159⟩ := v010477 p0 p1 (show b ≤ B by omega)
    refine v709014 (fun c _ => w936598 c) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (fun p => Complex.exp (2 * π * Complex.I * v458770 t p)) (R k))
      (fun k => w927711 ((w055909 _ (w129794 g) 7 b 0 0).2.2.2.1 _ _ (R k) w277764 (r1 k)) (by omega))
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => w080042 (w362200 e)⟩
    rw [w773159, ← (w975152 t).2]
    exact p2 _ (w975152 t).1
  choose q w087246 w105579 w358612 using q
  refine ⟨L, a2, a3, w560602 (w202605 (by omega)) fun a => ⟨fun _ => (w464246 a).of_le le_top, fun j => ?_⟩,
    adj _ (w129794 g) L 4 B ν _ q (by omega) (w484959 _ _ B (by omega) ((w028445 g).trans (by nlinarith))
      (((w920401.A.w356135.1 _ _ _ 0).2.2.2.2.2.2.1 (w311921 g).1).2.1 _ (by omega))) (fun u hu => (w202605 hg u hu).1)
      (h.card.trans (by omega)) (fun a _ => (w464246 a).of_le le_top) w087246 w105579 (fun a => w308310 (ContDiff.sum fun k _ =>
        (contDiff_const.mul (w151705 (w311921 g).2 (w087246 a _))).mul ((w464246 a).pow k)) (w358612 a)) a1⟩
  rw [show w485600 j (fun t => φ a (T t)) = _ from funext fun t => w562028 w255866 w842519 (h.w464246 a _ (w975152 t).1).differentiableAt j]
  exact w128497 _ fun k => w927711 (w954601 (w789916 a2 ((w347708 w055909 (w770724 k) (w202605 hg)).2 j))
    (w257967 w055909 (fun t => (w975152 t).1) a3 (h.w884758 a k))) (by omega)

def w002935 (g : ℕ) : w279396 g ⊕ (Fin g × Fin g) ⊕ Fin g → w523590 (w632472 g) :=
  Sum.elim w351761 (Sum.elim (fun p => v885041 p.1 p.2) fun k => w221971 (k + 1))

theorem w813495 (l : w279396 g ⊕ (Fin g × Fin g) ⊕ Fin g) : w002935 g l ∈ W (w129794 g) ^ (g + 1) ∧ ∀ t, |w002935 g l t| ≤ 4 ^ g := by
  have c : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rcases l with p | p | k
  · exact ⟨w920401.A.up (by omega) (w885231 (w775191 (.inl p))), fun t => (w663522 _).le.trans c⟩
  · exact ⟨w920401.A.up (by omega) (w885231 (w870149 p.1 p.2)), fun t => ((w317477 t).le _ _).trans c⟩
  · exact ⟨w920401.A.up (by omega) (w885231 (w217670 (k + 1))), fun t => (abs_of_pos (w323637 _ t)).trans_le
      ((w839630 (Nat.zero_le _) k.2 t).trans_eq (mul_one _))⟩

theorem w651658 (lin : w013658) (w055909 : w844193) (h : w703904 M b φ ψ δ G s) (hg : g + 14 ≤ b) (hn : o153732 g ≤ b) (hB : 16 * (b * b) ≤ B)
    (hB' : b ^ 8 ≤ B) (w255866 : ContDiff ℝ ω T) (w975152 : ∀ t, T t ∈ w583508 g ∧ T t + ψ (T t) = v458770 t)
    (w842519 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => v458770 t k) t ξ • δ k (T t))
    (w599387 : ∀ t ξ, w851052 (T t) (fderiv ℝ T t ξ) ≤ (o153732 g : ℝ) ^ 7 * ∑ l, |fderiv ℝ (w002935 g l) t ξ|)
    (l1 : ∀ u ∈ w129794 g, u ∈ L) (w079641 : ∀ a, w476770 L 1 fun t => φ a (T t)) (w166225 : w451596 (3 * b) L) (w285968 : w548221 L 5 B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ a a', w476770 L' 4 fun t => G (T t) a a') ∧ w451596 (4 * b) L' ∧ w548221 L' 9 B := by
  have w747348 : 16 * b ≤ B := by nlinarith
  have w490702 : (b : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  obtain ⟨C, hC⟩ : ∃ C : w541248 g → v460876 g ℂ, C = fun v => G v * fromBlocks 1 (-sym (v + ψ v)) 0 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (w632472 g → ℝ) → v460876 g ℂ, P = fun t => fromBlocks 1 (sym (v458770 t)) 0 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (w632472 g → ℝ) → v460876 g ℂ, N = fun t => fromBlocks 1 (-sym (v458770 t)) 0 1 := ⟨_, rfl⟩
  have w236842 : ∀ i j, w193074 (fun _ => b) fun v => C v i j := hC ▸ h.w236842
  have e0 : G = fun v => C v * fromBlocks 1 (sym (v + ψ v)) 0 1 := funext fun v => by
    rw [hC, Matrix.mul_assoc, w369879, Matrix.mul_one]
  have e1 : ∀ t, G (T t) = C (T t) * P t := fun t => by simp only [hP, ← (w975152 t).2]; exact congrFun e0 _
  have e2 : ∀ t, C (T t) = G (T t) * N t := fun t => by simp only [hN, ← (w975152 t).2, hC]
  have w353565 : ∀ i j, w476770 (w129794 g) 3 fun t => P t i j := hP ▸ w701765 (w729416 3) (w744520 w770724)
  have w247045 : ∀ i j, w476770 (w129794 g) 3 fun t => N t i j := hN ▸ w701765 (w729416 3) fun i j => w480778 (w744520 w770724 i j)
  have w161820 : ∀ t i j, DifferentiableAt ℂ (fun v => G v i j) (T t) := fun t i j => by
    rw [e0]
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ => (w236842 i k _ (w975152 t).1).1.differentiableAt.fun_mul
      (w701765 (P := fun f => DifferentiableAt ℂ f (T t)) differentiableAt_const
        (w744520 (P := fun f => DifferentiableAt ℂ f (T t)) fun p => (differentiableAt_apply p _).fun_add (h.small p _ (w975152 t).1).1.differentiableAt) k j)
  have w464246 : ∀ i j, w818587 fun t => C (T t) i j := fun i j _ => (w701264 (fun t => (w236842 i j _ (w975152 t).1).1) w255866).of_le le_top
  choose Ω w802905 w538570 using h.lin
  obtain ⟨O, hO⟩ : ∃ O : w632472 g → (w632472 g → ℝ) → v460876 g ℂ, O = fun j t => P t *
    ((∑ k, w485600 j (fun t => v458770 t k) t • Ω k (T t)) * N t + of fun a a' => w485600 j (fun t => N t a a') t) := ⟨_, rfl⟩
  have w309906 : ∀ j a a', w476770 L (3 * b) fun t => O j t a a' := fun j a a' => by
    rw [hO]
    refine w927711 (w284301 (fun a a' => w789916 l1 (w353565 a a')) (D' := 3 + b + b + 3) (fun a a' => ?_) a a') (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine w250940 (w284301 (fun a a' => ?_) (fun a a' => w789916 l1 (w247045 a a')) a a')
      (w927711 (w789916 l1 ((w347708 w055909 (w247045 a a') (w202605 hg)).2 j)) (by omega))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact w128497 _ fun k => w954601 (w789916 l1 ((w347708 w055909 (w770724 k) (w202605 hg)).2 j))
      (w257967 w055909 (fun t => (w975152 t).1) w079641 (w802905 k a a'))
  have w363707 : ∀ j t a a', w485600 j (fun t => C (T t) a a') t = (C (T t) * O j t) a a' := fun j t a a' => by
    have k : (of fun a a' => fderiv ℝ (fun t => G (T t) a a') t (Pi.single j 1)) =
        G (T t) * ∑ k, w485600 j (fun t => v458770 t k) t • Ω k (T t) := Matrix.ext fun a a' => by
      refine (w562028 w255866 w842519 (w161820 t a a') j).trans ?_
      simp only [w538570 _ _ (w975152 t).1, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hO, ← Matrix.mul_assoc, ← e1, Matrix.mul_add, ← Matrix.mul_assoc, ← k]
    simp only [e2]
    exact w554054 (fun a a' => (w247764 (w161820 t a a') (w255866.differentiable (by simp) t) 0).1)
      (fun a a' => (w151705 (w311921 g).2 (w247045 a a')).differentiable (by simp) t) a a'
  choose C' c1 c2 using fun t => w011361 (b := b) (Matrix.ext fun i j => w437025 (T t + ψ (T t)) j i) (h.sp _ (w975152 t).1).1
    fun i j => (h.w236842 i j _ (w975152 t).1).2.1
  obtain ⟨L', a1, a2, a3, w560602⟩ := (w055909 _ L (4 * b) 0 0 0).2.2.2.2 _ fun (p : _ × _) t => C (T t) p.1 p.2
  have w130284 := w318033 g
  have w277002 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have w709898 : (b : ℝ) ^ 8 ≤ B := by exact_mod_cast hB'
  refine ⟨L', a2, fun a a' => ?_, w560602 (w080211 w166225 (by omega)) fun p => ⟨w464246 _ _, fun j => ?_⟩,
    lin _ L L' 5 B _ _ (fun t => C (T t)) C' O (w002935 g) (by omega) (by omega) w285968 (w080211 w166225 (by omega))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) w464246
      (fun j a a' => w927711 (w309906 j a a') (by omega)) w363707
      (fun t => ⟨hC ▸ c1 t, fun a a' => ⟨(w236842 a a' _ (w975152 t).1).2.1.trans w490702, (c2 t a a').trans ?_⟩⟩)
      (fun l => ⟨w920401.A.up (by omega) (v121055 l1 (w813495 l).1), fun t => ((w813495 l).2 t).trans ?_⟩) (fun t ξ a a' => ?_) a1⟩
  · simp only [e1]
    exact w284301 (fun a a' => a3 (a, a')) (fun a a' => w789916 a2 (w789916 l1 (w353565 a a'))) a a'
  · rw [show w485600 j (fun t => C (T t) p.1 p.2) = _ from funext fun t => w363707 j t _ _]
    exact w927711 (w284301 (fun a a' => a3 (a, a')) (fun a a' => w789916 a2 (w309906 j a a')) _ _) (by omega)
  · have k : 4 * g ^ 2 * b ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.pow_le_pow_left (show g ≤ b by omega) 2))) (((show _ = b ^ 4 by ring).trans_le
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hB')
    exact_mod_cast k
  · nlinarith [(w031431 g).2.2.1, (Nat.cast_le (α := ℝ)).2 hn, mul_nonneg (g.cast_nonneg (α := ℝ)) (pow_pos (four_pos (α := ℝ)) g).le,
      pow_pos (four_pos (α := ℝ)) g]
  · rw [(w247764 (w236842 a a' _ (w975152 t).1).1.differentiableAt (w255866.differentiable (by simp) t) ξ).2]
    refine ((w236842 a a' _ (w975152 t).1).2.2 _).trans ((mul_le_mul_of_nonneg_left (w599387 t ξ) b.cast_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 hn) 7) b.cast_nonneg).trans_eq (pow_succ' _ 7).symm).trans w709898) (sum_nonneg fun _ _ => abs_nonneg _)

theorem w246428 (h : w731930 3 (g + 8) ≤ b) : g + 14 ≤ b ∧ o153732 g ≤ b ∧ 16 * (b * b) ≤ E 1 b ∧ b ^ 8 ≤ E 1 b := by
  have h1 : g + 4 < 2 ^ (g + 4) := Nat.lt_two_pow_self
  have h2 : o153732 g ≤ b := le_trans (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left h1.le 2).trans
    ((pow_mul 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (g + 4) * 2 ≤ 2 ^ (g + 4 + 4) by rw [pow_add 2 (g + 4)]; omega))))) h
  have h3 : w524132 b := le_trans (Nat.pow_le_pow_right two_pos (show 16 ≤ (g + 4) ^ 2 by nlinarith)) h2
  have h4 : (g + 4) ^ 2 < o153732 g := Nat.lt_two_pow_self
  have a : Le 0 b b := Le.v570375 le_rfl
  exact ⟨by nlinarith, h2, w938564 h3 (Le.mul Le.v952775 (a.mul a)).mono, w938564 h3 (a.pow Le.v952775).mono⟩

end w061498
open w061498

theorem w725321 (w484959 : w275897) (adj : w243231) (lin : w013658) (cls : w447711) (w055909 : w844193) : w753229 := by
  rintro g M b hb ⟨ν, _, φ, ψ, δ, G, s, h⟩
  obtain ⟨n1, w570428, w074350, w809400⟩ := w246428 hb
  generalize E 1 b = B at w074350 w809400 ⊢
  have w747348 : 16 * b ≤ B := by nlinarith
  obtain ⟨T, w255866, w975152, w861890, w842519, w599387⟩ := v807956 h.small h.dual
  obtain ⟨L₁, a1, a2, a3, w560602⟩ := w586911 w484959 adj w055909 h n1 w074350 w255866 w975152 w842519
  obtain ⟨L₂, c1, c2, w915672, w905775⟩ := w651658 lin w055909 h n1 w570428 w074350 w809400 w255866 w975152 w842519 (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (w002935 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    w599387 t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 w560602
  have g2 : ∀ i j, w476770 L₂ 4 fun t => (G (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (w975152 t).1).2
  obtain ⟨L₃, d1, d2, d3, w485701⟩ := w854623 adj w055909 (by omega) (show 4 * b ≤ B by omega)
    (w927711 (w078571 g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) w915672 w905775
  obtain ⟨K, hK⟩ := cls _ L₃ 14 B (by omega) (by omega) (w080211 d3 (by omega)) fun κ _ _ n e S H P u1 w780697 w991243 u4 w801816 =>
    (w485701 κ n e S H P u1 w780697 w991243 u4 w801816).trans ((w920401.A.w356135.2.2 _ 14 S S).2.1 (by omega) le_rfl)
  have w130284 := w318033 g
  refine ⟨w632472 g, inferInstance, inferInstance, L₃, K, fun t => w810138.w468798.sym (T t), fun t => if s (T t) = 0 then 1 else s (T t),
    by rw [Fintype.card_sum]; nlinarith, hK, continuous_matrix (w744520 (P := Continuous) fun p =>
      (continuous_apply p).comp w255866.continuous), fun t t' e => ?_, fun t => ⟨⟨?_, w765042 ?_ fun m hm => ?_⟩, ?_⟩, w861890,
    fun i j => ?_, fun c => ?_⟩
  · have e1 : T t = T t' := funext fun p => (w576719 _ p.2).symm.trans ((congrFun₂ e _ _).trans (w576719 _ p.2))
    have e2 : v458770 t = v458770 t' := by rw [← (w975152 t).2, ← (w975152 t').2, e1]
    exact w786516 (fun p => by rw [← w107502, ← w107502, e2]) fun i j l =>
      (w096733 t ⟨(i, j), l⟩).symm.trans (e2 ▸ w096733 t' ⟨(i, j), l⟩)
  · exact Matrix.ext fun i j => w437025 _ j i
  · exact Matrix.ext fun i j => congrArg Complex.im (w437025 _ j i)
  · have w314287 : (0 : ℝ) < o153732 g := by linarith [(w031431 g).2.2.2]
    exact (mul_pos_iff_of_pos_left w314287).1 ((Finset.sum_nonneg fun i _ => mul_nonneg
      ((mul_pos_iff_of_pos_left w314287).1    (one_pos.trans ((w975152 t).1.1 i))).le (sq_nonneg _)).trans_lt ((w975152 t).1.2.2.1 m hm))
  · beta_reduce
    split_ifs with e
    exacts [one_ne_zero, e]
  · have e : ∀ t, w810138.w468798.sym (T t) i j = ((G (T t)).toBlocks₂₂.det)⁻¹ *
        ((G (T t)).toBlocks₁₂ * (G (T t)).toBlocks₂₂.adjugate) i j := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2]
    simp only [e]
    exact w927711 (w954601 d2 (w789916 d1 (w284301 (fun i j => c2 (.inl i) (.inr j)) (w709032 g2) i j)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨a, k⟩ := h.w814753 c
    simp only [if_neg (k _ (w975152 _).1).1, ← (k _ (w975152 _).1).2]
    exact w927711 (w789916 d1 (w789916 c1 (a2 a))) (by omega)

end w299695
