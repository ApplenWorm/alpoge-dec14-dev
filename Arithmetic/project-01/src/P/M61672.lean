import P.M37632
import P.M83991
import P.M58347
import P.M10490
import P.M93021
import P.M52092

namespace w595962.v240081.w895648

open w242173.K w123946 w807688 CategoryTheory

open private w772980 from P.M93021

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {m g k : ℕ} {c : w874488 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))}

private theorem w074048 {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : w750543 Ω r F) :
    w750543 Ω r fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  have hc (x : Fin g → ℝ) : w040329 (-x) = -w040329 x := funext fun i => by simp [w040329]
  have hp : w443008 Ω (-a) = -w443008 Ω a := by simp [w443008, hc, Matrix.mulVec_neg, add_comm]
  show F (-a) = _
  rw [e (-a), hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem w612979 {Ω : Matrix (Fin g) (Fin g) ℂ} : w750543 Ω 0 fun _ => 1 :=
  ⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩

private theorem w947094 {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : w750543 Ω r F) (n : ℕ) :
    w750543 Ω (n * r) fun a => F a ^ n := by
  induction n with
  | zero => simpa using w612979
  | succ n ih =>
    convert w772980 ih hF using 1
    · push_cast
      ring
    · funext a
      simp [pow_succ]

theorem w878714 (Z : w890608 c u k) (i : w439494 g m) : w750543 Z.Ω 256 fun a => w802733 Z a i := by
  rcases i with ⟨p, q⟩ | b
  · have h1 (j : Fin m) := Z.w357069 j
    have h2 (j : Fin m) := w074048 (Z.w357069 j)
    have hp (i : Fin 4 → Fin m) : w750543 Z.Ω 4 fun a => Z.v586606 i a := by
      have := w772980 (w772980 (h1 (i 0)) (h2 (i 1))) (w772980 (h1 (i 2)) (h2 (i 3)))
      norm_num at this
      exact this
    have := w772980 (hp p) (w947094 (hp q) 63)
    norm_num at this
    exact this
  · exact w362970 Z.w499241 b

theorem w289037 (Z : w890608 c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (a : V (Fin g)) :
    w802733 Z (a + l) = ex (256 * sym a l) • w802733 Z a := by
  obtain ⟨l', rfl⟩ := Z.kernel l hl
  funext i
  rcases i with ⟨p, q⟩ | b
  · simp only [w802733, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, w694600 Z hl, mul_pow, ← w381542]
    rw [show ((63 : ℕ) : ℂ) * (4 * (sym a (w502884 l') : ℂ)) = 252 * sym a (w502884 l') by push_cast; ring]
    rw [show (256 : ℂ) * sym a (w502884 l') = 4 * sym a (w502884 l') + 252 * sym a (w502884 l') by ring, w340837]
    ring
  · exact congrFun (w268335 Z.w499241 a l') b

theorem w602853 (Z : w890608 c u k) (a : V (Fin g)) : ∃ p, w802733 Z a (.inl p) ≠ 0 := by
  obtain ⟨i, hi⟩ := w425194 Z a
  exact ⟨(i, i), by simpa [w802733] using hi⟩

theorem w617760 (Z : w890608 c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ p, w802733 Z a (.inl p) = μ * w802733 Z b (.inl p)) : Z.cover a = Z.cover b := by
  obtain ⟨J, w513829⟩ := w425194 Z b
  have w112085 : Z.v586606 J a ≠ 0 := by
    intro z
    obtain ⟨I, hI⟩ := w425194 Z a
    have e₁ := h (J, J)
    have e₂ := h (I, I)
    simp only [w802733, Sum.elim_inl, z, zero_mul] at e₁ e₂
    have μ₀ : μ = 0 := by
      rcases mul_eq_zero.1 e₁.symm with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 (mul_eq_zero.1 h' |>.resolve_left w513829)) w513829
    rw [μ₀, zero_mul] at e₂
    exact hI (by simpa using e₂)
  refine w163162 Z (μ := μ * Z.v586606 J b ^ 63 / Z.v586606 J a ^ 63) fun I => ?_
  have e := h (I, J)
  simp only [w802733, Sum.elim_inl] at e
  field_simp
  linear_combination e

theorem w583486 (Z : w890608 c u k) {φ : w217432.v050344 (e '' K) →* Module.End ℤ (w300491 A (e.comp (algebraMap K w340002)))}
    (mor : ∀ σ P, (φ σ P).v207258 = w756521 (σ.1 : ℂ →+* ℂ) ≫ P.v207258) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    {a a' : V (Fin g)} (h : φ ⟨σ, w892023.J.w672824.v817048 hσ⟩ (Z.cover a) = Z.cover a') :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p, σ (w802733 Z a (.inl p)) = μ * w802733 Z a' (.inl p) := by
  have w727026 {x x'} (h : φ ⟨σ, w892023.J.w672824.v817048 hσ⟩ (Z.cover x) = Z.cover x') : Z.w492574 σ x x' :=
    (congrArg w300491.v207258 h).symm.trans (mor _ _)
  have hn : φ ⟨σ, w892023.J.w672824.v817048 hσ⟩ (Z.cover (-a)) = Z.cover (-a') := by rw [map_neg, map_neg, h, map_neg]
  obtain ⟨κ, w568087, hκ⟩ := w445166 Z (w727026 h)
  obtain ⟨κ', w389144, hκ'⟩ := w445166 Z (w727026 hn)
  refine ⟨(κ * κ') ^ 128, pow_ne_zero _ (mul_ne_zero w568087 w389144), fun p => ?_⟩
  simp only [w802733, Sum.elim_inl, w890608.v586606, map_mul, map_pow, hκ, hκ']
  ring

theorem w053686 (Z : w890608 c u k)
    {φ : w217432.v050344 (e '' K) →* Module.End ℤ (w300491 A (e.comp (algebraMap K w340002)))} (ga : w892023.J.w950745 Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).v207258 = w756521 (σ.1 : ℂ →+* ℂ) ≫ P.v207258) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ w : V (Fin g) → w529675 (Fin g) 4 → ℂ, Continuous w ∧
      (∀ l, Z.cover l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a) ∧
      ∀ a a', φ ⟨σ, w892023.J.w672824.v817048 hσ⟩ (Z.cover a) = Z.cover a' →
        ∃ c : ℂ, (fun b => σ (v821038 4 Z.Ω (4 • a) b)) = c • w (4 • a') := by
  classical
  set τ : w217432.v050344 (e '' K) := ⟨σ, w892023.J.w672824.v817048 hσ⟩ with hτ
  have pre (a' : V (Fin g)) : ∃ a, φ τ (Z.cover a) = Z.cover a' := by
    obtain ⟨a, _, h⟩ := (w892023.J.w672824.w666731 ga hσ a').2
    exact ⟨a, h⟩
  choose a₀ ha₀ using pre
  choose μ hμ₀ hμ using fun a' => w583486 Z mor hσ (ha₀ a')
  let J : V (Fin g) → w439494 g m → ℂ := fun a' i => (μ a')⁻¹ * σ (w802733 Z (a₀ a') i)
  have w528099 (a' p) : J a' (.inl p) = w802733 Z a' (.inl p) := by
    simp only [J, hμ, ← mul_assoc, inv_mul_cancel₀ (hμ₀ a'), one_mul]
  have gen (a a') (h : φ τ (Z.cover a) = Z.cover a') : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ i, σ (w802733 Z a i) = ν * J a' i := by
    have hl : Z.cover (a - a₀ a') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact w892023.J.w672824.inj τ (h.trans (ha₀ a').symm)
    refine ⟨σ (ex (256 * sym (a₀ a') (a - a₀ a'))) * μ a', mul_ne_zero ((map_ne_zero σ).2 (w384488 _)) (hμ₀ a'),
      fun i => ?_⟩
    have e := congrFun (w289037 Z hl (a₀ a')) i
    rw [show a₀ a' + (a - a₀ a') = a by abel, Pi.smul_apply, smul_eq_mul] at e
    simp only [J, e, map_mul]
    field_simp [hμ₀ a']
  have w562517 (l) (hl : Z.cover l = 0) (a') : J (a' + l) = ex (256 * sym a' l) • J a' := by
    have h : φ τ (Z.cover (a₀ (a' + l))) = Z.cover a' := by rw [ha₀, map_add, hl, add_zero]
    obtain ⟨ν, -, hν⟩ := gen _ _ h
    have e₁ (i) : J (a' + l) i = ((μ (a' + l))⁻¹ * ν) * J a' i := by
      change (μ (a' + l))⁻¹ * σ (w802733 Z (a₀ (a' + l)) i) = _
      rw [hν]
      ring
    obtain ⟨p, hp⟩ := w602853 Z a'
    have e₂ := e₁ (.inl p)
    rw [w528099, w528099, congrFun (w289037 Z hl a') (.inl p), Pi.smul_apply, smul_eq_mul] at e₂
    have e₃ : (μ (a' + l))⁻¹ * ν = ex (256 * sym a' l) := (mul_right_cancel₀ hp e₂).symm
    funext i
    rw [e₁, e₃]
    rfl
  let S : Set (w439494 g m → ℂ) := ⋂ (P : MvPolynomial (w439494 g m) ℂ)
    (_ : ∀ a (c : ℂ), MvPolynomial.eval (c • w802733 Z a) P = 0), {v | MvPolynomial.eval v (P.map (σ : ℂ →+* ℂ)) = 0}
  have ev (y : w439494 g m → ℂ) (P : MvPolynomial (w439494 g m) ℂ) :
      MvPolynomial.eval (fun i => σ (y i)) (P.map (σ : ℂ →+* ℂ)) = σ (MvPolynomial.eval y P) :=
    (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y P).symm
  have w092814 (v) : v ∈ S ↔ ∃ (x : V (Fin g)) (d : ℂ), v = fun i => σ (d * w802733 Z x i) := by
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro w573381
      by_cases v₀ : v = 0
      · exact ⟨0, 0, by rw [v₀]; funext i; simp⟩
      have y₀ : (fun i => σ.symm (v i)) ≠ 0 := fun z => v₀ (funext fun i => by
        simpa using congrArg σ (congrFun z i))
      obtain ⟨x, d, hx⟩ := w280693 Z (fun l hl a => w289037 Z hl a) (w878714 Z)
        (fun a z => (w602853 Z a).elim fun p hp => hp (congrFun z p)) y₀ fun P hP => by
          have e := ev (fun i => σ.symm (v i)) P
          simp only [RingEquiv.apply_symm_apply] at e
          rw [w573381 P hP] at e
          exact (map_eq_zero_iff _ σ.injective).1 e.symm
      refine ⟨x, d, funext fun i => ?_⟩
      have := congrArg σ (congrFun hx i)
      simpa using this
    · rintro ⟨x, d, rfl⟩ P hP
      rw [show (fun i => σ (d * w802733 Z x i)) = fun i => σ ((d • w802733 Z x) i) from rfl, ev, hP, map_zero]
  have closed : IsClosed S := isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  let G : V (Fin g) → ((Fin 4 → Fin m) × (Fin 4 → Fin m)) → ℂ := fun a' p => w802733 Z a' (.inl p)
  let W : V (Fin g) → w529675 (Fin g) 4 → ℂ := fun a' b => J a' (.inr b)
  have elim (a') : Sum.elim (G a') (W a') = J a' := funext fun i => by
    rcases i with p | b
    · exact (w528099 a' p).symm
    · rfl
  have cont : Continuous W := by
    refine w252728 closed (fun v w573381 d => ?_) (continuous_pi fun p => (w878714 Z (.inl p)).v887515)
      (fun a' => ?_) (fun v w573381 z => ?_) (fun a' v w573381 => ?_)
    · obtain ⟨x, d', rfl⟩ := (w092814 v).1 w573381
      exact (w092814 _).2 ⟨x, σ.symm d * d', funext fun i => by simp [mul_assoc]⟩
    · rw [elim, w092814]
      exact ⟨a₀ a', σ.symm (μ a')⁻¹, funext fun i => by simp [J]⟩
    · obtain ⟨x, d, rfl⟩ := (w092814 v).1 w573381
      obtain ⟨p, hp⟩ := w602853 Z x
      have : d = 0 := by
        have := z p
        simp only [map_mul, mul_eq_zero, map_eq_zero_iff _ σ.injective] at this
        exact this.resolve_right hp
      funext i
      simp [this]
    · obtain ⟨x, d, hx⟩ := (w092814 _).1 w573381
      obtain ⟨x', hx'⟩ := ga.mem τ x
      obtain ⟨κ, w568087, hκ⟩ := w583486 Z mor hσ hx'.symm
      have w118672 : Z.cover a' = Z.cover x' := w617760 Z (μ := σ d * κ) fun p => by
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hκ] at this
        rw [this]
        ring
      obtain ⟨ν, -, hν⟩ := gen x a' (hx'.symm.trans w118672.symm)
      have one : σ d * ν = 1 := by
        obtain ⟨p, hp⟩ := w602853 Z a'
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hν, w528099] at this
        exact mul_right_cancel₀ hp (by linear_combination this.symm)
      funext b
      have := congrFun hx (.inr b)
      simp only [Sum.elim_inr, map_mul, hν] at this
      rw [this, ← mul_assoc, one, one_mul]
  refine ⟨fun x => W ((4 : ℝ)⁻¹ • x), cont.comp (continuous_const_smul _), fun l hl a => ?_, fun a a' h => ?_⟩
  · have e : (4 : ℝ)⁻¹ • (a + 4 • l) = (4 : ℝ)⁻¹ • a + l := by
      rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have s : (256 : ℂ) * sym ((4 : ℝ)⁻¹ • a) l = 16 * sym a (4 • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, w767514, w314944]
      push_cast
      ring
    funext b
    simp only [W, e, w562517 l hl, Pi.smul_apply, smul_eq_mul, s]
  · obtain ⟨ν, -, hν⟩ := gen a a' h
    refine ⟨ν, funext fun b => ?_⟩
    have e : (4 : ℝ)⁻¹ • (4 • a') = a' := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, W, e]
    exact hν (.inr b)

end w595962.v240081.w895648
