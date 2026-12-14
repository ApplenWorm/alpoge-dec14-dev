import P.M55432
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w736679
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555 w901613.W
open w955610 (v343061 v159054 w001567)
open w901613.w885523 (w231743 w366016 w219229 Lift w703009 w854589 w028416)
noncomputable section
variable {κ k Ω W : Type} [Field κ] [Field k] [Field Ω] [Field W] [Algebra κ Ω] [Algebra κ W]

structure w525374 (G : v838904 κ 2) (m : ℕ) (ι : Fin 3 → w704041 Ω 1) (q : w704041 Ω 2) (m' : ℕ) (ι' : Fin 3 → w704041 Ω 1) (q' : w704041 Ω 2)
    (Φ : v838904 Ω 1) : Prop where
  pr : w682678 m ι q
  w634831 : w682678 m' ι' q'
  app : ∃ c : Ω, c ≠ 0 ∧ ∀ t : Fin 2 → Ω, v749107 ι' (Φ.v987712 t) = c • G.v987712 (v749107 ι t)

section
variable {G : v838904 κ 2} {m m' m₂ m₂' : ℕ} {ι ι' ι₂ ι₂' : Fin 3 → w704041 Ω 1} {q q' q₂ q₂' r : w704041 Ω 2} {Φ Φ₂ : v838904 Ω 1}

theorem w525374.on (h : w525374 G m ι q m' ι' q' Φ) (t : Fin 2 → Ω) : eval (G.v987712 (v749107 ι t)) q' = 0 := by
  obtain ⟨c, c0, e⟩ := h.app
  have := w736679.on h.w634831 dvd_rfl (Φ.v987712 t)
  rw [e] at this
  exact (mul_eq_zero.1 ((w399216 h.w634831.hom.2 c _).symm.trans this)).resolve_left (pow_ne_zero _ c0)

variable [IsAlgClosed Ω]

theorem w525374.v957260 (h : w525374 G m ι q m' ι' q' Φ) : Φ.d * m' = m * G.d := by
  obtain ⟨c, -, e⟩ := h.app
  obtain ⟨i, hi⟩ := h.w634831.ex
  refine (Φ.w295335 (h.w634831.hom.1 i)).inj_right ?_ ((map_ne_zero_iff _ Φ.w338841).2 hi)
  rw [show Φ.pull (ι' i) = C c * bind₁ ι (map (algebraMap κ Ω) (G.F i)) from MvPolynomial.funext fun t => by
    rw [w378054, map_mul, eval_C]
    exact (congrFun (e t) i).trans (congrArg (c * ·) ((w795709 t _).trans (aeval_map_algebraMap Ω _ _)).symm)]
  exact (((G.hom i).map _).aeval ι h.pr.hom.1).C_mul c

theorem w525374.w373349 (h : w525374 G m ι q m' ι' q' Φ) {n : ℕ} (hr : r.IsHomogeneous n)
    (z : ∀ t, eval (G.v987712 (v749107 ι t)) r = 0) : q' ∣ r := by
  obtain ⟨c, -, e⟩ := h.app
  refine (h.w634831.v375454 hr).1 ((map_eq_zero_iff _ Φ.w338841).1 (MvPolynomial.funext fun t => ?_))
  rw [w378054, map_zero]
  exact (w795709 _ r).trans (by rw [e, w399216 hr]; exact mul_eq_zero_of_right _ (z t))

theorem v387518 [CharZero Ω] (w448229 : w157879) (h₁ : w525374 G m ι q m' ι' q' Φ) (h₂ : w525374 G m₂ ι₂ q₂ m₂' ι₂' q₂' Φ₂) (d : q ∣ q₂) :
    m = m₂ ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, v749107 ι₂ t = v749107 ι (M *ᵥ t)) ∧
      (∀ t : Fin 2 → Ω, eval t Φ₂.v511422 = 0 → eval (M *ᵥ t) Φ.v511422 = 0) ∧ ∃ (M' : Matrix (Fin 2) (Fin 2) Ω) (c : Ω),
        M'.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, v749107 ι' t = v749107 ι₂' (M' *ᵥ t)) ∧ ∀ t : Fin 2 → Ω, M' *ᵥ Φ.v987712 (M *ᵥ t) = c • Φ₂.v987712 t := by
  obtain ⟨rfl, M, hM, e⟩ := w118672 w448229 h₁.pr h₂.pr d
  obtain ⟨rfl, M', hM', e'⟩ := w118672 w448229 h₂.w634831 h₁.w634831 (h₂.w373349 h₁.w634831.hom.2 fun t => e t ▸ h₁.on _)
  obtain ⟨c₁, z₁, a₁⟩ := h₁.app
  obtain ⟨c₂, z₂, a₂⟩ := h₂.app
  obtain ⟨D, w109557, hD⟩ := inj h₂.w634831
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = (v957874 M hM).v115946 (Φ.v115946 (v957874 M' hM')) := ⟨_, rfl⟩
  have ap : ∀ t : Fin 2 → Ω, Θ.v987712 t = M' *ᵥ Φ.v987712 (M *ᵥ t) := fun t => by
    rw [hΘ, v838904.w755973, v838904.w755973, w733088, w733088]
  have dg : Θ.d = Φ₂.d := hΘ ▸ ((one_mul _).trans (mul_one _)).trans
    (Nat.eq_of_mul_eq_mul_right h₁.w634831.v585129 (h₁.v957260.trans h₂.v957260.symm))
  have z : Φ₂.pull D * (Θ.F 0 * Φ₂.F 1 - Θ.F 1 * Φ₂.F 0) = 0 := MvPolynomial.funext fun t => by
    rw [map_zero, map_mul, map_sub, map_mul, map_mul, w378054]
    exact hD Ω (Φ₂.v987712 t) (Θ.v987712 t) (c₁ / c₂) (div_ne_zero z₁ z₂) (by
      rw [ap, ← e', a₁, a₂, e, smul_smul, div_mul_cancel₀ _ z₂])
  obtain ⟨c, hc⟩ := v870094 Φ₂ (G := Θ.F) (dg ▸ Θ.hom 0) (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left
    ((map_ne_zero_iff _ Φ₂.w338841).2 w109557)))
  refine ⟨rfl, M, hM, e, fun t z => ?_, M', c, hM', e', fun t => (ap t).symm.trans (_root_.funext fun i => ?_)⟩
  · have j : Θ.v511422 = C c ^ 2 * Φ₂.v511422 := by
      rw [v838904.v511422, v838904.v511422, det_fin_two, det_fin_two]
      simp only [of_apply]
      rw [hc, hc, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul]
      ring
    have := congrArg (eval t) j
    rw [map_mul, z, mul_zero, hΘ, v838904.w965922, v838904.w965922, map_mul, w378054, map_mul, w378054, w733088] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (w612454 _ _))).resolve_left (w612454 _ _)
  · have := congrArg (eval t) (hc i)
    rwa [map_mul, eval_C] at this
end

variable {f : v838904 κ 2} {b : ℕ} {m : ℕ → ℕ} {ι : ℕ → Fin 3 → w704041 Ω 1} {q : ℕ → w704041 Ω 2} {φ : ℕ → v838904 Ω 1}

theorem w405506 (h : w947295 f b m ι q φ) (j : ℕ) :
    w947295 f b (fun s => m (j + s)) (fun s => ι (j + s)) (fun s => q (j + s)) fun s => φ (j + s) :=
  ⟨fun _ => h.pr _, fun _ => h.step _⟩

variable [IsAlgClosed Ω]

theorem w097779 (h : w947295 f b m ι q φ) (n : ℕ) : w525374 (f.pow n) (m 0) (ι 0) (q 0) (m n) (ι n) (q n) (comp φ n) := by
  refine ⟨(h.pr 0).2, (h.pr n).2, ?_⟩
  induction n with
  | zero => exact ⟨1, one_ne_zero, fun t => by
      rw [one_smul, f.w529610]; exact congrArg _ (_root_.funext fun i => aeval_X t i)⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨c', e'⟩ := h.step n
    have k : ∀ s : Fin 2 → Ω, v749107 (ι (n + 1)) ((φ n).v987712 s) = c' • f.v987712 (v749107 (ι n) s) := fun s => _root_.funext fun i => by
      have := congrArg (aeval s) (e' i)
      rwa [v838904.w506261, map_mul, aeval_C, w795709, aeval_map_algebraMap] at this
    refine ⟨c' * c ^ f.d, mul_ne_zero (fun z => ?_) (pow_ne_zero _ c0), fun t => ?_⟩
    · exact (φ n).w585018 (one_ne_zero (α := Fin 2 → Ω)) ((h.pr (n + 1)).2.nz _ fun i =>
        (congrFun (k 1) i).trans (by rw [z, zero_smul]; rfl))
    · rw [w546555.comp, v838904.w755973, k, e, f.v501751, smul_smul, v838904.w482122, v838904.w755973]

theorem w258576 [IsAlgClosed κ] (h : w947295 f b m ι q φ) : v251885 f b (q 0) :=
  ⟨(h.pr 0).2.prime, (v489398 (h.pr 0).2).1, fun i => ⟨q i, (v489398 (h.pr i).2).1, (v489398 (h.pr i).2).2.trans_le (h.pr i).1,
    w377413 (h.pr 0).2 (MvPolynomial.funext fun t => (w795709 t _).trans ((w051246 _ _ _).trans (((w097779 h i).on t).trans
      (map_zero _).symm)))⟩⟩

theorem w821347 [IsAlgClosed k] [Algebra Ω W] (ρ : k →+* Ω) {L : Matrix (Fin 2) (Fin 2) k} (h : L.det ≠ 0) (s : Fin 2 → W) :
    (v817012 ρ (v957874 L h)).v987712 s = L.map ((algebraMap Ω W).comp ρ) *ᵥ s :=
  _root_.funext fun i => by simp [w407848, v957874, v838904.v987712, mulVec, dotProduct]

variable [CharZero Ω] [IsAlgClosed W] (w448229 : w157879)
include w448229

theorem w051531 (e : Ω →ₐ[κ] W) (h : w947295 f b m ι q φ) : w947295 f b m (fun j i => map (e : Ω →+* W) (ι j i))
    (fun j => map (e : Ω →+* W) (q j)) fun j => v817012 (e : Ω →+* W) (φ j) :=
  ⟨fun j => ⟨(h.pr j).1, w853860 w448229 _ (h.pr j).2⟩, fun j => (h.step j).elim fun c hc => ⟨e c, fun i => by
    have := congrArg (map (e : Ω →+* W)) (hc i)
    rwa [v838904.pull, map_bind₁, map_mul, map_C, map_bind₁, MvPolynomial.map_map, e.comp_algebraMap] at this⟩⟩

theorem v233583 [IsAlgClosed κ] [IsAlgClosed k] [CharZero k] [CharZero W] [Algebra Ω W] [IsScalarTower κ Ω W] (ρ : k →+* Ω)
    {φ : ℕ → v838904 k 1} (h : w947295 f b m ι q fun j => v817012 ρ (φ j)) {n : ℕ} {M₀ : Matrix (Fin 2) (Fin 2) Ω} (h0 : M₀.det ≠ 0)
    (h3 : ∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M₀ *ᵥ v) (comp (fun j => v817012 ρ (φ j)) n).v511422 = 0)
    {w t : Fin 2 → W} (hw : AlgebraicIndependent Ω w) (ht : t = (v957874 M₀ h0).v987712 w) (j : ℕ) :
    ∃ U : Set W, U.Finite ∧ ∀ (Ψ : W →ₐ[κ] W) (a : W), a ≠ 0 → Ψ ∘ v749107 (ι 0) t = a • (f.pow j).v987712 (v749107 (ι 0) t) →
      map (algebraMap Ω W) (q 0) ∣ up W (f.pow j) (v182749 Ψ (map (algebraMap Ω W) (q 0))) →
      Ψ (w 0 / w 1) ∈ U ∧ ∃ Θ : v838904 k 1, Θ.d = (f.pow j).d ∧ ∃ c : W, c ≠ 0 ∧ Ψ ∘ w = c • (v817012 ρ Θ).v987712 t := by
  obtain ⟨𝓝, fin, w286357⟩ := norm ((algebraMap Ω W).comp ρ) (comp (fun s => φ (j + s)) n).w854214 (v838904.w258796 _)
  obtain ⟨y, hy⟩ : ∃ y : Fin 2 → W, y = (v817012 ρ (comp φ j)).v987712 t := ⟨_, rfl⟩
  refine ⟨_, fin.image fun L => (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 0 / (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 1,
    fun Ψ a a0 hx hq => ?_⟩
  have H : w947295 f b m (fun j i => map (algebraMap Ω W) (ι j i)) (fun j => map (algebraMap Ω W) (q j))
    fun j => v817012 (algebraMap Ω W) (v817012 ρ (φ j)) := w051531 w448229 (IsScalarTower.toAlgHom κ Ω W) h
  obtain ⟨e, he⟩ : ∃ e, e = (Ψ : W →+* W).comp (algebraMap Ω W) := ⟨_, rfl⟩
  have H' : w947295 f b m (fun j i => map e (ι j i)) (fun j => map e (q j)) fun j => v817012 e (v817012 ρ (φ j)) :=
    he ▸ w051531 w448229 (Ψ.comp (IsScalarTower.toAlgHom κ Ω W)) h
  have S := w097779 H j
  have pi : ∀ j (s : Fin 2 → W), v749107 (fun l => map (algebraMap Ω W) (ι j l)) s = v749107 (ι j) s := fun j s =>
    _root_.funext fun l => aeval_map_algebraMap W s _
  obtain ⟨em, M, hM, e1, w399938, -⟩ := v387518 w448229 (w097779 (w405506 H j) n) (w097779 H' n) (S.w373349 ((h.pr 0).2.hom.2.map e) fun s => by
    have := on S.pr hq s
    rwa [w051246, MvPolynomial.map_map, ← he] at this)
  beta_reduce at em e1 w399938
  rw [w853507, w961281, w853507 (algebraMap Ω W), w853507 ρ fun s => φ (j + s), w961281, w961281, MvPolynomial.map_map] at w399938
  have r := fun v w573381 => w399938 (M₀.map e *ᵥ (e ∘ v)) (Eq.trans (congrArg (eval · _) (_root_.funext (e.map_mulVec M₀ v)).symm)
    ((w201548 e _ _).trans ((congrArg e (h3 v w573381)).trans (map_zero e))))
  obtain ⟨L, l1, w702372, ν, hν⟩ := w286357 (M * M₀.map e) (by
    rw [det_mul, ← e.mapMatrix_apply, ← e.map_det]; exact mul_ne_zero hM ((_root_.map_ne_zero e).2 h0)) (by
    have c : ∀ a b : Ω, e ∘ ![a, b] = ![e a, e b] := fun a b => _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rintro _ (rfl | rfl | rfl) <;> rw [← mulVec_mulVec]
    · simpa only [c, map_one, map_zero] using r _ (.inl rfl)
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inl rfl))
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inr rfl)))
  obtain ⟨c, c0, hc⟩ := S.app
  have w456038 := hc t
  beta_reduce at w456038
  rw [pi, pi, w853507, w853507, w301755, ← hy] at w456038
  have w475049 : v749107 (ι j) (M *ᵥ (Ψ ∘ t)) = Ψ ∘ v749107 (ι 0) t := (pi j _).symm.trans ((e1 _).symm.trans (_root_.funext fun l =>
    (eval_map _ _ _).trans (he ▸ (map_aeval t (Ψ : W →+* W) _).symm)))
  obtain ⟨D, w109557, hD⟩ := inj (h.pr j).2
  have yi : AlgebraicIndependent Ω y := hy ▸ w437624 _ (ht ▸ w437624 _ hw)
  obtain ⟨μ, hμ⟩ := v477196 (u := y) (v := M *ᵥ (Ψ ∘ t)) (fun z => yi.ne_zero 0 (congrFun z 0)) ((mul_eq_zero.1 (hD W y _ (a / c)
    (div_ne_zero a0 c0) (by rw [w475049, hx, w456038, smul_smul, div_mul_cancel₀ _ c0]))).resolve_left
      fun z => w109557 (yi.eq_zero_of_aeval_eq_zero _ z))
  have w303567 : Ψ ∘ t = M₀.map e *ᵥ (Ψ ∘ w) := _root_.funext fun l => by
    rw [ht, w036717, he]; exact (Ψ : W →+* W).map_mulVec _ _ _
  have w824431 : Ψ ∘ w = (ν * μ) • L.map ((algebraMap Ω W).comp ρ) *ᵥ y := by
    rw [mul_smul, ← mulVec_smul _ μ, ← hμ, w303567, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← smul_mulVec, hν, one_mulVec]
  have n0 : ν * μ ≠ 0 := left_ne_zero_of_mul ((congrFun w824431 0).symm.trans_ne ((_root_.map_ne_zero Ψ).2 (hw.ne_zero 0)))
  refine ⟨⟨L, l1, ?_⟩, (comp φ j).v115946 (v957874 L w702372), ?_, _, n0, by rw [w728732, v838904.w755973, ← hy, w821347, w824431]⟩
  · rw [map_div₀]
    exact (mul_div_mul_left _ _ n0).symm.trans (congrArg₂ (· / ·) (congrFun w824431 0) (congrFun w824431 1)).symm
  · have := (w097779 h j).v957260
    rw [w853507, show m j = m 0 from em, mul_comm (m 0)] at this
    exact (mul_one _).trans (Nat.eq_of_mul_eq_mul_right (h.pr 0).2.v585129 this)

end
end w901613.w736679
