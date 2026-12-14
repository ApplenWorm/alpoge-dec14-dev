import P.M20730
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure w194980 (Ω : Matrix ι ι ℤ) (χ : (ι → ℤ) → ℂ) (J : Matrix ι ι ℝ) (Θ : (ι → ℂ) → ℂ) : Prop where
  form : w042895 Ω
  sq : J * J = -1
  sp : Jᵀ * w093127 Ω + w093127 Ω * J = 0
  w524161 : ∀ m, χ m * χ m = 1
  w499379 : Θ ∈ v549765 Ω J
  law : ∀ m, L Ω (w684624 m) Θ = χ m • Θ
  ne : Θ ≠ 0
  uniq : ∀ f ∈ v549765 Ω J, (∀ m, L Ω (w684624 m) f = χ m • f) → ∃ c : ℂ, f = c • Θ

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ : (ι → ℂ) → ℂ}

theorem w042895.self (h : w042895 Ω) (x : ι → ℂ) : v407895 Ω x x = 0 := by linear_combination (1 / 2) * h.v473848 x x
theorem w621164 {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {c : ℂ} :
    L Ω x f = c • f ↔ ∀ y, f (y + x) = c * ex (v407895 Ω x y / 2) * f y := by
  have key : ∀ y, ex (v407895 Ω x y / 2) * ex (-v407895 Ω x y / 2) = 1 := fun y => by
    rw [← w958366, ← w287139]; congr 1; ring
  refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
  · have := congrFun h y
    simp only [v043278, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ex (v407895 Ω x y / 2) * this - f (y + x) * key y
  · simp only [v043278, Pi.smul_apply, smul_eq_mul, h y]
    linear_combination c * f y * key y
theorem w600464 (w513829 : J * J = -1) (q : ι → ℂ) : v708981 J *ᵥ (v708981 J *ᵥ q + I • q) = I • (v708981 J *ᵥ q + I • q) := by
  rw [mulVec_add, mulVec_mulVec, ← map_mul, w513829, mulVec_smul, smul_add, smul_smul, I_mul_I]
  simp [neg_mulVec, add_comm]

namespace w194980
variable (D : w194980 Ω χ J Θ)
include D
theorem w436866 (m m' : ι → ℤ) : χ m * χ m' = ex (v407895 Ω (w684624 m) (w684624 m') / 2) * χ (m + m') := by
  have := w539369 D.form (w684624 m) (w684624 m') Θ
  rw [← map_add, D.law, D.law, map_smul, D.law, smul_smul, smul_smul] at this
  rw [mul_comm]; exact smul_left_injective ℂ D.ne this
theorem w871555 (m : ι → ℤ) : χ (m + m) = 1 := by
  have := D.w436866 m m
  rw [D.w524161, D.form.self, zero_div, w287139, one_mul] at this; exact this.symm
theorem w908020 : χ 0 = 1 := by simpa using D.w871555 0
theorem w096947 (m m' : ι → ℤ) : χ (m + (m' + m')) = χ m := by
  have := D.w436866 m (m' + m')
  obtain ⟨n, hn⟩ := w351397 Ω (w854902 m) (w854902 m')
  rw [D.w871555, map_add, w830697, hn, add_self_div_two, w158689] at this
  simpa using this.symm
theorem w640621 (m : ι → ℤ) (y : ι → ℂ) : Θ (y + w684624 m) = χ m * ex (v407895 Ω (w684624 m) y / 2) * Θ y := w621164.1 (D.law m) y
theorem w663959 {v : ι → ℂ} (w573381 : v ∈ w091238 ι) (y : ι → ℂ) : Θ (y + (2 : ℂ) • v) = ex (v407895 Ω v y) * Θ y := by
  obtain ⟨m, rfl⟩ := w573381
  rw [two_smul, ← map_add, D.w640621, D.w871555, map_add, w537553, add_self_div_two, one_mul]
theorem w443008 {N : ℕ} {y v : ι → ℂ} (hy : (N : ℂ) • y ∈ w091238 ι) (w573381 : v ∈ w091238 ι) : Θ (y + (2 * N : ℂ) • v) = Θ y := by
  obtain ⟨n, hn⟩ := w351397 Ω w573381 hy
  rw [mul_smul, D.w663959 (w841239 N w573381), w201544, ← w163786, hn, w158689, one_mul]
theorem w655533 {y v : ι → ℂ} (hy : w492462 y) (w573381 : v ∈ w091238 ι) : ‖Θ (y + v)‖ = ‖Θ y‖ := by
  have h1 := w378713 Ω (w750747 w573381).v153280 hy
  obtain ⟨m, rfl⟩ := w573381
  have h2 : ‖χ m‖ = 1 := by
    have := congrArg norm (D.w524161 m)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ m)]
  rw [D.w640621, norm_mul, norm_mul, h2, w023310]; simp [h1]
theorem split (y : ι → ℂ) : ∃ r v, w492462 r ∧ v708981 J *ᵥ v = I • v ∧ y = r + v := by
  refine ⟨v054026 ((fun i => (y i).re) - J *ᵥ fun i => (y i).im), _, w602175 _, w600464 D.sq (v054026 fun i => (y i).im), ?_⟩
  rw [w647910]; ext i; apply Complex.ext <;> simp [v054026]

theorem w014148 {p : ι → ℂ} (hp : w492462 p) (h : ∀ y, w276576 y → ‖Θ (y + p)‖ = ‖Θ y‖) (i : ι) : ∃ n : ℤ, p i = n := by
  have hc := D.w499379.1.1
  have hf := w993605 D.form D.w499379 p
  set f := L Ω p Θ with hfd
  have h1 : ∀ y, ‖f y‖ = ‖Θ y‖ := fun y => by
    obtain ⟨r, v, hr, w573381, rfl⟩ := D.split y
    have : ‖Θ (r + p)‖ = ‖Θ r‖ := w098150 (isClosed_eq (by fun_prop) (by fun_prop)) h hr
    rw [hf.2 v w573381, D.w499379.2 v w573381, norm_mul, norm_mul, hfd, v043278, norm_mul, this, w023310 (-v407895 Ω p r / 2)]
    simp [w378713 Ω hp hr]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y ≠ 0 := hy
  have h2 : ∀ q, f (y + q) * Θ y = f y * Θ (y + q) := fun q => by
    have hA := hf.1.2 y q
    have hB := D.w499379.1.2 y q
    have w713276 : ∀ᶠ ζ : ℂ in 𝓝 0, Θ (y + ζ • q) ≠ 0 := hB.continuous.continuousAt.eventually_ne (by simpa using hy)
    have h3 := eventually_eq_of_isLocalMax_norm (f := fun ζ : ℂ => f (y + ζ • q) / Θ (y + ζ • q)) (c := 0)
      (w713276.mono fun ζ h => (hA ζ).div (hB ζ) h)
      (w713276.mono fun ζ h => by simp [h1, h, hy])
    have h4 : (fun ζ : ℂ => f (y + ζ • q) * Θ y) = fun ζ : ℂ => f y * Θ (y + ζ • q) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun x _ => (hA.mul_const _).analyticAt x)
        (fun x _ => (hB.const_mul _).analyticAt x) ?_
      filter_upwards [h3, w713276] with ζ h h'
      simp only [zero_smul, add_zero] at h
      rw [div_eq_div_iff h' hy] at h; exact h
    simpa using congrFun h4 1
  have hyp : Θ (y + p) ≠ 0 := fun h0 => hy (by have := h1 y; rw [hfd, v043278, h0] at this; simpa using this.symm)
  set m : ι → ℤ := (-Ω) *ᵥ Pi.single i 1
  have h5 := h2 (w684624 m)
  have hχ : χ m ≠ 0 := left_ne_zero_of_mul_eq_one (D.w524161 m)
  rw [hfd, v043278, v043278, add_right_comm, D.w640621, D.w640621] at h5
  obtain ⟨n, hn⟩ := w623490 (a := -v407895 Ω p (y + w684624 m) / 2 + v407895 Ω (w684624 m) (y + p) / 2)
    (b := -v407895 Ω p y / 2 + v407895 Ω (w684624 m) y / 2) (by
      rw [w958366, w958366]
      refine mul_right_cancel₀ (mul_ne_zero hχ (mul_ne_zero hy hyp)) ?_
      linear_combination h5)
  have w911673 : v407895 Ω p (w684624 m) = p i := by
    rw [← w313727, D.form.v757872]; simp [dotProduct, w252276, Pi.single_apply]
  refine ⟨-n, ?_⟩
  simp only [w830697] at hn
  push_cast; linear_combination -hn - w911673 + (1 / 2) * D.form.v473848 p (w684624 m)

theorem proj {f : (ι → ℂ) → ℂ} (hf : f ∈ v549765 Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (w684624 (((2 * E : ℕ) : ℤ) • m)) f = f) :
    Θ ∈ Submodule.span ℂ {h | ∃ x, w276576 x ∧ h = L Ω x f} := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (w684624 m) with hM
  have w432643 : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := w351397 Ω (w854902 m) (w854902 m')
    simp only [hM, LinearMap.smul_apply, map_smul, w539369 D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← w958366, add_halves, w158689]
    have h2 := D.w436866 m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let w199037 : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + w199037 m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + w199037 m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, w199037, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + w199037 m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.w871555, one_smul]
    rw [w432643, h1, ← w432643, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.w908020, w404298, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have w209814 : ∀ m, ψ (k ⬝ᵥ w199037 m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (w199037 m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := w871141 (-Ω) *ᵥ ((e : ℂ)⁻¹ • w684624 (lift k)) with hx
  have hxq : w276576 x := ((w750747 (w854902 _)).v964276 (NeZero.pos e)).mul _
  have hψ : ∀ m, ψ (k ⬝ᵥ w199037 m) = ex (v407895 Ω (w684624 m) x) := fun m => by
    have : k ⬝ᵥ w199037 m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, w199037]
    rw [this, hx, D.form.v757872, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, w252276, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ v549765 Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (w993605 D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (w993605 D.form hGH x) fun m => by
    conv_rhs => rw [← w209814 m]
    simp only [hM, LinearMap.smul_apply, map_smul, w539369 D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (v407895 Ω (w684624 m) x) * ex (v407895 Ω x (w684624 m) / 2) = ex (v407895 Ω (w684624 m) x / 2) := by
      rw [← w958366]; congr 1; linear_combination (1 / 2) * D.form.v473848 x (w684624 m)
    linear_combination -this - ex (v407895 Ω (w684624 m) x) * ex (v407895 Ω x (w684624 m) / 2) * D.w524161 m
  have hc0 : c ≠ 0 := fun h => w570471 x hk (by rw [hc, h, zero_smul])
  rw [← Submodule.smul_mem_iff _ hc0, ← hc]
  simp only [G, map_sum, map_smul, hM, LinearMap.smul_apply, w539369 D.form]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hxq.add (w750747 (w854902 _)), rfl⟩)))
end w194980

theorem w332125 (x y : ι ⊕ ι → ℂ) :
    v407895 (fromBlocks Ω 0 0 Ω) x y = v407895 Ω (x ∘ .inl) (y ∘ .inl) + v407895 Ω (x ∘ .inr) (y ∘ .inr) := by
  simp [v407895, dotProduct, mulVec, w899086]
theorem w334973 (v : ι ⊕ ι → ℂ) : v708981 (fromBlocks J 0 0 J) *ᵥ v = I • v ↔
    v708981 J *ᵥ (v ∘ .inl) = I • (v ∘ .inl) ∧ v708981 J *ᵥ (v ∘ .inr) = I • (v ∘ .inr) := by
  simp [funext_iff, dotProduct, mulVec, w399747]
theorem w194980.v227210 (D : w194980 Ω χ J Θ) : w194980 (fromBlocks Ω 0 0 Ω) (fun m => χ (m ∘ .inl) * χ (m ∘ .inr))
    (fromBlocks J 0 0 J) (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have w670618 : w093127 (fromBlocks Ω 0 0 Ω) = fromBlocks (w093127 Ω) 0 0 (w093127 Ω) := by
    ext (i | i) (j | j) <;> simp [w610740]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v w573381 y => ?_⟩, fun m => w621164.2 fun y => ?_,
    Function.ne_iff.2 ⟨Sum.elim y₀ y₀, mul_ne_zero hy hy⟩, fun f hf hl => ?_⟩
  · simp [fromBlocks_transpose, D.form.w313531, fromBlocks_neg]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.form.sq]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.sq]
  · simp [w670618, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, D.sp]
  · linear_combination χ (m ∘ .inr) * χ (m ∘ .inr) * D.w524161 (m ∘ .inl) + D.w524161 (m ∘ .inr)
  · have := (D.w499379.1.comp (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ ι)) 0).mul
      (D.w499379.1.comp (LinearMap.funLeft ℂ ℂ Sum.inr) 0)
    simp only [add_zero] at this; exact this
  · obtain ⟨h1, h2⟩ := (w334973 v).1 w573381
    change Θ (y ∘ .inl + v ∘ .inl) * Θ (y ∘ .inr + v ∘ .inr) = _
    rw [D.w499379.2 _ h1, D.w499379.2 _ h2, w332125, neg_add, add_div, w958366]; ring
  · change Θ (y ∘ .inl + w684624 (m ∘ .inl)) * Θ (y ∘ .inr + w684624 (m ∘ .inr)) = _
    rw [D.w640621, D.w640621, w332125, add_div, w958366]
    change _ = _ * (ex (v407895 Ω (w684624 (m ∘ .inl)) _ / 2) * ex (v407895 Ω (w684624 (m ∘ .inr)) _ / 2)) * _
    ring
  · have h1 : ∀ z, ∃ c : ℂ, (fun y => f (Sum.elim y z)) = c • Θ := fun z => by
      refine D.uniq _ ⟨?_, fun v w573381 y => ?_⟩ fun m => w621164.2 fun y => ?_
      · convert hf.1.comp (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).mulVecLin (Sum.elim 0 z) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim v 0) ((w334973 _).2 ⟨w573381, by simp⟩) (Sum.elim y z)
        rw [w332125] at this
        simpa [w907494, ← Sum.elim_add_add] using this
      · have := w621164.1 (hl (Sum.elim m 0)) (Sum.elim y z)
        have h : w684624 (Sum.elim m 0 : ι ⊕ ι → ℤ) = Sum.elim (w684624 m) 0 := by ext (i | i) <;> simp [w252276]
        rw [h, w332125] at this
        simpa [w907494, ← Sum.elim_add_add, D.w908020] using this
    have h2 : ∃ c : ℂ, (fun z => f (Sum.elim y₀ z)) = c • Θ := by
      refine D.uniq _ ⟨?_, fun v w573381 y => ?_⟩ fun m => w621164.2 fun y => ?_
      · convert hf.1.comp (fromRows (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).mulVecLin (Sum.elim y₀ 0) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim 0 v) ((w334973 _).2 ⟨by simp, w573381⟩) (Sum.elim y₀ y)
        rw [w332125] at this
        simpa [w907494, ← Sum.elim_add_add] using this
      · have := w621164.1 (hl (Sum.elim 0 m)) (Sum.elim y₀ y)
        have h : w684624 (Sum.elim 0 m : ι ⊕ ι → ℤ) = Sum.elim (0 : ι → ℂ) (w684624 m) := by ext (i | i) <;> simp [w252276]
        rw [h, w332125] at this
        simpa [w907494, ← Sum.elim_add_add, D.w908020] using this
    obtain ⟨c, hc⟩ := h2
    refine ⟨c / Θ y₀, funext fun y => ?_⟩
    obtain ⟨c', hc'⟩ := h1 (y ∘ .inr)
    have a1 := congrFun hc' (y ∘ .inl)
    have a2 := congrFun hc' y₀
    have a3 := congrFun hc (y ∘ .inr)
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl_inr] at a1 a2 a3 ⊢
    field_simp
    linear_combination Θ y₀ * a1 - Θ (y ∘ .inl) * a2 + Θ (y ∘ .inl) * a3

end w810138.w994896
