import P.M44587

namespace w242173.K

open Complex Matrix Topology

theorem w844847 {E A : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have w802905 : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have w538570 : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have w674330 : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have w399631 : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := w674330 (x + y) x a (by simpa using b)
    have q := w674330 (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have w514551 : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨w617143, w020316⟩, w209388⟩, w574720⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (w802905 0)).inter_of_isOpen_right (d2 t) (w538570 t)).nonempty
    have a := w399631 _ _ w617143 w020316
    have b := w399631 _ _ w209388 w574720
    have c := w399631 _ _ w617143 w209388
    have d := w399631 _ _ w020316 w574720
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, w514551, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, w514551, w399631 _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem w637329 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    w605986 isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

theorem w350773 (s t : ℂ) : ex (s + t) = ex s * ex t := by
  simp only [ex, mul_add, Complex.exp_add]

theorem w384041 (s : ℂ) : ex s ≠ 0 := Complex.exp_ne_zero _

theorem w156590 : ex 0 = 1 := by simp [ex]

omit [DecidableEq n] in
theorem w102953 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem w417129 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem w439616 (r : ℝ) (a b : V n) : sym (r • a) b = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w536117 (r : ℝ) (a b : V n) : sym a (r • b) = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w821491 (a b : V n) : sym a b = - sym b a := by
  simp only [sym]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem w313575 (a : V n) : sym a 0 = 0 := by simp [sym]

theorem w466175 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem w458608 (h : w421579 Ω) (l : (n → ℤ) × (n → ℤ)) (y : V n) :
    w385834 Ω (y + w502884 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (w502884 l) y : ℝ)) * w385834 Ω y := by
  have := congrFun (h.w518426 l) y
  simp only [v159054, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← w350773]
  simp [w156590]

theorem w578542 (h : w421579 Ω) {a b c d : V n} (hs : a + b + c + d = 0) :
    w750543 Ω 1 fun x => w385834 Ω ((1 / 2 : ℝ) • x + a) * w385834 Ω ((1 / 2 : ℝ) • x + b) *
      w385834 Ω ((1 / 2 : ℝ) • x + c) * w385834 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.w867373
  have := w750543.v227210 (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ => h) (l := fun _ => 1)
    (G := fun i => v159054 1 (![a, b, c, d] i) (w385834 Ω)) (fun i => h.w499379.v159054 h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, w439616,
        w536117, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, v159054, LinearMap.smul_apply, LinearMap.id_apply, ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : ex (sym a y) * ex (sym b y) * ex (sym c y) * ex (sym d y) = 1 := by
    rw [← w350773, ← w350773, ← w350773, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← w102953, ← w102953, ← w102953, hs, w821491,
      w313575]
    simp [w156590]
  linear_combination (-(w385834 Ω (y + a) * w385834 Ω (y + b) * w385834 Ω (y + c) * w385834 Ω (y + d))) * e

theorem w535682 (h : w421579 Ω) (hm : Even m) (h0 : m ≠ 0) {a b c d : V n} (hs : a + b + c + d = 0) :
    ∃ e : w529675 n m → ℂ, ∀ x : V n, ∑ i, e i * v821038 m Ω x i =
      w385834 Ω ((m / 2 : ℝ) • x + a) * w385834 Ω ((m / 2 : ℝ) • x + b) *
      w385834 Ω ((m / 2 : ℝ) • x + c) * w385834 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ := h.v814383 hm h0 (w578542 h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • w502884 l) =
        (1 / 2 : ℝ) • x + w502884 ((k : ℤ) • l) := by
      ext i <;> simp [w502884] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • w502884 l = (2 : ℝ) • w502884 ((k : ℤ) • l) := by
      ext i <;> simp [w502884] <;> ring
    simp only [v159054, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have w694113 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at w694113
    subst w694113
    simp only [add_right_comm y (w502884 l'), w458608 h]
    have s := w466175 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : ex ((1 : ℝ) * sym ((2 : ℝ) • w502884 l') ((2 : ℝ) • y)) * ex (-(sym (w502884 l') (y + a) : ℝ)) *
        ex (-(sym (w502884 l') (y + b) : ℝ)) * ex (-(sym (w502884 l') (y + c) : ℝ)) *
        ex (-(sym (w502884 l') (y + d) : ℝ)) = 1 := by
      have z : sym (w502884 l') a + sym (w502884 l') b + sym (w502884 l') c + sym (w502884 l') d = 0 := by
        rw [← w417129, ← w417129, ← w417129, hs, w313575]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← w350773, ← w350773, ← w350773, ← w350773, ← w156590]
      congr 1
      simp only [w417129, w439616, w536117]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (w385834 Ω (y + a) * w385834 Ω (y + b) * w385834 Ω (y + c) * w385834 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end w242173.K
