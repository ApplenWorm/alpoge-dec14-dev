import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import P.M65588

section

open w403962.w730371
namespace w403962.w732699

open Complex Matrix Topology

theorem w526416 {E A : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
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

theorem w681862 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    w261537 isOpen_univ hf.differentiableOn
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

omit [DecidableEq n] in
theorem w757611 (a b c : w340506 n) :
    w040172 (a + b) c = w040172 a c + w040172 b c := by
  simp only [w040172, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem w100087 (a b c : w340506 n) :
    w040172 a (b + c) = w040172 a b + w040172 a c := by
  simp only [w040172, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem w074269 (r : ℝ) (a b : w340506 n) :
    w040172 (r • a) b = r * w040172 a b := by
  simp only [w040172, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w822242 (r : ℝ) (a b : w340506 n) :
    w040172 a (r • b) = r * w040172 a b := by
  simp only [w040172, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w464743 (a b : w340506 n) :
    w040172 a b = - w040172 b a := by
  simp only [w040172]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem w497796 (a : w340506 n) : w040172 a 0 = 0 := by simp [w040172]

theorem w948477 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem w510129 (h : w021954 Ω) (l : (n → ℤ) × (n →
    ℤ)) (y : w340506 n) :
    w498431 Ω (y + w099752 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * w244397
      (-(w040172 (w099752 l) y : ℝ)) * w498431 Ω y := by
  have := congrFun (h.w065110 l) y
  simp only [w360844, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← w928827]
  simp [w922061]

theorem w022774 (h : w021954 Ω) {a b c d : w340506 n}
    (hs : a + b + c + d = 0) :
    w547856 Ω 1 fun x => w498431 Ω ((1 / 2 : ℝ) • x + a) * w498431 Ω
      ((1 / 2 : ℝ) • x + b) *
      w498431 Ω ((1 / 2 : ℝ) • x + c) * w498431 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.w643088
  have := w547856.v227210 (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ =>
    h) (l := fun _ => 1)
    (G := fun i => w360844 1 (![a, b, c, d] i) (w498431 Ω)) (fun i =>
      h.w515119.w360844 h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, w074269,
        w822242, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, w360844, LinearMap.smul_apply, LinearMap.id_apply,
    ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : w244397 (w040172 a y) * w244397 (w040172 b y) * w244397
    (w040172 c y) * w244397 (w040172 d y) = 1 := by
    rw [← w928827, ← w928827, ← w928827, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← w757611, ← w757611, ← w757611, hs, w464743,
      w497796]
    simp [w922061]
  linear_combination (-(w498431 Ω (y + a) * w498431 Ω (y + b) * w498431 Ω
    (y + c) * w498431 Ω (y + d))) * e

theorem w378932 (h : w021954 Ω) (hm : Even m) (h0 : m ≠ 0)
    {a b c d : w340506 n} (hs : a + b + c + d = 0) :
    ∃ e : v892385 n m → ℂ, ∀ x : w340506 n, ∑ i, e i * w456002 m Ω x i =
      w498431 Ω ((m / 2 : ℝ) • x + a) * w498431 Ω ((m / 2 : ℝ) • x + b) *
      w498431 Ω ((m / 2 : ℝ) • x + c) * w498431 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ :=
    h.w358674 hm h0 (w022774 h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • w099752 l) =
        (1 / 2 : ℝ) • x + w099752 ((k : ℤ) • l) := by
      ext i <;> simp [w099752] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • w099752 l = (2 : ℝ) • w099752 ((k : ℤ) • l) := by
      ext i <;> simp [w099752] <;> ring
    simp only [w360844, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have w694113 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at w694113
    subst w694113
    simp only [add_right_comm y (w099752 l'), w510129 h]
    have s := w948477 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : w244397 ((1 : ℝ) * w040172 ((2 : ℝ) • w099752 l') ((2 : ℝ) • y)) * w244397
      (-(w040172 (w099752 l') (y + a) : ℝ)) *
        w244397 (-(w040172 (w099752 l') (y + b) : ℝ)) * w244397
          (-(w040172 (w099752 l') (y + c) : ℝ)) *
        w244397 (-(w040172 (w099752 l') (y + d) : ℝ)) = 1 := by
      have z : w040172 (w099752 l') a + w040172
        (w099752 l') b + w040172 (w099752 l') c + w040172
        (w099752 l') d = 0 := by
        rw [← w100087, ← w100087, ← w100087, hs,
          w497796]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← w928827, ← w928827, ← w928827, ← w928827, ← w922061]
      congr 1
      simp only [w100087, w074269, w822242]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (w498431 Ω (y + a) * w498431 Ω (y + b) * w498431 Ω
      (y + c) * w498431 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end w403962.w732699

end

section

open w403962.v227629
namespace w403962.w732699

open Complex ComplexConjugate NumberField
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : w456366 →+* ℂ}

open Matrix in
theorem w599606 {n : Type} [Fintype n] [DecidableEq n]
    {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : w340506 n → ℂ} (h : w021954 Ω) (h' : w021954 Ω') (hm : Even m)
      (hF : w547856 Ω 1 F) (hF' : w547856 Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, w360844 1 ((m : ℝ) • w099752 l) F = F) (hl' : ∀ l,
      w360844 1 ((m : ℝ) • w099752 l) F' = F')
    (T : w340506 n →ₗ[ℝ] w340506 n) (Λ : AddSubgroup (w340506 n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (w099752 l) = w099752 (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (w099752 l) = (m : ℝ) • w099752 l' → ∃ l'',
      w099752 l = (m : ℝ) • w099752 l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (w244397 (w040172 a b)) = w244397 (w040172 (T a) (T b)))
    (h₅ : ∀ l, w099752 l ∈ Λ) (h₆ : ∀ b : v892385 n m, w680086 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (w498431 Ω a) = d * w498431 Ω' (T a) := by
  have k : (Fintype.card (v892385 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((w929528 (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := w783622 h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := w182677 b
  have hu' : (m : ℝ) • T (w680086 b) = w099752 (u + (2 : ℤ) • U u) := by
    rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := w738263 h' hm hF' hl' hu'
  choose r hr using fun c : v892385 n m => w158364 (m := m)
    (w881019 c + (2 : ℤ) • U (w881019 c))
  choose w hw using fun c => hr c 0
  simp only [show w881019 (0 : v892385 n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (w881019 c + (-1 : ℤ) • w881019 c') (w c + (-1 : ℤ) • w c') (by
      rw [w340534, w896139, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [w340534, w896139]
      push_cast
      module)
    rw [← Int.cast_natCast, ← w896139] at hl
    exact w936155 (l := l) (by rw [← w143605 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (w498431 Ω a) = c * c₁ * w498431 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - w680086 b))
    have e' := congrFun hc' (T (a - w680086 b))
    rw [w518363, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => w244397 (-2 * w040172 (T (w680086 b))
        (w099752 (w881019 c))) • w007435 (w881019 c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ =>
      (w862701 hm hl' hu' (w881019 (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [w377745, w007435, w360844, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (w232323 (w040172 (T (w680086 b))
      (T (a - w680086 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (w881019 l))
    rw [map_neg, map_add, w684154, w684154, w626434,
      w626434, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), w667545,
      map_zpow₀, map_neg,
      map_one, ← w667545,
        w205253 (s := ((w881019 l + (2 : ℤ) • U (w881019 l)).1 ⬝ᵥ
        (w881019 l + (2 : ℤ) • U (w881019 l)).2 :
          ℤ)) (t := ((w881019 l).1 ⬝ᵥ (w881019 l).2 : ℤ))
        ((w881019 l).1 ⬝ᵥ (U (w881019 l)).2 + (U (w881019 l)).1 ⬝ᵥ
          (w881019 l).2 + 2 * ((U (w881019 l)).1 ⬝ᵥ (U (w881019 l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end w403962.w732699

end
