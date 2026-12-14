import P.M79674
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ w223361 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem w314672 (D : w194980 Ω χ J Θ) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) : ∃ e : ι → ℤ,
    ((∀ m, χ (γ *ᵥ m) = χ m) → e = 0) ∧ ∀ m, χ (γ *ᵥ m) * χ m = ex (v407895 Ω (w684624 m) ((2 : ℂ)⁻¹ • w684624 e)) := by
  classical
  have n0 : ∀ m, χ m ≠ 0 := fun m => left_ne_zero_of_mul_eq_one (D.w524161 m)
  let a : ι → ℤ := fun i => if χ (γ *ᵥ Pi.single i 1) * χ (Pi.single i 1) = 1 then 0 else 1
  refine ⟨(-Ω) *ᵥ a, fun h => ?_, fun m => ?_⟩
  · rw [show a = 0 from funext fun i => if_pos (by rw [h, D.w524161]), mulVec_zero]
  rw [← w313727, ← mulVec_smul, D.form.v757872]
  refine w316673 (φ := fun m => χ (γ *ᵥ m) * χ m) (fun m => mul_ne_zero (n0 _) (n0 _)) (fun x z => ?_) (fun i => ?_) m
  · obtain ⟨n, hn⟩ := w351397 Ω (w854902 x) (w854902 z)
    have h1 := D.w436866 (γ *ᵥ x) (γ *ᵥ z)
    rw [← w313727, ← w313727, w550969, ← w425287, ← map_mul, ← map_mul, hγ, ← v407895, ← mulVec_add] at h1
    rw [mul_mul_mul_comm, h1, D.w436866 x z, mul_mul_mul_comm, ← w958366, add_halves, hn, w158689, one_mul]
  · simp only [a, Pi.smul_apply, w252276]
    split_ifs with h
    · simp [h, w287139, -mulVec_single]
    · rw [(mul_self_eq_one_iff.1 (by rw [mul_mul_mul_comm, D.w524161, D.w524161, one_mul])).resolve_left h, ex, ← exp_pi_mul_I]
      congr 1; simp; ring
theorem w178939 (D : w194980 Ω χ J Θ) (D' : w194980 Ω χ J' w223361) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (w513829 : w093127 γ * J = J' * w093127 γ) {x : ι → ℂ} (hx : ∀ m, χ (γ *ᵥ m) * χ m = ex (v407895 Ω (w684624 m) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, w223361 (w871141 γ *ᵥ y) = c * L Ω x Θ y := by
  have F := D.form
  have ha : (w871141 γ)ᵀ * w871141 Ω * w871141 γ = w871141 Ω := by rw [← w425287, ← map_mul, ← map_mul, hγ]
  have hl : ∀ m, L Ω (w684624 m) (fun y => w223361 (w871141 γ *ᵥ y)) = χ (γ *ᵥ m) • fun y => w223361 (w871141 γ *ᵥ y) := fun m =>
    funext fun y => by rw [w284096 ha, w313727, D'.law]; rfl
  obtain ⟨c, hc⟩ := D.uniq _ (w993605 F (w870706 ha (by rw [← w779682, ← map_mul, ← map_mul, w513829]) D'.w499379) (-x)) fun m => by
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.w524161 (γ *ᵥ m))) ?_
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.w524161 m)) ?_
    change _ • _ • _ = _ • _ • _
    rw [smul_comm (χ (γ *ᵥ m)) (χ m), ← map_smul (L Ω (-x)), ← hl, w539369 F, w539369 F, add_comm (-x)]
    simp only [smul_smul, ← mul_assoc, D.w524161, one_mul]
    rw [mul_comm (χ m), hx, ← w958366, ← neg_one_smul ℂ x, w201544, w163786]
    congr 2; linear_combination (1 / 2) * F.v473848 x (w684624 m)
  have e := congrArg (L Ω x) hc
  rw [w539369 F, add_neg_cancel, w404298, ← neg_one_smul ℂ x, w163786, F.self, mul_zero, zero_div, w287139, one_smul, map_smul] at e
  refine ⟨c, fun h => D'.ne (funext fun y => ?_), congrFun e⟩
  simpa [h, (w011361 F ha).2, -mul_neg] using congrFun e ((-(w871141 Ω * (w871141 γ)ᵀ * w871141 Ω)) *ᵥ y)
omit [DecidableEq ρ] in
theorem w325772.pull {ρ' : Type} [Fintype ρ'] (l : w325772 Ω σ Θ w223361 u κ v v' s s' B C) (μ : Matrix ρ ρ' ℤ) :
    w325772 Ω σ Θ w223361 u κ (v * w646542 μ) (v' * w646542 μ) ((w646542 μ)ᵀ * s * w646542 μ) ((w646542 μ)ᵀ * s' * w646542 μ) (fun K => B K * μ)
      fun K => μᵀ * C K * μ := fun N K a b m hm => by
  have d : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ ((w646542 μ)ᵀ * X * w646542 μ) *ᵥ m = (w646542 μ *ᵥ m) ⬝ᵥ X *ᵥ w646542 μ *ᵥ m := fun X => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]
  simp only [w110250, w999007, ← Matrix.sub_mul, ← Matrix.mul_sub, d]
  simpa only [← mulVec_mulVec] using l N K a b _ (w150065 μ hm)

def v510590 {ι ρ R : Type} (y : ι × ρ → R) (j : ρ) (i : ι) : R := y (i, j)
def e721402 {ι R : Type} [Zero R] (j : ρ) (x : ι → R) (p : ι × ρ) : R := if p.2 = j then x p.1 else 0
def w236842 {ι R : Type} [Zero R] (ρ : Type) [DecidableEq ρ] (X : Matrix ι ι R) : Matrix (ι × ρ) (ι × ρ) R :=
  blockDiagonal fun _ => X
def w857491 {ι : Type} (ρ : Type) [Fintype ρ] (Θ : (ι → ℂ) → ℂ) (y : ι × ρ → ℂ) : ℂ := ∏ j, Θ (v510590 y j)
omit [DecidableEq ι] in
theorem w910294 {R : Type} [CommRing R] (X : Matrix ι ι R) (y : ι × ρ → R) (j : ρ) : v510590 (w236842 ρ X *ᵥ y) j = X *ᵥ v510590 y j := by
  ext i; simp [v510590, w236842, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem w613309 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (X : Matrix ι ι R) :
    (w236842 ρ X).map f = w236842 ρ (X.map f) := blockDiagonal_map _ _ (map_zero f)
theorem w435620 (X : Matrix ι ι ℤ) : w871141 (w236842 ρ X) = w236842 ρ (w871141 X) := w613309 (Int.castRingHom ℂ) X
theorem w595015 (X : Matrix ι ι ℤ) : w093127 (w236842 ρ X) = w236842 ρ (w093127 X) := w613309 (Int.castRingHom ℝ) X
theorem w573015 (X : Matrix ι ι ℝ) : v708981 (w236842 ρ X) = w236842 ρ (v708981 X) := w613309 ofRealHom X
omit [DecidableEq ι] in
theorem w267958 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : w236842 ρ X * w236842 ρ Y = w236842 ρ (X * Y) := (blockDiagonal_mul _ _).symm
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem w037137 {R : Type} [CommRing R] (X : Matrix ι ι R) : (w236842 ρ X)ᵀ = w236842 ρ Xᵀ := blockDiagonal_transpose _
omit [Fintype ι] [Fintype ρ] in
theorem w275459 {R : Type} [CommRing R] : w236842 ρ (-1 : Matrix ι ι R) = -1 :=
  (blockDiagonal_neg _).trans (congrArg _ blockDiagonal_one)
theorem w753776 (x y : ι × ρ → ℂ) : v407895 (w236842 ρ Ω) x y = ∑ j, v407895 Ω (v510590 x j) (v510590 y j) := by
  simp only [v407895, w435620, ← w910294]
  simp [dotProduct, Fintype.sum_prod_type_right, v510590]
theorem w375358 {α : Type} (t : Finset α) (f : α → ℂ) : ex (∑ j ∈ t, f j) = ∏ j ∈ t, ex (f j) := by
  simp [ex, Finset.mul_sum, exp_sum]
theorem w884999 (f : (ι → ℂ) → ℂ) (x y : ι × ρ → ℂ) : L (w236842 ρ Ω) x (w857491 ρ f) y = ∏ j, L Ω (v510590 x j) f (v510590 y j) := by
  simp only [v043278, Finset.prod_mul_distrib, ← w375358, w753776, ← Finset.sum_div, Finset.sum_neg_distrib]; rfl
omit [Fintype ρ] in
theorem w912475 {ι R : Type} [Zero R] (j j' : ρ) (x : ι → R) : v510590 (e721402 j x) j' = if j' = j then x else 0 := by
  ext i; simp only [v510590, e721402]; split_ifs <;> rfl
theorem w090221 (j : ρ) (x : ι → ℂ) (y : ι × ρ → ℂ) : v407895 (w236842 ρ Ω) (e721402 j x) y = v407895 Ω x (v510590 y j) := by
  rw [w753776, Finset.sum_eq_single j (fun b _ h => by rw [w912475, if_neg h, w907494]) (by simp), w912475, if_pos rfl]
theorem w857203 {ι ρ : Type} {c : ℂ} {y : ι × ρ → ℂ} : c • y ∈ w091238 (ι × ρ) ↔ ∀ j, c • v510590 y j ∈ w091238 ι := by
  refine ⟨fun ⟨m, h⟩ j => ⟨v510590 m j, funext fun i => congrFun h (i, j)⟩, fun h => ?_⟩
  choose m hm using h
  exact ⟨fun p => m p.2 p.1, funext fun p => congrFun (hm p.2) p.1⟩
theorem w194980.pow (D : w194980 Ω χ J Θ) : w194980 (w236842 ρ Ω) (fun m => ∏ j, χ (v510590 m j)) (w236842 ρ J) (w857491 ρ Θ) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v w573381 y => ?_⟩, fun m => funext fun y => ?_,
    Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩, fun f hf hl => ?_⟩
  · rw [w037137, D.form.w313531]; exact blockDiagonal_neg _
  · rw [w267958, D.form.sq, w275459]
  · rw [w267958, D.sq, w275459]
  · rw [w595015, w037137, w267958, w267958, eq_neg_of_add_eq_zero_left D.sp]
    exact add_eq_zero_iff_eq_neg.2 (blockDiagonal_neg _)
  · simp only [← Finset.prod_mul_distrib, D.w524161, Finset.prod_const_one]
  · have : ∀ t : Finset ρ, w932335 fun y : ι × ρ → ℂ => ∏ j ∈ t, Θ (v510590 y j) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using w090922 1
      | insert j t h ih =>
        have := (D.w499379.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0).mul ih
        simp only [add_zero, Finset.prod_insert h] at this ⊢; exact this
    exact this _
  · rw [w753776, ← Finset.sum_neg_distrib, Finset.sum_div, w375358, w857491, w857491, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => D.w499379.2 (v510590 v j) (by rw [← w910294, ← w573015, w573381]; rfl) _
  · rw [w884999, Pi.smul_apply, w857491, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law (v510590 m j)) _
  · have w986238 : ∀ (j : ρ) (x z : ι → ℂ), e721402 j (x + z) = e721402 j x + e721402 j z := fun j x z => by
      ext p; simp only [e721402, Pi.add_apply]; split_ifs <;> simp
    have h1 : ∀ (j : ρ) (w : ι × ρ → ℂ), v510590 w j = 0 → ∃ c : ℂ, (fun z => f (e721402 j z + w)) = c • Θ := fun j w hw => by
      have e : ∀ z, v510590 (e721402 j z + w) j = z := fun z => by
        ext i; simpa [v510590, e721402] using congrFun hw i
      refine D.uniq _ ⟨hf.1.comp ⟨⟨e721402 j, w986238 j⟩, fun c x => by ext p; simp [e721402]⟩ w, fun v w573381 z => ?_⟩
        fun m => w621164.2 fun z => ?_
      · have := hf.2 (e721402 j v) (by
          ext ⟨i, j'⟩
          refine congrFun (?_ : v510590 (v708981 (w236842 ρ J) *ᵥ e721402 j v) j' = I • v510590 (e721402 j v) j') i
          rw [w573015, w910294, w912475]; split_ifs <;> simp [w573381]) (e721402 j z + w)
        rwa [w090221, e, add_right_comm, ← w986238] at this
      · have := w621164.1 (hl (e721402 j m)) (e721402 j z + w)
        rwa [show w684624 (e721402 j m) = e721402 j (w684624 m) by ext p; simp [e721402, w252276], w090221, e, add_right_comm, ← w986238,
          Finset.prod_eq_single j (fun b _ h => by rw [w912475, if_neg h, D.w908020]) (by simp), w912475, if_pos rfl] at this
    have h2 : ∀ (y : ι × ρ → ℂ) (t : Finset ρ), f y * Θ y₀ ^ t.card =
        (f fun p => if p.2 ∈ t then y₀ p.1 else y p) * ∏ j ∈ t, Θ (v510590 y j) := fun y t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t h ih =>
        obtain ⟨c, hc⟩ := h1 j (fun p => if p.2 = j then 0 else if p.2 ∈ t then y₀ p.1 else y p) (by ext; simp [v510590])
        have a1 : (f fun p => if p.2 ∈ t then y₀ p.1 else y p) = c * Θ (v510590 y j) :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [e721402, v510590, e, h])) (congrFun hc _)
        have a2 : (f fun p => if p.2 ∈ insert j t then y₀ p.1 else y p) = c * Θ y₀ :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [e721402, e])) (congrFun hc _)
        rw [Finset.card_insert_of_notMem h, Finset.prod_insert h, pow_succ, ← mul_assoc, ih, a1, a2]; ring
    refine ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card ρ, funext fun y => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy)]
    simpa [w857491] using h2 y Finset.univ
theorem w261007 {N : ℕ} {X Y : Matrix ι ι ℤ} (h : w217210 N X Y) : w217210 N (w236842 ρ X) (w236842 ρ Y) :=
  w545402.2 (by rw [w256488, w256488, w613309, w613309, w862089.1 h])
theorem Val.pow (h : Val σ Θ w223361 u κ) : Val σ (w857491 ρ Θ) (w857491 ρ w223361) (fun N => w236842 ρ (u N)) (κ ^ Fintype.card ρ) :=
  ⟨pow_ne_zero _ h.1, fun N K a b y hy => by
    simp only [w857491, map_prod, h.2 N K a b _ (w857203.1 hy _), Finset.prod_mul_distrib, w435620, w910294, Finset.prod_const,
      Finset.card_univ]⟩
theorem w568688.pow (h : w568688 Ω σ Θ w223361 u) : w568688 (w236842 ρ Ω) σ (w857491 ρ Θ) (w857491 ρ w223361) fun N => w236842 ρ (u N) := by
  obtain ⟨κ, V⟩ := h.val
  refine ⟨fun N N' a b => w261007 (h.w555095 N N' a b), fun N hN => (h.mul N hN).imp fun k a => ⟨a.1, ?_⟩, _, Val.pow V⟩
  rw [w037137, w267958, w267958, show k • w236842 ρ Ω = w236842 ρ (k • Ω) from (blockDiagonal_smul k _).symm]; exact w261007 a.2
theorem w930795 {N : ℕ} {y y' : ι × ρ → ℂ} {c : ρ → ℂ} (h : ∀ j, w508730 Ω σ Θ w223361 u N (v510590 y j) (v510590 y' j) (c j)) :
    w508730 (w236842 ρ Ω) σ (w857491 ρ Θ) (w857491 ρ w223361) (fun N => w236842 ρ (u N)) N y y' (∏ j, c j) := fun x hx => by
  simp only [w884999, map_prod, h _ _ (w857203.1 hx _), Finset.prod_mul_distrib, w435620, w910294]
theorem w428393.w939029 (S : w428393 Ω σ Θ w223361 u κ) : w824036 (w236842 ρ Ω) σ (w857491 ρ Θ) (w857491 ρ w223361) fun N => w236842 ρ (u N) := by
  intro N y p q a b hN hy hp hq h1 h2
  obtain ⟨χ', J', D'⟩ := S.D'
  choose x hx x0 using fun j => S.F.v164908 N (y := v510590 y j) fun i => hy (i, j)
  have col : ∀ {p a}, w508730 (w236842 ρ Ω) σ (w857491 ρ Θ) (w857491 ρ w223361) (fun N => w236842 ρ (u N)) (2 * N) y p a → ∀ j, ∃ c,
      w508730 Ω σ Θ w223361 u (2 * N) (v510590 y j) (v510590 p j) c := fun {p a} h j => by
    refine ⟨a * (∏ l ∈ Finset.univ.erase j, L Ω (w871141 (u (2 * (2 * N) ^ 2)) *ᵥ x l) w223361 (v510590 p l)) /
      ∏ l ∈ Finset.univ.erase j, σ (L Ω (x l) Θ (v510590 y l)), fun z hz => ?_⟩
    have e : ∀ l, v510590 (fun r : ι × ρ => Function.update x j z r.2 r.1) l = Function.update x j z l := fun _ => rfl
    have := h (fun r => Function.update x j z r.2 r.1) (w857203.2 fun l => by
      rw [e, Function.update_apply]; split_ifs; exacts [hz, hx l])
    simp only [w884999, map_prod, w435620, w910294, e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
      map_mul] at this
    have w855738 : ∀ F : ρ → (ι → ℂ) → ℂ, ∏ l ∈ Finset.univ.erase j, F l (Function.update x j z l) =
        ∏ l ∈ Finset.univ.erase j, F l (x l) := fun F =>
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [w855738 fun l w => σ (L Ω w Θ (v510590 y l)), w855738 fun l w => L Ω (w871141 (u (2 * (2 * N) ^ 2)) *ᵥ w) w223361 (v510590 p l)] at this
    rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero σ).2 (x0 l)), this]; ring
  choose c1 g1 using col h1
  choose c2 g2 using col h2
  choose w hw e _ using fun j => S.v584265 hN (fun i => hy (i, j)) (fun i => hp (i, j)) (fun i => hq (i, j)) (g1 j) (g2 j)
  have w573381 : (fun r : ι × ρ => w r.2 r.1) ∈ w091238 (ι × ρ) := by
    rw [← one_smul ℂ (fun r : ι × ρ => w r.2 r.1)]; exact w857203.2 fun j => by rw [one_smul]; exact hw j
  obtain rfl : q = p + (2 * N : ℂ) • fun r : ι × ρ => w r.2 r.1 := funext fun r => congrFun (e r.2) r.1
  exact ⟨_, w573381, rfl, (h2.const (h1.shift D'.pow w573381) ⟨fun r => x r.2 r.1, w857203.2 hx, by
    rw [w884999]; exact Finset.prod_ne_zero_iff.2 fun j _ => x0 j⟩).2⟩
def w427383 {ι ρ R : Type} (X : Matrix ι ρ R) : Matrix (ι × ρ) Unit R := Matrix.of fun p _ => X p.1 p.2
def w932147 {R : Type} [CommRing R] (X : Matrix ρ ρ R) : Matrix Unit Unit R := Matrix.of fun _ _ => X.trace
theorem w325772.pow (l : w325772 Ω σ Θ w223361 u κ v v' s s' B C) : w325772 (w236842 ρ Ω) σ (w857491 ρ Θ) (w857491 ρ w223361) (fun N => w236842 ρ (u N))
    (κ ^ Fintype.card ρ) (w427383 v) (w427383 v') (w932147 s) (w932147 s') (fun K => w427383 (B K)) fun K => w932147 (C K) := fun N K a b m hm => by
  have e1 : ∀ (X : Matrix ι ρ ℂ) j, v510590 (w427383 X *ᵥ m) j = X *ᵥ Pi.single j (m ()) := fun X j => by
    ext i; simp [v510590, w427383, mulVec, dotProduct, Pi.single_apply]
  have e2 : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ w932147 X *ᵥ m = ∑ j, Pi.single j (m ()) ⬝ᵥ X *ᵥ Pi.single j (m ()) := fun X => by
    simp [w932147, mulVec, dotProduct, Pi.single_apply, trace, Finset.mul_sum, Finset.sum_mul]
  have w694113 : w932147 s' - w646542 (w932147 (C K)) = w932147 (s' - w646542 (C K)) := by ext; simp [w932147, w646542, trace]
  obtain ⟨n, hn⟩ := hm
  convert w930795 (y := w427383 v *ᵥ m) (y' := w427383 (v' - w646542 (B K)) *ᵥ m) fun j => (e1 _ j).symm ▸ (e1 _ j).symm ▸
    l N K a b (Pi.single j (m ())) ⟨Pi.single j (n ()), by
      ext i; by_cases h : i = j <;> simp [w252276, h]; exact congrFun hn ()⟩ using 1
  · rfl
  beta_reduce
  rw [w694113, e2, e2, w753776, show w646542 (w427383 (B K)) = w427383 (w646542 (B K)) from rfl]
  simp only [e1, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← map_prod, ← w375358, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.prod_const, Finset.card_univ]

end w810138.w994896
