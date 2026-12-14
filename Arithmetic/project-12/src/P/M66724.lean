import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w814078

def w084172 (b : ℤ) (γ : Γ) : Prop := γ = 0 ∨ b ≤ w875373 γ

theorem w127348 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [w875373]

theorem w295601 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, w127348, w127348, w127348, toAdd_mul, ofLex_add, Prod.snd_add]; ring

theorem w291038 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w127348]; simp

theorem w234412 {x : Γ} (hx : x ≠ 0) : w875373 x⁻¹ = -w875373 x := by
  have h := w295601 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, w291038] at h; linarith

theorem w752792 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x / y) = w875373 x - w875373 y := by
  rw [div_eq_mul_inv, w295601 hx (inv_ne_zero hy), w234412 hy]; ring

theorem w650837 {x : Γ} (hx : x ≠ 0) (k : ℕ) : w875373 (x ^ k) = k * w875373 x := by
  induction k with
  | zero => simp [w291038]
  | succ k ih => rw [pow_succ, w295601 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem w948084 {x y : Γ} (hx : x ≠ 0) (hl : w553964 x = w553964 y) (h : x ≤ y) : w875373 y ≤ w875373 x := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [w127348, w127348]
  have hl' : (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 := by
    simpa [w553964] using hl
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases (Prod.Lex.le_iff).mp h with h | h
  · exact absurd hl' (ne_of_lt h)
  · linarith [h.2]

theorem w084172.mul {b c : ℤ} {x y : Γ} (hx : w084172 b x) (hy : w084172 c y) : w084172 (b + c) (x * y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  by_cases h1 : y = 0; · left; simp [h1]
  rcases hx with hx | hx; · exact absurd hx h0
  rcases hy with hy | hy; · exact absurd hy h1
  right; rw [w295601 h0 h1]; omega

theorem w084172.pow {b : ℤ} {x : Γ} (hx : w084172 b x) (k : ℕ) : w084172 (k * b) (x ^ k) := by
  by_cases h0 : x = 0
  · rcases k with _ | k
    · right; simp [w291038]
    · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [w650837 h0]; exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem w084172.v964276 {b c : ℤ} {x y : Γ} (hx : w084172 b x) (hy : y ≠ 0) (hc : w875373 y ≤ c) :
    w084172 (b - c) (x / y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [w752792 h0 hy]; omega

theorem w084172.max {b : ℤ} {x y : Γ} (hx : w084172 b x) (hy : w084172 b y) : w084172 b (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem w084172.mono {b c : ℤ} {x : Γ} (hx : w084172 b x) (h : c ≤ b) : w084172 c x := by
  rcases hx with hx | hx; · left; exact hx
  right; omega

theorem w084172.v479243 {ι : Type} [Fintype ι] [Nonempty ι] {b : ℤ} {f : ι → Γ} (h : ∀ i, w084172 b (f i)) :
    w084172 b (Finset.univ.sup f) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]; exact h i

theorem w084172.v558824 {b : ℤ} {x y : Γ} (hl : w553964 x = w553964 y) (h : x ≤ y) (hy : w084172 b y) : w084172 b x := by
  by_cases hx : x = 0; · left; exact hx
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  rcases hy with hy | hy; · exact absurd hy hy0
  right; have := w948084 hx hl h; omega

theorem w094607 : w553964 (1 : Γ) = 0 := by
  unfold w553964; split_ifs with h
  · exact absurd h one_ne_zero
  · rfl

section V
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)

theorem w084172.add (w573381 : ∀ g, w553964 (v g) = 0) {b : ℤ} {x y : F} (hx : w084172 b (v x)) (hy : w084172 b (v y)) :
    w084172 b (v (x + y)) := by
  have hm : w553964 (Max.max (v x) (v y)) = 0 := by
    rcases max_choice (v x) (v y) with h | h <;> rw [h, w573381]
  exact w084172.v558824 (by rw [w573381, hm]) (v.map_add x y) (w084172.max hx hy)

theorem w084172.v480196 {b : ℤ} {x : F} (hx : w084172 b (v x)) : w084172 b (v (-x)) := by
  rwa [Valuation.map_neg]

theorem w084172.v121055 (w573381 : ∀ g, w553964 (v g) = 0) {b : ℤ} {x y : F} (hx : w084172 b (v x)) (hy : w084172 b (v y)) :
    w084172 b (v (x - y)) := by
  rw [sub_eq_add_neg]; exact w084172.add v w573381 hx (w084172.v480196 v hy)

theorem w084172.self (x : Γ) : w084172 (w875373 x) x := Or.inr le_rfl

theorem w595928 (w573381 : ∀ g, w553964 (v g) = 0) {x : F} (hx : x ≠ 0) (h : v x ≤ 1) : 0 ≤ w875373 (v x) := by
  have := w948084 ((v.ne_zero_iff).mpr hx) (by rw [w573381, w094607]) h
  rw [w291038] at this; exact this

theorem w226269 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (v (x * y)) = w875373 (v x) + w875373 (v y) := by
  rw [v.map_mul, w295601 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

theorem w450434 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (v (x / y)) = w875373 (v x) - w875373 (v y) := by
  rw [v.map_div, w752792 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

variable (D : Derivation K F F) (n e : ℤ)

theorem w670510 (hD : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → n ≤ w875373 (v (D g))) ∧
    n - e ≤ w875373 (v (D g)) - w875373 (v g)) {x : F} (hx : x ≠ 0) :
    w084172 (n - min e (max (w875373 (v x)) (-w875373 (v x)))) (v (v407895 D x)) := by
  by_cases h0 : D x = 0; · left; simp [v407895, h0]
  right
  have hom : w875373 (v (v407895 D x)) = w875373 (v (D x)) - w875373 (v x) := w450434 v h0 hx
  rw [hom]
  have h2 := (hD x h0).2
  rcases le_or_gt 0 (w875373 (v x)) with h | h
  · have := (hD x h0).1 h; omega
  · have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
    have w793388 : D x⁻¹ = -(D x / x ^ 2) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
    have w396767 : D x⁻¹ ≠ 0 := by rw [w793388]; exact neg_ne_zero.mpr (div_ne_zero h0 (pow_ne_zero _ hx))
    have w731994 : w875373 (v x⁻¹) = -w875373 (v x) := by
      rw [v.map_inv, w234412 ((v.ne_zero_iff).mpr hx)]
    have h3 := (hD x⁻¹ w396767).1 (by omega)
    rw [w793388, Valuation.map_neg, v.map_div, v.map_pow,
      w752792 ((v.ne_zero_iff).mpr h0) (pow_ne_zero _ ((v.ne_zero_iff).mpr hx)),
      w650837 ((v.ne_zero_iff).mpr hx)] at h3
    push_cast at h3; omega

end V

section J
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
  (D : Derivation K F F) (δ : F → F) (n e : ℤ)

def w557745 (o : ℤ) : ℤ := n - min e (Max.max o (-o))

theorem w423714 (w573381 : ∀ g, w553964 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g) {g : F} (hg : g ≠ 0) :
    w084172 0 (v (δ g / g)) := by
  by_cases h0 : δ g = 0; · left; simp [h0]
  right; rw [w450434 v h0 hg]
  have := w948084 ((v.ne_zero_iff).mpr h0) (by rw [w573381, w573381]) (hδ g); omega

theorem w136698 (w573381 : ∀ g, w553964 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → n ≤ w875373 (v (D g))) ∧ n - e ≤ w875373 (v (D g)) - w875373 (v g))
    (h2 : (2 : F) ≠ 0) (w254570 : w875373 (v 2) = 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w084172 (min (w557745 n e (w875373 (v g))) (w557745 n e (w875373 (v h)))) (v (w403562 D δ g h)) := by
  have hs : symbol D δ g h = δ g / g * v407895 D h - δ h / h * v407895 D g := by
    simp only [symbol, v407895]; field_simp
  have a1 : w084172 (w557745 n e (w875373 (v h))) (v (δ g / g * v407895 D h)) := by
    rw [v.map_mul]; simpa [w557745] using w084172.mul (w423714 v δ w573381 hδ hg) (w670510 v D n e hD hh)
  have a2 : w084172 (w557745 n e (w875373 (v g))) (v (δ h / h * v407895 D g)) := by
    rw [v.map_mul]; simpa [w557745] using w084172.mul (w423714 v δ w573381 hδ hh) (w670510 v D n e hD hg)
  have a3 := w084172.v121055 v w573381 (a1.mono (min_le_right _ _)) (a2.mono (min_le_left _ _))
  rw [← hs] at a3
  have := w084172.v964276 a3 ((v.ne_zero_iff).mpr h2) (le_of_eq w254570)
  rw [← v.map_div] at this; simpa [w403562] using this

end J

section M
variable {F : Type} [Field F]

theorem w234468 (L : List F) (p : Fin L.length) : L.get p ∈ w111896 400 L := by
  refine ⟨fun k => if k = p then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_single p (fun k _ hk => by simp [hk]) (by simp)]; simp

theorem w914102 (L : List F) : (1 : F) ∈ w111896 400 L :=
  ⟨fun _ => 0, fun k => by simp, by simp⟩

theorem w467370 (L : List F) (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ w111896 400 L := by
  refine ⟨fun k => if k = p then 1 else if k = q then -1 else 0,
    fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_mul p q hpq (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
  simp [hpq.symm, div_eq_mul_inv]

theorem w493035 {L : List F} {x : F} (hx : x ∈ L) : x ∈ w111896 400 L := by
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx; exact w234468 L p

theorem w770038 {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) :
    x / y ∈ w111896 400 L := by
  by_cases hxy : x = y
  · rw [hxy, div_self hy0]; exact w914102 L
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hy
  exact w467370 L p q (fun h => hxy (by rw [h]))

end M

section G
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
  (u : Fin 4 → F)

theorem w206807 (i : Fin 4) : u i ∈ w083519 D δ u :=
  List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
theorem v857575 (i j : Fin 4) : u i + u j ∈ w083519 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem w844179 (i j : Fin 4) : v407895 D (u i / u j) ∈ w083519 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem w645524 (i j k : Fin 4) : w403562 D δ (u i / u k) (u j / u k) ∈ w083519 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩))
theorem w826639 (i : Fin 3) : w793085 D δ (w694462 i u) ∈ w083519 D δ u :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end G

section S
variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure w767388 (v w : Valuation F Γ) (D : Derivation K F F) (δ : F → F) (n e a m0 : ℤ)
    (u : Fin 4 → F) : Prop where
  w573381 : ∀ g, w553964 (v g) = 0
  w333840 : w897359 D u
  he : 0 ≤ e
  ha : 0 ≤ a
  hD : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → n ≤ w875373 (v (D g))) ∧ n - e ≤ w875373 (v (D g)) - w875373 (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  h2 : (2 : F) ≠ 0
  w254570 : w875373 (v 2) = 0
  t1 : ∀ i, w875373 (w (u i)) = w875373 (v (u i))
  t2 : ∀ i j, w875373 (w (u i + u j)) = w875373 (v (u i + u j))
  w823203 : ∀ i j, w875373 (w (v407895 D (u i / u j))) = w875373 (v (v407895 D (u i / u j)))
  w748634 : ∀ i j k, w875373 (w (w403562 D δ (u i / u k) (u j / u k))) = w875373 (v (w403562 D δ (u i / u k) (u j / u k)))
  x1 : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1
  w838305 : ∀ i j k, w ((u i + u j) / u k) ≤ 1 → v ((u i + u j) / u k) ≤ 1
  hnA : w875373 (n746359 w u) = m0
  ord : ∀ i, w875373 (v (u i)) - m0 = 0 ∨ a ≤ w875373 (v (u i)) - m0

theorem w877134 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w499819 {D : Derivation K F F} {u : Fin 4 → F} (h : w897359 D u) (σ : Perm (Fin 4)) :
    w897359 D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun h' => hij (σ.injective h'))
  w727026 := by
    obtain ⟨i, j, hij⟩ := h.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem w767388.v639631 {v w : Valuation F Γ} {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ}
    {u : Fin 4 → F} (h : w767388 v w D δ n e a m0 u) (σ : Perm (Fin 4)) :
    w767388 v w D δ n e a m0 (u ∘ σ) where
  w573381 := h.w573381
  w333840 := w499819 h.w333840 σ
  he := h.he
  ha := h.ha
  hD := h.hD
  hδ := h.hδ
  h2 := h.h2
  w254570 := h.w254570
  t1 i := h.t1 (σ i)
  t2 i j := h.t2 (σ i) (σ j)
  w823203 i j := h.w823203 (σ i) (σ j)
  w748634 i j k := h.w748634 (σ i) (σ j) (σ k)
  x1 i j := h.x1 (σ i) (σ j)
  w838305 i j k := h.w838305 (σ i) (σ j) (σ k)
  hnA := by rw [w877134]; exact h.hnA
  ord i := h.ord (σ i)

theorem w084172.v159054 {v w : Valuation F Γ} {b : ℤ} {x : F} (ht : w875373 (w x) = w875373 (v x)) (h : w084172 b (v x)) :
    w084172 b (w x) := by
  by_cases hx : x = 0; · left; simp [hx]
  rcases h with h | h; · exact absurd h ((v.ne_zero_iff).mpr hx)
  right; omega

end S

section D
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem w767388.w542918 (h : w767388 v w D δ n e a m0 u) : n746359 w u ≠ 0 := by
  have : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.w333840.ne 0))) this)

theorem w767388.v665726 (h : w767388 v w D δ n e a m0 u) : ∃ j, w875373 (v (u j)) = m0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  refine ⟨j, ?_⟩; rw [← h.t1, ← h.hnA]; unfold w469703.n746359; rw [hj]

theorem w767388.v585129 (h : w767388 v w D δ n e a m0 u) (i : Fin 4) : 0 ≤ w875373 (v (u i)) - m0 := by
  rcases h.ord i with h' | h' <;> linarith [h.ha]

theorem w767388.w061647 (h : w767388 v w D δ n e a m0 u) {x y : F} (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (w875373 (v x)) (w875373 (v y)) ≤ w875373 (v (x + y)) := by
  have := w084172.add v h.w573381 ((w084172.self (v x)).mono (min_le_left _ _))
    ((w084172.self (v y)).mono (min_le_right _ _))
  rcases this with h' | h'
  · exact absurd h' ((v.ne_zero_iff).mpr hxy)
  · exact h'

theorem w767388.w473195 (h : w767388 v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (w875373 (v (u i))) (w875373 (v (u j))) ≤ w875373 (v (u i + u j)) :=
  h.w061647 (h.w333840.ne i) (h.w333840.ne j) (h.w333840.off i j hij)

theorem w767388.w881442 (h : w767388 v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (w875373 (v (u i + u j))) (w875373 (v (u j))) ≤ w875373 (v (u i)) := by
  have := h.w061647 (h.w333840.off i j hij) (neg_ne_zero.mpr (h.w333840.ne j)) (by simpa using h.w333840.ne i)
  rwa [Valuation.map_neg, add_neg_cancel_right] at this

theorem w767388.w224517 (h : w767388 v w D δ n e a m0 u) : u 0 + u 1 = -(u 2 + u 3) := by
  have := h.w333840.eq; rw [Fin.sum_univ_four] at this; linear_combination this

theorem w767388.v395425 (h : w767388 v w D δ n e a m0 u) :
    ¬ (0 < w875373 (v (u 0)) - m0 ∧ 0 < w875373 (v (u 1)) - m0 ∧ 0 < w875373 (v (u 3)) - m0) := by
  rintro ⟨h0, h1, h3⟩
  have e2 : u 2 = -(u 0 + u 1 + u 3) := by
    have := h.w333840.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have l : ∀ i, 0 < w875373 (v (u i)) - m0 → w084172 (m0 + 1) (v (u i)) := fun i hi => by
    right; omega
  have := w084172.v480196 v (w084172.add v h.w573381 (w084172.add v h.w573381 (l 0 h0) (l 1 h1)) (l 3 h3))
  rw [← e2] at this
  rcases this with h' | h'; · exact (h.w333840.ne 2) ((v.zero_iff).mp h')
  obtain ⟨j, hj⟩ := h.v665726
  have := h.v585129 0; have := h.v585129 1; have := h.v585129 2; have := h.v585129 3
  fin_cases j <;> simp at hj <;> omega

end D

section C
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem w767388.w690878 (h : w767388 v w D δ n e a m0 u) (k : ℕ) : w875373 (n746359 w u ^ k) ≤ k * m0 := by
  rw [w650837 h.w542918, h.hnA]

theorem w767388.w426214 (h : w767388 v w D δ n e a m0 u) (i : Fin 4) : w084172 (w875373 (v (u i))) (w (u i)) := by
  have := w084172.self (w (u i)); rwa [h.t1] at this

theorem w767388.w236026 (h : w767388 v w D δ n e a m0 u) (i j : Fin 4) :
    w084172 (w557745 n e (w875373 (v (u i)) - w875373 (v (u j)))) (w (v407895 D (u i / u j))) := by
  refine w084172.v159054 (h.w823203 i j) ?_
  have := w670510 v D n e h.hD (div_ne_zero (h.w333840.ne i) (h.w333840.ne j))
  rwa [w450434 v (h.w333840.ne i) (h.w333840.ne j)] at this

theorem w767388.pp (h : w767388 v w D δ n e a m0 u) (i j : Fin 4) :
    w084172 (7 * n + min (a - 7 * e) 0) (w559789.pp D w u i j) := by
  unfold w559789.pp
  rw [w.map_mul, w.map_mul, w.map_pow]
  refine (w084172.v964276 (((h.w426214 i).mul (h.w426214 j)).mul ((h.w236026 i j).pow 7)) (pow_ne_zero 2 h.w542918)
    (h.w690878 2)).mono ?_
  have := h.ord i; have := h.ord j; have := h.he; have := h.ha
  simp only [w557745]; push_cast; omega

theorem w767388.f670928 (h : w767388 v w D δ n e a m0 u) : w084172 (7 * n + min (a - 7 * e) 0) (w559789.f670928 D w u) :=
  w084172.v479243 fun c => h.pp c.1 c.2

theorem w767388.o153732 (h : w767388 v w D δ n e a m0 u) : w084172 (7 * n + min (a - 7 * e) 0) (w559789.o153732 D w u) :=
  w084172.max (h.pp 0 1) (h.pp 2 3)

theorem w767388.w573462 (h : w767388 v w D δ n e a m0 u) : w559789.f670928 D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h.w333840.w727026
  have hp : w559789.pp D w u i j ≠ 0 := by
    unfold w559789.pp
    refine div_ne_zero ((w.ne_zero_iff).mpr ?_) (pow_ne_zero 2 h.w542918)
    exact mul_ne_zero (mul_ne_zero (h.w333840.ne i) (h.w333840.ne j))
      (pow_ne_zero _ (div_ne_zero hij (div_ne_zero (h.w333840.ne i) (h.w333840.ne j))))
  have : w559789.pp D w u i j ≤ w559789.f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w559789.pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) this)

theorem w767388.w336867 (h : w767388 v w D δ n e a m0 u) :
    w084172 (w875373 (v (u 0)) + w875373 (v (u 1)) + w875373 (v (u 2)) + w875373 (v (u 3))) (w (∏ i, u i)) := by
  rw [Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]
  exact (((h.w426214 0).mul (h.w426214 1)).mul (h.w426214 2)).mul (h.w426214 3)

theorem w767388.w779108 (h : w767388 v w D δ n e a m0 u) (i j k : Fin 4) :
    w084172 (min (w557745 n e (w875373 (v (u i)) - w875373 (v (u k)))) (w557745 n e (w875373 (v (u j)) - w875373 (v (u k)))))
      (w (w403562 D δ (u i / u k) (u j / u k))) := by
  refine w084172.v159054 (h.w748634 i j k) ?_
  have := w136698 v D δ n e h.w573381 h.hδ h.hD h.h2 h.w254570 (div_ne_zero (h.w333840.ne i) (h.w333840.ne k))
    (div_ne_zero (h.w333840.ne j) (h.w333840.ne k))
  rwa [w450434 v (h.w333840.ne i) (h.w333840.ne k), w450434 v (h.w333840.ne j) (h.w333840.ne k)] at this

theorem w767388.w648164 (h : w767388 v w D δ n e a m0 u) :
    w084172 (7 * n + min (a - 7 * e) 0) (w559789.w648164 D w δ u) := by
  unfold w559789.w648164
  rw [w.map_mul, w.map_pow]
  refine (w084172.v964276 (h.w336867.mul ((h.w779108 1 2 3).pow 7)) (pow_ne_zero 4 h.w542918) (h.w690878 4)).mono ?_
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.v585129 0; have := h.v585129 1; have := h.v585129 2; have := h.v585129 3
  simp only [w557745]; push_cast; omega

end C

section Z
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem w767388.w021883 (h : w767388 v w D δ n e a m0 u) (i j : Fin 4) :
    w875373 (Max.max (w (u i)) (w (u j))) = min (w875373 (v (u i))) (w875373 (v (u j))) := by
  have key : ∀ i j, w (u i) ≤ w (u j) → w875373 (v (u j)) ≤ w875373 (v (u i)) := fun i j hle => by
    have h1 : w (u i / u j) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.w333840.ne j)))]; exact hle
    have := w595928 v h.w573381 (div_ne_zero (h.w333840.ne i) (h.w333840.ne j)) (h.x1 i j h1)
    rw [w450434 v (h.w333840.ne i) (h.w333840.ne j)] at this; omega
  rcases le_total (w (u i)) (w (u j)) with hle | hle
  · rw [max_eq_right hle, h.t1]; have := key i j hle; omega
  · rw [max_eq_left hle, h.t1]; have := key j i hle; omega

theorem w767388.v081207 (h : w767388 v w D δ n e a m0 u) : v081207 w u ≠ 0 ∧ 0 ≤ w875373 (v081207 w u) ∧
    w875373 (v081207 w u) ≤ w875373 (v (u 0 + u 1)) - m0 := by
  have hm : ∀ i j, Max.max (w (u i)) (w (u j)) ≠ 0 := fun i j => by
    rcases max_choice (w (u i)) (w (u j)) with hc | hc <;> rw [hc] <;>
      exact (w.ne_zero_iff).mpr (h.w333840.ne _)
  have s1 := h.w473195 (i := 0) (j := 1) (by decide)
  have s2 := h.w473195 (i := 2) (j := 3) (by decide)
  have w417024 : w875373 (v (u 0 + u 1)) = w875373 (v (u 2 + u 3)) := by rw [h.w224517, Valuation.map_neg]
  have := h.v585129 0; have := h.v585129 1; have := h.v585129 2; have := h.v585129 3
  unfold w469703.v081207
  rcases min_choice (Max.max (w (u 0)) (w (u 1))) (Max.max (w (u 2)) (w (u 3))) with hc | hc <;>
    rw [hc]
  · refine ⟨div_ne_zero (hm 0 1) h.w542918, ?_⟩
    rw [w752792 (hm 0 1) h.w542918, h.w021883, h.hnA]; omega
  · refine ⟨div_ne_zero (hm 2 3) h.w542918, ?_⟩
    rw [w752792 (hm 2 3) h.w542918, h.w021883, h.hnA]; omega

theorem w767388.w305471 (h : w767388 v w D δ n e a m0 u) (hN : w623087 D w u)
    (hj : w875373 (w (w793085 D δ u)) = w875373 (v (w793085 D δ u))) :
    w084172 (7 * n + min (a - 7 * e) 0) (w ((∏ i, u i) * w793085 D δ u ^ 7) * n746359 w u ^ 3) := by
  have w254759 : u 0 + u 1 ≠ 0 := h.w333840.off 0 1 (by decide)
  have cr : ∀ k, w (u 0 + u 1) < w (u k) → w875373 (v (u k)) ≤ w875373 (v (u 0 + u 1)) := fun k hk => by
    have h1 : w ((u 0 + u 1) / u k) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.w333840.ne k)))]
      exact le_of_lt hk
    have := w595928 v h.w573381 (div_ne_zero w254759 (h.w333840.ne k)) (h.w838305 0 1 k h1)
    rw [w450434 v w254759 (h.w333840.ne k)] at this; omega
  have c1 := cr 1 hN.2.1
  have w915672 := cr 3 hN.2.2
  have w173450 : w084172 (w875373 (v (u 0 + u 1)) + min (w557745 n e (w875373 (v (u 1)) - w875373 (v (u 3))))
      (w557745 n e (w875373 (v (u 0 + u 1)) - w875373 (v (u 3)))) - (w875373 (v (u 1)) + w875373 (v (u 3))))
      (v (w793085 D δ u)) := by
    have := w136698 v D δ n e h.w573381 h.hδ h.hD h.h2 h.w254570 (div_ne_zero (h.w333840.ne 1) (h.w333840.ne 3))
      (div_ne_zero w254759 (h.w333840.ne 3))
    rw [w450434 v (h.w333840.ne 1) (h.w333840.ne 3), w450434 v w254759 (h.w333840.ne 3)] at this
    have hd := w084172.v964276 ((w084172.self (v (u 0 + u 1))).mul this)
      ((v.ne_zero_iff).mpr (mul_ne_zero (h.w333840.ne 1) (h.w333840.ne 3)))
      (le_of_eq (w226269 v (h.w333840.ne 1) (h.w333840.ne 3)))
    rw [← v.map_mul, ← v.map_div] at hd
    simpa [w793085] using hd
  have hw := w084172.v159054 hj w173450
  rw [w.map_mul, w.map_pow]
  refine ((h.w336867.mul (hw.pow 7)).mul (w084172.self (n746359 w u ^ 3))).mono ?_
  rw [w650837 h.w542918, h.hnA]
  have t := h.w881442 (i := 0) (j := 1) (by decide)
  have s := h.w473195 (i := 0) (j := 1) (by decide)
  have w456816 := h.v395425
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.v585129 0; have := h.v585129 1; have := h.v585129 2; have := h.v585129 3
  simp only [w557745]; push_cast; omega

end Z

section R
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

omit [Field F] in
theorem w623313 (x : Fin 4 → F) :
    w023256 x = x ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
  funext i; fin_cases i <;> rfl

theorem w767388.w464955 (h : w767388 v w D δ n e a m0 u)
    (hj : w623087 D w u → w875373 (w (w793085 D δ u)) = w875373 (v (w793085 D δ u)))
    (w532917 : w767388 v w D δ n e a m0 (w023256 u)) :
    w084172 (7 * n + min (a - 7 * e) 0) (w559789.w541482 D w δ u) := by
  unfold w559789.w541482
  split_ifs with hN
  · exact h.w305471 hN (hj hN)
  · exact h.w648164
  · exact w532917.w648164

theorem w767388.w886556 (h : w767388 v w D δ n e a m0 u)
    (hj : w623087 D w u → w875373 (w (w793085 D δ u)) = w875373 (v (w793085 D δ u)))
    (w532917 : w767388 v w D δ n e a m0 (w023256 u)) :
    w084172 (14 * (7 * n + min (a - 7 * e) 0)) (w559789.w450672 D w δ u) ∧ w559789.w450672 D w δ u ≠ 0 := by
  obtain ⟨w125843, w396678, w892879⟩ := h.v081207
  have hjs := h.w464955 hj w532917
  have w254759 : u 0 + u 1 ≠ 0 := h.w333840.off 0 1 (by decide)
  have hX : w (u 0 + u 1) / n746359 w u ≠ 0 := div_ne_zero ((w.ne_zero_iff).mpr w254759) h.w542918
  have w226710 : w875373 (w (u 0 + u 1) / n746359 w u) = w875373 (v (u 0 + u 1)) - m0 := by
    rw [w752792 ((w.ne_zero_iff).mpr w254759) h.w542918, h.t2, h.hnA]
  have w346208 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * w559789.f670928 D w u ^ 2 / w469703.v081207 w u ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h.w573462))
      (pow_ne_zero _ w125843))
  have he := h.he; have ha := h.ha
  unfold w559789.w450672
  refine ⟨w084172.max (w084172.max ?_ ?_) (w084172.max ?_ ?_), ?_⟩
  · exact ((h.f670928.mul h.o153732).pow 7).mono (by push_cast; omega)
  · refine ((w084172.v964276 (((w084172.self _).pow 7).mul (h.f670928.pow 2)) (pow_ne_zero 5 w125843)
      (le_of_eq (w650837 w125843 5))).pow 7).mono ?_
    rw [w226710]; push_cast; omega
  · exact (((((w084172.self (w469703.v081207 w u)).mono w396678).mul h.f670928).pow 6).mul (hjs.pow 8)).mono
      (by push_cast; omega)
  · exact (hjs.pow 14).mono (by push_cast; omega)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w346208) (le_max_of_le_left (le_max_right _ _)))

theorem w767388.w492462 (h : w767388 v w D δ n e a m0 u)
    (hj : ∀ t : Fin 3, w623087 D w (w694462 t u) →
      w875373 (w (w793085 D δ (w694462 t u))) = w875373 (v (w793085 D δ (w694462 t u)))) :
    w084172 (14 * (7 * n + min (a - 7 * e) 0)) (w559789.w492462 D w δ u) ∧ w559789.w492462 D w δ u ≠ 0 := by
  have he := h.he; have ha := h.ha
  unfold w559789.w492462
  split_ifs with hz
  · have g : w767388 v w D δ n e a m0 (w694462 hz.choose u) := h.v639631 _
    have ga : w767388 v w D δ n e a m0 (w023256 (w694462 hz.choose u)) := by
      rw [w623313]; exact g.v639631 _
    exact g.w886556 (hj _) ga
  · refine ⟨((w084172.max h.f670928 (w084172.v479243 fun k => (h.v639631 (Equiv.swap 0 k)).w648164)).pow 14).mono
      (by push_cast; omega), pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h.w573462)
      (le_max_left _ _)))⟩

end R

end w814078

theorem w814078 : w883844 := by
  intro K F _ _ _ _ _ D u w050337 w δ v n e a hP he ha hD hδ w472461 w144707
  have w573381 : ∀ g, w553964 (v g) = 0 := hP.1
  have hmem : ∀ g ∈ w083519 D δ u, w875373 (w g) = w875373 (v g) := fun g hg =>
    (w144707 g (w814078.w493035 hg)).1
  have hx : ∀ x y, x ∈ w083519 D δ u → y ∈ w083519 D δ u → y ≠ 0 → w (x / y) ≤ 1 → v (x / y) ≤ 1 :=
    fun x y hx hy hy0 => (w144707 _ (w814078.w770038 hx hy hy0)).2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    rwa [map_ofNat] at this
  have w254570 : w875373 (v 2) = 0 := by have := hP.2 2; rwa [map_ofNat] at this
  obtain ⟨w500984, -, w462557⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  obtain ⟨w957165, -, w173450⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (u i))
  have lw : ∀ i, w875373 (v (u w500984)) ≤ w875373 (v (u i)) := fun i => by
    have hle : w (u i) ≤ w (u w500984) := by
      rw [← w462557]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have h1 : w (u i / u w500984) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (w050337.ne w500984)))]; exact hle
    have := w814078.w595928 v w573381 (div_ne_zero (w050337.ne i) (w050337.ne w500984))
      (hx _ _ (w814078.w206807 D δ u i) (w814078.w206807 D δ u w500984) (w050337.ne w500984) h1)
    rw [w814078.w450434 v (w050337.ne i) (w050337.ne w500984)] at this; omega
  have lv : ∀ i, w875373 (v (u w957165)) ≤ w875373 (v (u i)) := fun i => by
    have hle : v (u i) ≤ v (u w957165) := by
      rw [← w173450]; exact Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
    exact w814078.w948084 ((v.ne_zero_iff).mpr (w050337.ne i)) (by rw [w573381, w573381]) hle
  have w867565 : w875373 (n746359 v u) = w875373 (n746359 w u) := by
    unfold w469703.n746359; rw [w462557, w173450, hmem _ (w814078.w206807 D δ u w500984)]
    have := lw w957165; have := lv w500984; omega
  have G : w814078.w767388 v w D δ n e a (w875373 (n746359 w u)) u :=
    { w573381 := w573381, w333840 := w050337, he := he, ha := ha, hD := hD, hδ := hδ, h2 := h2, w254570 := w254570
      t1 := fun i => hmem _ (w814078.w206807 D δ u i)
      t2 := fun i j => hmem _ (w814078.v857575 D δ u i j)
      w823203 := fun i j => hmem _ (w814078.w844179 D δ u i j)
      w748634 := fun i j k => hmem _ (w814078.w645524 D δ u i j k)
      x1 := fun i j => hx _ _ (w814078.w206807 D δ u i) (w814078.w206807 D δ u j) (w050337.ne j)
      w838305 := fun i j k =>
        hx _ _ (w814078.v857575 D δ u i j) (w814078.w206807 D δ u k) (w050337.ne k)
      hnA := rfl
      ord := fun i => by have := w472461 i; unfold w559789.v121985 at this; rwa [w867565] at this }
  obtain ⟨h1, h0⟩ := G.w492462 (fun t _ => hmem _ (w814078.w826639 D δ u t))
  rcases h1 with h1 | h1
  · exact absurd h1 h0
  · omega

end w439130.w559789
