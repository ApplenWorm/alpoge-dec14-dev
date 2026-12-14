import P.M66214

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : w280684 D B T}
local notation "ι" => algebraMap K F
def w456816 (a b : K) : Fin 4 → K := ![a - b, a, b, 0]
def w368920 (δ : F → F) (r : K) (i : Fin 4) : F := w456816 (δ (ι 1)) (δ (ι r)) i
variable (D u) in
def w317680 (a b : K) (δ : F → F) : Set F :=
  (⋃ m, Set.image2 (· / ·) {x | x ∈ w344057 (a⁻¹ • D) (v324100 m u) (v324100 m fun i => ι (w456816 1 (b / a) i)) (v324100 m (w368920 δ (b / a))) δ}
    {x | x ∈ w344057 (a⁻¹ • D) (v324100 m u) (v324100 m fun i => ι (w456816 1 (b / a) i)) (v324100 m (w368920 δ (b / a))) δ}) ∪
  ⋃ q : Fin 4 × Fin 4, {w603763 D u (fun i => ι (w456816 a b i)) q.1 q.2, u q.1 / u q.2, ι 2, ι (w456816 a b q.1 - w456816 a b q.2)}
theorem w866361 (a b : K) (δ : F → F) : (w317680 D u a b δ).Finite :=
  (Set.finite_iUnion fun _ => (List.finite_toSet _).image2 _ (List.finite_toSet _)).union
    (Set.finite_iUnion fun _ => Set.toFinite _)
theorem w138554 (c : K) (g : F) : v407895 (c • D) g = ι c * v407895 D g := by
  rw [v407895, v407895, Derivation.smul_apply, Algebra.smul_def, mul_div_assoc]
theorem w246463 (c : K) (δ q : F → F) (g h : F) : v489398 (c • D) δ q g h = ι c ^ 2 * v489398 D δ q g h := by
  simp only [v489398, w138554, w403562, symbol, Derivation.smul_apply, Algebra.smul_def]; ring
theorem w857362 (a b : K) : ∀ i, w456816 (ι a) (ι b) i = ι (w456816 a b i) :=
  v715385 (map_sub _ _ _).symm rfl rfl (map_zero _).symm
theorem w630680 (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : w215611 D u i j = v407895 D (u i / u j) := (w829665 (hu i) (hu j)).symm
theorem w589361 (N : ∀ i, u i ≠ 0) (hB : ∀ i, u i ∈ B) (w022064 : ∀ e i j, u i / u j ∈ w193074 C e) (e : w927134 C) {i j : Fin 4} (c : K)
    (hT : v407895 D (u i / u j) - ι c ∈ w193074 C e) (a : W C e (u i) = W C e (u j)) :
    (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e (v407895 D (u i / u j) - ι c)) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, w747348, -, w462446, -, w623347⟩
  · have : ∀ i, D (u i) / u i ∈ R := fun i => by
      rw [div_eq_mul_inv]; exact mul_mem (r2 _ (r1 _ (hB i)).1).1 (r1 _ (hB i)).2
    rw [w829665 (N i) (N j)]
    exact (r2 _ (sub_mem (sub_mem (this i) (this j)) (R.algebraMap_mem c))).2.2.2
  · have k : v (u i / u j) = 1 := w827733 w747348 (div_ne_zero (N i) (N j)) (by
      rw [← (w623347 _ (w022064 e i j)).1, map_div₀, a, div_self (w893465 _ (N j)).ne', w291038])
    have := w846310 w747348 w462446 1 _ k.le
    rw [one_smul] at this
    rw [(w623347 _ hT).1, v407895, div_eq_mul_inv (D _)]
    exact (w714754 w747348).1 (sub_mem (mul_mem this (w786551 k)) (w558340 w747348 c))

theorem w879437 [IsAlgClosed K] [CharZero K] (s : w559789.w897359 D u) (f : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {a b : K}
    (hB : ∀ m, u m ∈ B ∧ w902096 (a⁻¹ • D) (v324100 m u) ∈ B) (hT : ∀ δ q, w317680 D u a b δ ⊆ T δ q) {l : K → K}
    (hl : ∀ x d c, (C.S x).δ d (ι c) = ι (l c)) (mv : ∃ e : w927134 C, w492574 u (C.S e.1))
    (w597550 : ∀ e m, w943200 u m (W C e) → v364617 u m (W C e)) {L : Γ} (w763331 : L ≠ 0) (w736987 : w875373 L = 0)
    (hL : ∀ x, w265173 u (C.S x).w579066 → (∀ i j, i ≠ j → (C.S x).w579066 (v407895 D (u i / u j)) = L) ∧
      (C.S x).w579066 (w868153 D u) ≤ (C.S x).w579066 2 * L ∧ ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
        (C.S x).w579066 (v489398 D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2)
    {e0 : w927134 C} {v : Valuation F Γ} (w573381 : w222322 (C.S e0.1) (C.q e0.1 e0.2) (w193074 C e0) e0.2 v) (v0 : v (u 0) < n746359 v u)
    (va : v (u 1) = v (u 3) → v (v407895 D (u 1 / u 3) - ι a) < 1) (vb : v (u 2) = v (u 3) → v (v407895 D (u 2 / u 3) - ι b) < 1) :
    ∃ E θ η t, w752523 E u θ η C t := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin 4 → F, ∀ i j, p i j = v407895 D (u i / u j) - ι (w456816 a b i - w456816 a b j) := ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ i j, p i j = w603763 D u (fun i => ι (w456816 a b i)) i j := fun i j => by rw [hp, w603763, w630680 s.ne, map_sub]
  have tm : ∀ e i j, p i j ∈ w193074 C e ∧ u i / u j ∈ w193074 C e ∧ ι 2 ∈ w193074 C e ∧ ι (w456816 a b i - w456816 a b j) ∈ w193074 C e :=
    fun e i j => ⟨hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inl (hp' i j)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inl rfl)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inl rfl))⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  have N : w102596 u C := ⟨s.ne, fun e i j => (tm e i j).2.1, w597550, mv⟩
  have two : ∀ x, (C.S x).w579066 2 = (C.S C.root).w579066 2 := fun x => by
    simpa only [map_ofNat] using w595864 C 2 (fun e => (tm e 0 0).2.2.1) C.root x
  have t0 := (w893465 (C.S C.root).w579066 (two_ne_zero (α := F))).ne'
  have w802353 := fun j => w008118 (j := j) s.ne fun i j => (w573381.2.2.2.2 _ (N.w022064 e0 i j)).2
  have s0 : w943200 u 0 (W C e0) := (w046069 _ _ _).lt_of_ne fun z => v0.ne (w802353 0 z)
  have w012489 : v364617 u 0 v := fun i hi => w802353 i (w597550 e0 0 s0 i hi)
  have co : ∀ i j k, p i k - p i j = p j k := fun i j k => by simp only [hp', w603763, w215611]; ring
  have pa : ∀ I J : Fin 4 → Fin 4, (∀ m, I m ≠ m ∧ J m ≠ m) → v (p (I 0) (J 0)) < 1 →
      (∀ m, p (I m) (J m) = p (I 0) (J 0) ∨ p (I 0) (J 0) - p (I m) (J m) = w868153 D u) →
      ∀ x m, v364617 u m (C.S x).w579066 → (C.S x).w579066 (p (I m) (J m)) ≤ (C.S C.root).w579066 2 * L := fun I J h1 h2 h3 => by
    have r : ∀ e m, v364617 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e (p (I m) (J m))) := fun e m o => by
      rw [hp]
      exact w589361 s.ne (fun i => (hB i).1) N.w022064 e _ (hp _ _ ▸ (tm e _ _).1) ((o _ (h1 m).1).trans (o _ (h1 m).2).symm)
    refine ((N.w189907 (fun m => p (I m) (J m)) (p (I 0) (J 0)) (mul_ne_zero t0 w763331)
      (by rw [w295601 t0 w763331, w736987, (C.S _).w342915, add_zero]) (fun e m => ⟨(tm e _ _).1, (tm e _ _).1⟩) (fun x m c k => ?_)
      (fun e m c => r e m (w597550 e m c)) fun e c => r e 0 (c.v014755 0)).resolve_right fun k => ?_).2
    · rcases h3 m with z | z
      · simp only [z] at k ⊢; exact w118672 (k.elim id id)
      · have g := (hL x c).2.1
        rw [two, ← z] at g
        rw [Valuation.map_sub_swap]
        exact g.trans_lt (k.elim (fun y => y.trans_eq ((C.S x).w579066.map_eq_of_sub_lt (g.trans_lt y)).symm) id)
    · exact h2.ne (w827733 w573381.1 (k e0 0 s0).1 ((w573381.2.2.2.2 _ (tm e0 _ _).1).1.symm.trans (k e0 0 s0).2))
  have v1 : v (p 1 3) < 1 := by
    rw [hp, show w456816 a b 1 - w456816 a b 3 = a from sub_zero a]; exact va ((w012489 1 (by decide)).trans (w012489 3 (by decide)).symm)
  have v2 : v (p 2 3) < 1 := by
    rw [hp, show w456816 a b 2 - w456816 a b 3 = b from sub_zero b]; exact vb ((w012489 2 (by decide)).trans (w012489 3 (by decide)).symm)
  have eg : p 2 3 - p 1 0 = w868153 D u := by
    simp only [hp', w603763, w868153, ← w630680 s.ne, w215611, map_sub, map_zero, w456816,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have w022793 : p 2 1 - p 3 0 = w868153 D u := by linear_combination eg - co 2 1 3 + co 1 3 0
  have w087246 := pa ![2, 2, 1, 1] ![3, 3, 0, 0] (by decide) v2 (v715385 (Or.inl rfl) (Or.inl rfl) (Or.inr eg) (Or.inr eg))
  have w105579 := pa ![2, 3, 3, 2] ![1, 0, 0, 1] (by decide) ((congrArg v (show p 2 1 = p 2 3 - p 1 3 by
    linear_combination -co 2 1 3)).trans_lt
    (v.map_sub_lt v2 v1)) (v715385 (Or.inl rfl) (Or.inr w022793) (Or.inr w022793) (Or.inl rfl))
  have pp : ∀ x i j, (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u → (C.S x).w579066 (u j) = n746359 (C.S x).w579066 u →
      (C.S x).w579066 (p i j) ≤ (C.S C.root).w579066 2 * L := fun x i j hi hj => by
    obtain ⟨m, o, m1, w066881⟩ : ∃ m, v364617 u m (C.S x).w579066 ∧ i ≠ m ∧ j ≠ m := by
      rcases w806379 (C.S x).w579066 u with c | ⟨m, c⟩
      · exact ((by decide : ∀ i j : Fin 4, ∃ m, i ≠ m ∧ j ≠ m) i j).imp fun m z => ⟨c.v014755 m, z⟩
      · exact ⟨m, (w597550 ⟨x, (N.v680926 x).some⟩ m (c.w807418 _)).up, fun z => c.ne (z ▸ hi), fun z => c.ne (z ▸ hj)⟩
    have w575353 : ∀ i, (C.S x).w579066 (p i i) ≤ (C.S C.root).w579066 2 * L := fun i => by rw [← co i i i, sub_self, map_zero]; exact zero_le'
    have tr : ∀ {i j k}, (C.S x).w579066 (p i j) ≤ (C.S C.root).w579066 2 * L → (C.S x).w579066 (p i k) ≤ (C.S C.root).w579066 2 * L →
        (C.S x).w579066 (p j k) ≤ (C.S C.root).w579066 2 * L := fun {i j k} c c' => by
      rw [← co i j k]; exact (C.S x).w579066.map_sub_le c' c
    have key : ∀ m, v364617 u m (C.S x).w579066 → ∀ i, i ≠ m → (C.S x).w579066 (p (v324100 m id 2) i) ≤ (C.S C.root).w579066 2 * L :=
      v715385 (fun o => v715385 (fun z => (z rfl).elim) (fun _ => w105579 x 0 o) (fun _ => w575353 2) fun _ => w087246 x 0 o)
        (fun o => v715385 (fun _ => w105579 x 1 o) (fun z => (z rfl).elim) (fun _ => tr (w087246 x 1 o) (w575353 2)) fun _ => w575353 3)
        (fun o => v715385 (fun _ => w575353 0) (fun _ => tr (w087246 x 2 o) (w575353 1)) (fun z => (z rfl).elim)
          fun _ => tr (w105579 x 2 o) (w575353 3))
        fun o => v715385 (fun _ => w087246 x 3 o) (fun _ => w575353 1) (fun _ => tr (w105579 x 3 o) (w575353 2)) fun z => (z rfl).elim
    exact tr (key m o i m1) (key m o j w066881)
  have sz : ∀ x i j, i ≠ j → (C.S x).w579066 (ι (w456816 a b i - w456816 a b j)) = L := fun x i j c => by
    obtain ⟨e, m⟩ := mv
    have k := (hL _ (N.v482476 m)).1 i j c
    have k' := (pp _ i j (N.v482476 m i) (N.v482476 m j)).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 w763331) w208215.w652699)
    rw [hp, Valuation.map_sub_swap, ← k] at k'
    rw [w595864 C _ (fun e => (tm e i j).2.2.2) e.1 x, (C.S e.1).w579066.map_eq_of_sub_lt k', k]
  have w537118 : ∀ x, (C.S x).w579066 (ι a⁻¹) = L⁻¹ := fun x => by
    rw [map_inv₀, map_inv₀, ← sz x 1 3 (by decide), show w456816 a b 1 - w456816 a b 3 = a from sub_zero a]
  have a0 : a ≠ 0 := fun z => inv_ne_zero w763331 (by rw [← w537118 C.root, z]; simp)
  have ta : ∀ i, ι (w456816 1 (b / a) i) = ι a⁻¹ * ι (w456816 a b i) := fun i => by
    rw [← map_mul]
    exact congrArg ι (v715385 (P := fun i => w456816 1 (b / a) i = a⁻¹ * w456816 a b i) (show 1 - b / a = a⁻¹ * (a - b) by field_simp)
      (inv_mul_cancel₀ a0).symm (div_eq_inv_mul b a) (mul_zero _).symm i)
  have un : ∀ x i j, i ≠ j → (C.S x).w579066 (ι (w456816 1 (b / a) i) - ι (w456816 1 (b / a) j)) = 1 := fun x i j c => by
    rw [ta, ta, ← mul_sub, ← map_sub, map_mul, w537118, sz x i j c, inv_mul_cancel₀ w763331]
  have sum : ∀ x y : K, ι (w456816 x y 0) + ι (w456816 x y 2) = ι (w456816 x y 1) + ι (w456816 x y 3) := fun x y => by
    rw [← map_add, ← map_add]; exact congrArg ι (show x - y + y = x + 0 by ring)
  refine ⟨a⁻¹ • D, fun i => ι (w456816 1 (b / a) i), fun i => ι (w456816 (l 1) (l (b / a)) i), _, N,
    ⟨(Fin.sum_univ_four u).symm.trans s.eq, s.ne, sum _ _, sum _ _, fun i => Derivation.map_algebraMap _ _⟩,
    ⟨_, inv_ne_zero a0, rfl⟩, f, hB, fun i => ⟨⟨_, rfl⟩, _, rfl⟩, fun e m x hx y hy => ?_, two, un, fun x i j hi hj => ?_,
    fun x i j => ?_, fun x c d i j k c1 c2 w915672 => ?_⟩
  · rw [show (fun i => ι (w456816 (l 1) (l (b / a)) i)) = w368920 (v231836 C e) (b / a) from funext fun i => by
      rw [w368920, v231836, hl, hl, w857362]] at hx hy
    exact hT _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, x, hx, y, hy, rfl⟩))
  · rw [show w603763 (a⁻¹ • D) u (fun i => ι (w456816 1 (b / a) i)) i j = p i j * ι a⁻¹ by
      simp only [hp', w603763, w215611, w138554, ta]; ring, map_mul, w537118, mul_inv_le_iff₀ (zero_lt_iff.2 w763331), two]
    exact pp x i j hi hj
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (w456816 1 (b / a) i - w456816 1 (b / a) j)
    have e1 : ι r * ι r = ι (w456816 1 (b / a) i) - ι (w456816 1 (b / a) j) := by rw [← map_mul, ← hr, map_sub]
    refine ⟨ι r, r * l r - (w456816 (l 1) (l (b / a)) i - w456816 (l 1) (l (b / a)) j) / 2, fun d => ⟨e1, ?_, ?_⟩⟩
    · rw [hl, map_sub, map_div₀, map_mul, map_sub, map_ofNat]; ring
    have ap := w963354 (C.S x) d
    have o : ∀ i, (C.S x).w579066 (ι (w456816 1 (b / a) i)) ≤ (C.S x).w579066 1 := fun i => by
      rcases eq_or_ne i 3 with rfl | c
      · simp [w456816]
      · have := un x i 3 c
        rw [show w456816 1 (b / a) 3 = 0 from rfl, map_zero, sub_zero] at this
        rw [this, map_one]
    have k : ∀ i, ∃ y ∈ (C.S x).w579066.valuationSubring,
        (C.S x).δ d (ι (w456816 1 (b / a) i)) = ι (w456816 (l 1) (l (b / a)) i) + 2 * 1 * y := by
      refine v715385 ?_ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩
        ⟨0, zero_mem _, by simp [w456816, w833574 ap]⟩
      have := w208890 ap (o 1) (o 2)
      rwa [hl x d (w456816 1 (b / a) 1), hl x d (w456816 1 (b / a) 2), ← map_sub, ← map_sub] at this
    obtain ⟨w223984, _, w456038⟩ := k i
    obtain ⟨y2, _, w475049⟩ := k j
    obtain ⟨w501625, _, w303567⟩ := w208890 ap (o i) (o j)
    obtain ⟨w822701, _, w824431⟩ := w683508 ap (ι r) (ι r)
    have : ι r * ι r ∈ (C.S x).w579066.valuationSubring :=
      (congrArg (C.S x).w579066 e1).trans_le (((C.S x).w579066.map_sub_le (o i) (o j)).trans_eq (map_one _))
    rw [← e1] at w303567
    rw [hl x d r] at w824431
    rw [show ι (r * l r - (w456816 (l 1) (l (b / a)) i - w456816 (l 1) (l (b / a)) j) / 2) = w223984 - y2 + w501625 - ι r * ι r * w822701 by
      rw [map_sub, map_div₀, map_mul, map_sub, map_ofNat]; linear_combination (w303567 - w824431 + w456038 - w475049) / 2]
    vr
  · rw [w246463, map_mul, map_pow, w537118, inv_pow, inv_mul_lt_iff₀ (pow_pos (zero_lt_iff.2 w763331) 2), mul_one]
    exact (hL x c).2.2 d i j k c1 c2 w915672

end w439130.w165290
