module

public import P.M13000

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : w838692 P B G)

def v807101 {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem w764172 {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)]
    (L : ∀ p, E p → R) (c : E (.inr ())) (h1 : L (.inr ()) c = 1)
    (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y =
      ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (v807101 y c) := by
  rw [← (Equiv.sumPiEquivProdPi E).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => (Fintype.sum_eq_single (fun _ => c) fun z hz => ?_).trans ?_
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hz
    rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ u) (h0 _ hu), mul_zero,
      zero_mul]
  · rw [Fintype.prod_sum_type,
      show (Equiv.sumPiEquivProdPi E).symm (y, fun _ => c) = v807101 y c from
        funext fun p => by rcases p with v | ⟨⟩ <;> rfl]
    simp [v807101, h1]

def flat (T : w889322 B Z W V X) (x : ∀ p, w933840 X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def w318597 {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, w933840 X (fun _ : Unit => Λ) p → w933840 Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem w954380 (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)]
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : w889322 B Z W V X} {T : w889322 B Z W V Y}
    (h : ∀ z w, w119258 A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd : w119258 (w318597 ((B → Z) × (B → W)) A) e (flat S) (flat T) := by
    intro x i hi
    rw [w764172 (fun p => w318597 _ A p (x p)) (x (.inr ())) (by simp [w318597])
      (fun b hb => by simp [w318597, hb]) fun y => Polynomial.C (flat T y)]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := w119258.w521474 (w318597 ((B → Z) × (B → W)) A) e (.inl v₀)
  refine w371484 D hG.le fun n => ?_
  obtain ⟨L, w831488, hL2⟩ := hD n
  have hL := fun j => w831488 j (.inr ()) (by simp) (fun a b => if b = a then 1 else 0)
    fun _ _ => by simp only [w318597]; congr
  let R : Fin (D * n + 1) → w889322 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
    fun j z w => w488702 (fun v => L j (.inl v)) (T.w857491 n z w)
  have hR : S.w857491 n = ∑ j, R j := by
    funext z w x
    simp only [Finset.sum_apply]
    refine (congrFun (hL2 _ _ hd) (v807101 x fun i => (fun b => z b i, fun b => w b i))).trans ?_
    rw [Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun j =>
      w764172 (E := fun p => Fin n → w933840 Y (fun _ : Unit => _) p) _
        (fun i => (fun b => z b i, fun b => w b i)) ?_ ?_ _
    · show L j (.inr ()) _ _ = 1
      rw [hL j]; simp [v807101]
    · intro b hb
      show L j (.inr ()) _ _ = 0
      rw [hL j]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [← w918413.pow ψ S y n, ← w918413.pow ψ T y n, hR]
  by_cases h0 : ∑ j, R j = 0
  · rw [h0, ψ.zero]
    exact add_nonneg (v479103 ψ _ _) (mul_nonneg hG.le (Real.log_natCast_nonneg _))
  · simpa using
      v812981 ψ hG R y (fun j hj => ψ.res y ⟨fun v => L j (.inl v), fun _ _ _ => rfl⟩ hj) h0

variable {F : v412880 P}

theorem w073335 (hF : ψ.w024565 F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : w889322 B Z W V X}
    (hT : T ≠ 0) {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => w595371 (T z w) U : w889322 B Z W V _) y = ψ.val T y + F.val (w156992 U y) := by
  refine (w715016 ψ (T := T.w595371 (w889322.w842520 B U)) (y := y) ?_ ?_).trans ?_
  · exact w671985.w030617 (Equiv.prodPUnit Z).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
      fun _ _ _ => rfl
  · exact w671985.w030617 (Equiv.prodPUnit Z) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  · rw [ψ.mul y hT (w450974.2 hU)]
    exact congrArg _ (hF U y)

def w999213 (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem w389389 (m : ℕ) [NeZero m] (b b' : B) : (w999213 m b b').Nonempty := by
  unfold w999213
  split_ifs <;> simp

theorem w632114 (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (w501155 (fun _ : A => b) (w999213 m b)) pos = ψ.I b pos * Real.log m := by
  rw [w427905 ψ _ pos (w389389 m b),
    Fintype.sum_eq_single b fun b' hb => by simp [w999213, hb],
    show w999213 m b b = univ from if_pos rfl, card_univ, Fintype.card_fin]
  congr 1
  exact w404302 ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩

theorem w328435 (hG : 0 < G) (hF : ψ.w024565 F id id) [Nonempty A] (b : B) (pos : A → P)
    (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  set yo : Option A → P := fun o => o.elim q pos
  set S := (univ : Finset A).map Function.Embedding.some
  have hq : none ∉ S := by simp [S]
  let T' : w889322 B (Fin m) Unit (Option A) fun _ => Fin m :=
    fun z w x => w501155 (fun _ : A => b) (w999213 m b) z w fun a => x (some a)
  have hT' : T' ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := w198727.1 (w631541 (fun _ : A => b) (w389389 m b))
    exact w198727.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := w553637 m S (by simp [S]) none hq fun _ => id
  have h1 := w954380 ψ hG (S := fun z w => w426217 S none (fun _ => id) (T' z w))
    (fun z w => hrel (T' z w) fun x hx u hu v w573381 => by
      simp only [T', w501155] at hx
      split_ifs at hx with hl
      · obtain _ | a := u; · exact absurd hu hq
        obtain _ | a' := v; · exact absurd w573381 hq
        exact (hl.2 a).trans (hl.2 a').symm
      · exact absurd rfl hx) yo
  have h2 := w743379 ψ (y' := yo) (y := yo) (S := fun z w =>
      w595371 (w501155 (fun _ : Option A => b) (w999213 m b) z w) (w472680 (A := Fin m) S))
    (w671985.w030617 (T := fun z w => w426217 S none (fun _ => id) (T' z w)) (.refl _) id
    (w163708.v074346 (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => (a.1, if o = none then a.1 else a.2))
    fun z w w351761 => by
      have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
      obtain ⟨a₀⟩ := ‹Nonempty A›
      simp only [w595371, w426217, T', w501155, w472680, hS, Option.forall, id, Equiv.refl_apply, ← ite_and,
        reduceCtorEq, ↓reduceIte]
      refine (w107701 ?_).symm
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, (h1 a₀).symm.trans (h4 a₀), h4⟩, h2⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩)
  have h3 := w743379 ψ (y' := yo) (y := pos)
    (w671985.w030617 (S := T') (T := w501155 (fun _ : A => b) (w999213 m b)) (.refl _) id
    (w163708.v074346 (h := some) (fun _ => rfl) fun _ => id)
    fun _ _ _ => rfl)
  rw [w073335 ψ hF hT' (w842208 _), F.w463904, Fintype.card_fin,
    show S.card = Fintype.card A by simp [S],
    F.w147027 (y' := yo) (by ext; simp [S, yo, Option.exists])] at h1
  rw [w073335 ψ hF (w631541 _ (w389389 m b)) (w842208 _),
    w632114, F.w463904,
    Fintype.card_fin, F.w147027 (y' := pos) (by ext; simp [S, yo])] at h2
  rw [w632114] at h3
  linarith

theorem w053943 (hG : 0 < G) (hF : ψ.w024565 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  refine le_of_mul_le_mul_right (w629151 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) (Real.log_pos one_lt_two)
  have h := w328435 ψ hG hF b pos q (2 ^ n)
  have hl : Real.log ((2 * Fintype.card A * 2 ^ n + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * Fintype.card A + 1) * 2 ^ n) :=
    Real.log_le_log (by positivity)
      (by push_cast; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast [Real.log_pow] at h hl
  nlinarith [mul_le_mul_of_nonneg_left hl (F.v881741 (fun o : Option A => o.elim q pos))]

theorem move (hF : ψ.w024565 F id id) [Nonempty M] (T : w889322 B Z W V fun _ => M) (y : V → P)
    (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [ψ.zero, zero_add]
    exact mul_nonneg (F.w147118 _ _) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let yo : Option V → P := fun o => o.elim q y
  let H z w a (x : Option V → M) := T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨w809348, -, hBt⟩ := w870678 (X := fun _ : Option V => M) (some v) none (by simp) a₀
  have w674330 := w743379 ψ (y' := Function.update y v q) (y := yo) (S := T)
    (T := fun z w => w795022 none (H z w)) (w671985.w030617 (.refl Z) id
    (g := fun x o => o.elim (x v, x v) fun u => (if u = v then a₀ else x u, a₀)) (fun o x x' h => by
      obtain _ | u := o
      · simp [h v (Function.update_self v q y)]
      by_cases hu : u = v
      · simp [hu]
      · simp [hu, h u (Function.update_of_ne hu q y)]) fun z w x =>
    congrArg (T z w) (funext fun u => by by_cases hu : u = v <;> simp [hu]))
  have w399631 := w743379 ψ (w671985.w725465 (y := yo) (S := fun z w => w795022 none (H z w))
    ⟨_, fun z w x => congrFun (hBt (H z w)) x⟩)
  have w514551 := w743379 ψ (S := fun z w => w795022 (some v) (H z w)) (w671985.w030617 (.refl Z) id
    (g := fun x => Function.update (fun u => (x (some u)).1) v (x (some v)).2) (fun u x x' h => by
      by_cases hu : u = v
      · subst hu; simp [h (some u) rfl]
      · simp [hu, h (some u) rfl]) fun _ _ _ => rfl) (T := T) (y' := yo) (y := y)
  have hS : (fun z w => w795022 (some v) (H z w) : w889322 B Z W (Option V) _) ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := w198727.1 hT
    exact w198727.2
      ⟨z, w, fun o => o.elim (a₀, a₀) fun u => (x u, x u), by simpa [H, w795022] using hx⟩
  rw [w073335 ψ hF hS (w842208 _), F.w273235] at w399631
  exact w674330.trans (w399631.trans (add_le_add w514551 le_rfl))

theorem w201085 (hF : ψ.w024565 F id id) [Nonempty M] (T : w889322 B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert ha]
      have := move ψ hF T (s.piecewise y' y) a (y' a)
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha] at this
      linarith
  simpa using key univ

theorem w573331 (hF : ψ.w024565 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have h2 := Real.log_pos one_lt_two
  unfold w838692.I
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  simpa using w201085 ψ hF (w889322.w975943 b A) pos pos'

end w357961.v174784.w918413
