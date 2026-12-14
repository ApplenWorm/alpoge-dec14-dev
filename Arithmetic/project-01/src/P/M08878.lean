module

public import P.M13000

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : w838692 P B G)

def v807101 {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem w764172 {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (v807101 y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => v807101 y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => v807101 y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (v807101 y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : w889322 B Z W V X) (x : ∀ p, w933840 X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def w318597 {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, w933840 X (fun _ : Unit => Λ) p → w933840 Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem w954380 (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : w889322 B Z W V X} {T : w889322 B Z W V Y} (h : ∀ z w, w119258 A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact v479103 ..
  have hd : w119258 (w318597 ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [w764172 (fun p => w318597 _ A p (x p)) (x (.inr ())) (by simp [w318597])
      fun b hb => by simp [w318597, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := w119258.w521474 (w318597 ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine w371484 D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have w759487 := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (w229764 Iff.rfl)
  have key : S.w857491 n = ∑ j, fun z w => w488702 (fun v => L j (.inl v)) (T.w857491 n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (v807101 x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine w764172 (fun p => L j p (v807101 (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [w759487]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [w759487]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.w857491 n ≠ 0 := w006447 (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (v812981 ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : v412880 P}

theorem w073335 (hF : ψ.w024565 F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : w889322 B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => w595371 (T z w) U : w889322 B Z W V _) y = ψ.val T y + F.val (w156992 U y) := by
  have e : ψ.val (w889322.w842520 B U) y = F.val (w156992 U y) := hF U y
  rw [← e, ← ψ.mul y hT (w450974.2 hU)]
  exact w715016 ψ (w671985.w030617 (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (w671985.w030617 (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def w999213 (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem w389389 (m : ℕ) [NeZero m] (b b' : B) : (w999213 m b b').Nonempty := by
  unfold w999213; split_ifs <;> simp

theorem w632114 (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (w501155 (fun _ : A => b) (w999213 m b)) pos = ψ.I b pos * Real.log m := by
  rw [w427905 ψ _ pos (w389389 m b), sum_eq_single b (fun b' _ h => by simp [w999213, h]) (by simp)]
  congr 1
  · exact w404302 ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [w999213]

theorem w839897 {node : A → B} {w801339 : B → Finset M} {z w x} (h : w501155 node w801339 z w x ≠ 0) :
    (∀ b, z b ∈ w801339 b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem w328435 (hG : 0 < G) (hF : ψ.w024565 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : w889322 B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    w501155 (fun _ : A => b) (w999213 m b) z w fun a => x (some a)
  have hT : w671985 T y (w501155 (fun _ : A => b) (w999213 m b)) pos :=
    w671985.w030617 (.refl _) id (w163708.v074346 (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have w404670 : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := w198727.1 (w631541 (fun _ : A => b) (w389389 m b))
    exact w198727.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := w553637 (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := w954380 ψ hG (S := fun z w => w426217 S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (w839897 hx).2
      exact (this u).trans (this v).symm) y
  rw [w073335 ψ hF w404670 (w842208 _), F.w463904, Fintype.card_fin, card_map, card_univ,
    F.w147027 (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : w671985 (fun z w => w595371 (w501155 (fun _ : Option A => b) (w999213 m b) z w) (w472680 (A := Fin m) S)) y
      (fun z w => w426217 S none (fun _ => id) (T z w)) y := by
    refine w671985.w030617 (.refl _) id (w163708.v074346 (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [w595371, w426217, T, w501155, w472680, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (w107701 ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have w926000 := w743379 ψ low
  rw [w073335 ψ hF (w631541 _ (w389389 m b)) (w842208 _), w632114, F.w463904,
    Fintype.card_fin, F.w147027 (y' := pos) (by ext p; simp [S, y])] at w926000
  have up := w743379 ψ hT
  rw [w632114] at up
  linarith

theorem w053943 (hG : 0 < G) (hF : ψ.w024565 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have w079641 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (w629151 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) w079641
  have h := w328435 ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.v881741 fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.w024565 F id id) [Nonempty M] (T : w889322 B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.w147118 ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := w870678 (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have w674330 : w671985 T (Function.update y v q) (fun z w => w795022 none (H z w)) y' := by
    refine w671985.w030617 (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [w795022, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have w399631 : w671985 (fun z w => w795022 (some v) (H z w) : w889322 B Z W _ _) y' T y := by
    refine w671985.w030617 (.refl _) id (w163708.v074346 (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have w514551 : w671985 (fun z w => w795022 none (H z w) : w889322 B Z W _ _) y'
      (fun z w => w595371 (w795022 (some v) (H z w)) (w472680 (A := M) {some v, none})) y' :=
    w671985.w725465 ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => w795022 (some v) (H z w) : w889322 B Z W _ _) ≠ 0 := fun h => (w674330.trans w514551).v915263 h0 (by
    funext z w x; simp only [w595371, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := w743379 ψ (w674330.trans w514551)
  rw [w073335 ψ hF h1 (w842208 _), F.w273235] at this
  exact this.trans (add_le_add_left (w743379 ψ w399631) _)

theorem w201085 (hF : ψ.w024565 F id id) [Nonempty M] (T : w889322 B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s w573381 ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ w573381] at this
      rw [piecewise_insert, sum_insert w573381]
      linarith
  simpa using key univ

theorem w573331 (hF : ψ.w024565 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have w079641 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := w201085 ψ hF (w889322.w975943 b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [w838692.I, w838692.I, div_le_iff₀ w079641, add_mul, div_mul_cancel₀ _ w079641.ne']
  exact this

end w357961.v174784.w918413
