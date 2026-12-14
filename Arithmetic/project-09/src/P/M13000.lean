module

public import P.M02719

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : w838692 P B G)

theorem w229764 {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem w107701 {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem w225073 {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem w671985.w207455 [Fintype V'] {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : w163708 y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : w671985 S y' T y := by
  classical
  refine w671985.w242674 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.v227210 univ (L := fun v x _ => a v (x v))
    fun v _ => w509897.v807956 (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, w148508]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem w671985.v022883 [Nonempty Z'] {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then w142603 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    w671985 S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← w092593]
  funext z w x
  simp only [h, w532251, w384863, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def w501155 (node : A → B) (w801339 : B → Finset M) : w889322 B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ w801339 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem w631541 (node : A → B) {w801339 : B → Finset M} (h : ∀ b, (w801339 b).Nonempty) : w501155 node w801339 ≠ 0 := by
  choose z hz using h
  exact w198727.2 ⟨z, default, fun a => z (node a), by simp [w501155, hz]⟩

theorem w355205 (T : w889322 B Z W V X) (node : A → B) (w801339 : B → Finset M) (y : V ⊕ A → P) :
    w671985 (T.v829320 node w801339) y (w661838 T (w501155 node w801339)) y :=
  w671985.w030617 (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => w225073 Iff.rfl

theorem w247832 (T : w889322 B Z W V X) (node : A → B) (w801339 : B → Finset M) (y : V ⊕ A → P) :
    w671985 (w661838 T (w501155 node w801339)) y (T.v829320 node w801339) y :=
  w671985.w030617 (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (w225073 Iff.rfl).symm

theorem w345921 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {w801339 : B → Finset M} {w363959 : B → Finset M'} (h : ∀ b, (w801339 b).card ≤ (w363959 b).card) :
    w671985 (w501155 node w801339) pos (w501155 node w363959) pos := by
  classical
  choose j hm hj using fun b => (w801339 b).finite_toSet.exists_injOn_of_encard_le (t := (w363959 b : Set M'))
    (by simpa using h b)
  refine w671985.v022883 j (fun b => w801339 b) hj id ((Loc.v227210 univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ w801339 (node a) then (1 : ℚ) else 0) fun a _ =>
    w509897.v807956 (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (w163708.v074346 (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [w148508]
  simp only [w501155, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ w801339 b
  · have hz' : ∀ b, j b (z b) ∈ w363959 b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine w229764 ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem w285551 {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (w801339 : B → Finset M)
    (w363959 : B → Finset M') :
    w671985 (w501155 node fun b => w801339 b ×ˢ w363959 b) pos ((w501155 node w801339).w595371 (w501155 node w363959)) pos ∧
      w671985 ((w501155 node w801339).w595371 (w501155 node w363959)) pos (w501155 node fun b => w801339 b ×ˢ w363959 b) pos := by
  have key : ∀ z w w' x, (w501155 node fun b => w801339 b ×ˢ w363959 b) z w x = (w501155 node w801339).w595371 (w501155 node w363959) z w' x := by
    intro z w w' x
    refine w107701 ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨w671985.w030617 (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    w671985.w030617 (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def w644123 (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem w232019 {b : B} {z : B → Bool} : (∀ b', z b' ∈ w644123 b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [w644123, h]

theorem w937361 (node : A → B) (pos : A → P) (b : B) :
    w671985 (w889322.w975943 b {a // node a = b}) (fun a => pos a) (w501155 node (w644123 b)) pos := by
  refine w671985.w030617 (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [w889322.w975943, w501155, w232019, Equiv.refl_apply]
    refine w229764 (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem w932832 (node : A → B) (pos : A → P) (b : B) :
    w671985 (w501155 node (w644123 b)) pos (w889322.w975943 b {a // node a = b}) fun a => pos a := by
  classical
  refine w671985.w207455 (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (w163708.v074346 (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [w889322.w975943, w501155, w232019, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine w107701 ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem w629151 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem w407425 (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have w857491 : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have w079641 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) w079641.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ w079641.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have w747348 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have w583709 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [w857491 _ _ two_pos, w857491 _ _ hk] at a1 a2
    push_cast at a2 w747348 w583709
    rw [Real.log_pow, Real.log_pow] at w747348 w583709
    push_cast at w583709
    exact ⟨j, a1, a2, w747348, w583709⟩
  refine le_antisymm (w629151 (C := μ 2) fun n => ?_) (w629151 (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, w747348, -⟩ := key n
    have := mul_le_mul_of_nonneg_left w747348 hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, w583709⟩ := key n
    have := mul_le_mul_of_nonneg_left w583709 hc
    rw [e2] at a1 ⊢; linarith

def w723924 (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem w150656 (m : B → ℕ) (b : B) : (w723924 m b).card = m b := by simp [w723924]

theorem w024581 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {w801339 : B → Finset M} {w363959 : B → Finset M'} (h : ∀ b, (w801339 b).card = (w363959 b).card) :
    ψ.val (w501155 node w801339) pos = ψ.val (w501155 node w363959) pos :=
  w715016 ψ (w345921 node pos fun b => (h b).le) (w345921 node pos fun b => (h b).ge)

theorem w427905 (node : A → B) (pos : A → P) {w801339 : B → Finset M} (hM : ∀ b, (w801339 b).Nonempty) :
    ψ.val (w501155 node w801339) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (w801339 b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((w743379 ψ ?_).trans (w986279 ψ 1 Empty.elim).le) (v479103 ..)
    refine w671985.w242674 (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.v122109 fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [w501155, w142603, w443571, w889322.w842520]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (w501155 node (w723924 m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → w501155 node (w723924 m) ≠ 0 := fun h =>
    w631541 node fun b => card_pos.1 (by rw [w150656]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← w715016 ψ (w285551 ..).1 (w285551 ..).2]
    exact w024581 ψ node pos fun b => by simp [w150656]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    w743379 ψ (w345921 node pos fun b => by simpa only [w150656] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := w407425 (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, w838692.I, w715016 ψ (w937361 node pos b) (w932832 node pos b)]
    congr 2
    refine w024581 ψ node pos fun b' => ?_
    rw [w150656, Pi.mulSingle_apply, w644123]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (w801339 b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [w024581 ψ node pos fun b => (w150656 (fun b => (w801339 b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem w818447 {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (w801339 : B → Finset M) (hM : ∀ b, (w801339 b).Nonempty) :
    ψ.val (T.v829320 node w801339) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (w801339 b).card := by
  rw [w715016 ψ (w355205 ..) (w247832 ..), w621277 ψ h0 (w631541 node hM), w427905 ψ node pos hM]

theorem w037898 (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (v479103 ..) (Real.log_pos one_lt_two).le

theorem w922868 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (w743379 ψ ?_) (Real.log_pos one_lt_two).le
  refine w671985.w242674 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.v227210 univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    w509897.v807956 (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [w142603, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [w889322.w975943, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact w229764 and_comm
  · rw [w889322.w975943, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem w404302 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (w922868 ψ b pos f) ?_
  have := w922868 ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem w563412 {F : v412880 P} (hF : ψ.w024565 F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [v412880.g, F.w995867 _ _ fun u => isEmptyElim u, zero_div]
    exact w037898 ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : w472680 (A := Bool) (univ : Finset A) = (w889322.w975943 b A).v038025 (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [w889322.v038025, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [w472680, w889322.w975943, mem_univ, forall_const, Pi.single_eq_same]
      exact w229764 ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact w178956 ..

end w357961.v174784.w918413
