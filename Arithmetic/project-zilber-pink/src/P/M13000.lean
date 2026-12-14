module

public import P.M02719

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : w838692 P B G)

theorem w229764 {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hp' : p <;> simp_all

theorem w107701 {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r}
    (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp_all

theorem w225073 {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> simp_all

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem w671985.w207455 [Fintype V'] {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P}
    {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : w163708 y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) :
    w671985 S y' T y := by
  classical
  refine w671985.w242674 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1)
    ((Loc.v227210 (L := fun v (x' : ∀ v, X' v) (_ : ∀ v, X v) => a v (x' v)) univ fun v _ =>
      w509897.v807956 (p := y' v) fun _ _ _ _ h1 _ => by simp only [h1 v rfl]).mul (Loc.subst hg))
    fun z w x => ?_
  rw [w148508, h]
  simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem w671985.v022883 [Nonempty Z'] {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P}
    {y : V → P} (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K}
    (hK : Loc y' y K) (h : ∀ z w x, S z w x =
      if ∀ b, z b ∈ D b then w142603 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    w671985 S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b u _ => if u ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← w092593]
  funext z' w' x
  simp only [w532251, w384863, Fintype.prod_ite_zero, prod_const_one, h]
  split_ifs with hD
  · rw [Fintype.sum_eq_single (fun b => j b (z' b)),
      if_pos fun b => (hj b).leftInvOn_invFunOn (hD b),
      if_pos fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    intro z hz
    refine ite_eq_right_iff.2 fun hf => ?_
    rw [if_neg fun hi => hz (funext fun b => by rw [← hf b, Function.invFunOn_eq (hi b)]), zero_mul]
  · refine (Fintype.sum_eq_zero _ fun z => ite_eq_right_iff.2 fun hf => ?_).symm
    rw [if_neg fun hi => hD fun b => hf b ▸ Function.invFunOn_mem (hi b), zero_mul]

def w501155 (node : A → B) (w801339 : B → Finset M) : w889322 B M Unit A fun _ => M :=
  fun z _ x => open Classical in
  if (∀ b, z b ∈ w801339 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem w631541 (node : A → B) {w801339 : B → Finset M} (h : ∀ b, (w801339 b).Nonempty) :
    w501155 node w801339 ≠ 0 := by
  choose m hm using h
  intro h0
  have := congrFun (congrFun (congrFun h0 m) fun _ => ()) fun a => m (node a)
  simp [w501155, hm] at this

theorem w355205 (T : w889322 B Z W V X) (node : A → B) (w801339 : B → Finset M) (y : V ⊕ A → P) :
    w671985 (T.v829320 node w801339) y (w661838 T (w501155 node w801339)) y := by
  exact w671985.w030617 (.refl _) (fun w => (w, ())) (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    w225073 Iff.rfl

theorem w247832 (T : w889322 B Z W V X) (node : A → B) (w801339 : B → Finset M) (y : V ⊕ A → P) :
    w671985 (w661838 T (w501155 node w801339)) y (T.v829320 node w801339) y := by
  exact w671985.w030617 (.refl _) Prod.fst (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    (w225073 Iff.rfl).symm

theorem w345921 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {w801339 : B → Finset M} {w363959 : B → Finset M'} (h : ∀ b, (w801339 b).card ≤ (w363959 b).card) :
    w671985 (w501155 node w801339) pos (w501155 node w363959) pos := by
  classical
  choose j hjm hji using fun b => (w801339 b).finite_toSet.exists_injOn_of_encard_le
    (t := (w363959 b : Set M')) (by simpa using h b)
  refine w671985.v022883 j (w801339 ·) hji id
    ((Loc.v227210 (L := fun a (x' : A → M) (_ : A → M') => if x' a ∈ w801339 (node a) then (1 : ℚ) else 0)
      univ fun a _ => w509897.v807956 (p := pos a) fun _ _ _ _ h1 _ =>
        congrArg (fun t => if t ∈ w801339 (node a) then (1 : ℚ) else 0) (h1 a rfl)).mul
      (Loc.subst (g := fun (x : A → M) a => j (node a) (x a)) fun v _ _ h => by
        simp only [h v rfl])) fun z w x => ?_
  rw [w148508]
  simp only [w501155, Fintype.prod_ite_zero, prod_const_one, Finset.mem_coe]
  by_cases hz : ∀ b, z b ∈ w801339 b
  · rw [if_pos hz]
    exact w107701 ⟨fun ⟨_, hx⟩ => ⟨fun a => hx a ▸ hz _, fun b => hjm b (hz b),
      fun a => by rw [hx a]⟩, fun ⟨hx, _, he⟩ => ⟨hz, fun a => hji _ (hx a) (hz _) (he a)⟩⟩
  · rw [if_neg hz, if_neg fun h => hz h.1]

theorem w285551 {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (w801339 : B → Finset M)
    (w363959 : B → Finset M') :
    w671985 (w501155 node fun b => w801339 b ×ˢ w363959 b) pos ((w501155 node w801339).w595371 (w501155 node w363959)) pos ∧
      w671985 ((w501155 node w801339).w595371 (w501155 node w363959)) pos (w501155 node fun b => w801339 b ×ˢ w363959 b) pos := by
  have h : ∀ z w x, w501155 node (fun b => w801339 b ×ˢ w363959 b) z w x =
      (w501155 node w801339).w595371 (w501155 node w363959) z (fun _ => ((), ())) x := by
    intro z w x
    simp only [w889322.w595371, w357961.w595371, w501155]
    exact w107701 (by simp only [mem_product, Prod.ext_iff, forall_and]; tauto)
  exact ⟨w671985.w030617 (.refl _) (fun _ => ((), ())) (g := id) (fun _ _ _ h => h _ rfl) h,
    w671985.w030617 (.refl _) (fun _ => ()) (g := id) (fun _ _ _ h => h _ rfl) fun z _ x =>
      (h z _ x).symm⟩

def w644123 (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem w232019 {b : B} {z : B → Bool} :
    (∀ b', z b' ∈ w644123 b b') ↔ ∀ b', b' ≠ b → z b' = false := by
  exact forall_congr' fun b' => by by_cases h : b' = b <;> simp [w644123, h]

theorem w937361 (node : A → B) (pos : A → P) (b : B) :
    w671985 (w889322.w975943 b {a // node a = b}) (fun a => pos a) (w501155 node (w644123 b)) pos := by
  classical
  refine w671985.w030617 (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' hx => by
      show dite _ _ _ = dite _ _ _
      split
      exacts [hx _ rfl, rfl]) fun z w x => ?_
  simp only [w889322.w975943, w501155, Equiv.refl_apply, id, w232019]
  refine w229764 ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  · by_cases ha : node a = b
    · rw [dif_pos ha, h2, ha]
    · rw [dif_neg ha, h1 _ ha]
  · have := h2 a.1
    rwa [dif_pos a.2, a.2] at this

theorem w932832 (node : A → B) (pos : A → P) (b : B) :
    w671985 (w501155 node (w644123 b)) pos (w889322.w975943 b {a // node a = b}) fun a => pos a := by
  classical
  refine w671985.w207455 (.refl _) id (fun a t => if node a ≠ b → t = false then 1 else 0)
    (g := fun x a => x a.1) (fun v _ _ h => h v.1 rfl) fun z w x => ?_
  simp only [w501155, w889322.w975943, Fintype.prod_ite_zero, prod_const_one, Equiv.refl_apply, id,
    w232019]
  refine w107701 ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h2 a).trans (h1 _ ha), h1,
    fun a => (h2 a).trans (by rw [a.2])⟩, fun ⟨h0, h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  by_cases ha : node a = b
  · exact (h2 ⟨a, ha⟩).trans (by rw [ha])
  · exact (h0 a ha).trans (h1 _ ha).symm

theorem w629151 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  push_neg at hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

theorem w407425 (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) :
    μ k = μ 2 / Real.log 2 * Real.log k := by
  have h1 : μ 1 = 0 := by simpa using mul 1 1 one_pos one_pos
  have hp : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, mul _ _ (pow_pos ha n) ha, ih]; push_cast; ring
  have hl := Real.log_pos one_lt_two
  have h2 : 0 ≤ μ 2 := by linarith [mono 1 2 one_pos one_le_two]
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine le_antisymm (w629151 (C := μ 2 * Real.log 2) fun n => ?_)
    (w629151 (C := μ 2 * Real.log 2) fun n => ?_)
  all_goals
    have w999132 := pow_pos hk n
    have hlo := Nat.pow_log_le_self 2 w999132.ne'
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    have a1 := mono _ _ (pow_pos two_pos _) hlo
    have a2 := mono _ _ w999132 hhi
    have w747348 := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 hlo)
    have w583709 := Real.log_le_log (by exact_mod_cast w999132) ((Nat.cast_le (α := ℝ)).2 hhi)
    simp only [hp _ _ hk, hp _ _ two_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ]
      at a1 a2 w747348 w583709
    nlinarith [mul_le_mul_of_nonneg_right a1 hl.le, mul_le_mul_of_nonneg_right a2 hl.le,
      mul_le_mul_of_nonneg_left w747348 h2, mul_le_mul_of_nonneg_left w583709 h2]

def w723924 (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem w150656 (m : B → ℕ) (b : B) : (w723924 m b).card = m b := by
  simp [w723924]

theorem w024581 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {w801339 : B → Finset M} {w363959 : B → Finset M'} (h : ∀ b, (w801339 b).card = (w363959 b).card) :
    ψ.val (w501155 node w801339) pos = ψ.val (w501155 node w363959) pos := by
  exact w715016 ψ (w345921 node pos fun b => (h b).le) (w345921 node pos fun b => (h b).ge)

theorem w427905 (node : A → B) (pos : A → P) {w801339 : B → Finset M} (hM : ∀ b, (w801339 b).Nonempty) :
    ψ.val (w501155 node w801339) pos =
      ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (w801339 b).card := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have : IsEmpty A := ⟨fun a => isEmptyElim (node a)⟩
    rw [show w501155 node w801339 = v493246 default 1 by ext; simp [w501155, v493246]; exact Subsingleton.elim _ _,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm ((w743379 ψ (w512539 _ 1 pos Empty.elim)).trans_eq (w986279 ψ 1 _))
      (v479103 ψ _ _)
  haveI : Nonempty M := ⟨(hM b₀).choose⟩
  set lam : (B → ℕ) → ℝ := fun m => ψ.val (w501155 node (w723924 m)) pos
  have w963259 : ∀ {M' : Type} [Fintype M'] [Nonempty M'] (w363959 : B → Finset M'),
      ψ.val (w501155 node w363959) pos = lam fun b => (w363959 b).card := fun w363959 =>
    w024581 ψ node pos fun b => (w150656 (fun b => (w363959 b).card) b).symm
  have hmono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    w743379 ψ (w345921 node pos fun b => by rw [w150656, w150656]; exact h b)
  have w713276 : ∀ m : B → ℕ, (∀ b, 0 < m b) → w501155 node (w723924 m) ≠ 0 := fun m hm =>
    w631541 node fun b => card_pos.1 (by rw [w150656]; exact hm b)
  have w081924 : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) →
      lam (m * m') = lam m + lam m' := by
    intro m m' hm hm'
    have e1 : ψ.val (w501155 node fun b => w723924 m b ×ˢ w723924 m' b) pos = lam (m * m') := by
      rw [w963259 (fun b => w723924 m b ×ˢ w723924 m' b)]
      congr 1; funext b; simp [card_product, w150656]
    rw [← e1, w715016 ψ (w285551 node pos _ _).1 (w285551 node pos _ _).2,
      ψ.mul pos (w713276 m hm) (w713276 m' hm')]
  have h1 : lam 1 = 0 := by simpa using w081924 1 1 (fun _ => one_pos) fun _ => one_pos
  have hms : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < (Pi.mulSingle b k : B → ℕ) b' :=
    fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs
    exacts [hk, one_pos]
  have w240005 : ∀ b (k : ℕ), 0 < k →
      lam (Pi.mulSingle b k) = ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := by
    intro b k hk
    have e : lam (Pi.mulSingle b 2) = ψ.val (w501155 node (w644123 b)) pos := by
      rw [w963259 (w644123 b)]
      congr 1; funext b'; by_cases h : b' = b <;> simp [w644123, h, Pi.mulSingle_apply]
    rw [w407425 (fun k => lam (Pi.mulSingle b k)) (fun a a' ha ha' => by
        rw [← w081924 _ _ (hms b a ha) (hms b a' ha'), Pi.mulSingle_mul])
      (fun a a' _ h => hmono _ _ (Pi.mulSingle_mono b h)) hk, e,
      w715016 ψ (w932832 node pos b) (w937361 node pos b), w838692.I]
  have w728137 : ∀ m : B → ℕ, (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) =
        ∑ b ∈ s, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (m b) := by
    intro m hm s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, w081924 _ _ (hms a _ (hm a)) ?_, w240005 a _ (hm a), ih]
      intro b
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => hms i _ (hm i) b
  rw [w963259 w801339, ← w728137 _ (fun b => card_pos.2 (hM b)), univ_prod_mulSingle]

theorem w818447 {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (w801339 : B → Finset M) (hM : ∀ b, (w801339 b).Nonempty) :
    ψ.val (T.v829320 node w801339) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (w801339 b).card := by
  rw [w715016 ψ (w355205 T node w801339 _) (w247832 T node w801339 _),
    w621277 ψ h0 (w631541 node hM) y pos, w427905 ψ node pos hM]

theorem w922868 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (w743379 ψ (w671985.w242674 (fun _ => .refl _) (fun _ _ => id)
    (fun _ _ _ => 1) (Loc.v227210 (L := fun a (x' : A' → Bool) (x : A → Bool) =>
      if x' a = x (f a) then (1 : ℚ) else 0) univ fun a _ => w509897.v807956 (p := pos (f a))
        fun _ _ _ _ h1 h2 =>
          congrArg₂ (fun s t => if s = t then (1 : ℚ) else 0) (h1 a rfl) (h2 (f a) rfl))
      fun z w x' => ?_))
    (Real.log_pos one_lt_two).le
  simp only [Equiv.refl_apply, id, prod_const_one, one_mul, w142603, w889322.w975943]
  rw [Fintype.sum_eq_single (fun _ => z b) fun x hx =>
    mul_eq_zero_of_right _ (if_neg fun h => hx (funext h.2))]
  simp only [Fintype.prod_ite_zero, prod_const_one]
  exact w107701 (by tauto)

theorem w404302 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  refine le_antisymm (w922868 ψ b pos f) ?_
  have := w922868 ψ b (pos ∘ f) (Function.surjInv hf)
  rwa [show (pos ∘ f) ∘ Function.surjInv hf = pos from
    funext fun a => by simp [Function.surjInv_eq hf]] at this

theorem w563412 {F : v412880 P} (hF : ψ.w024565 F id id) (b : B) (pos : A → P) :
    F.g pos ≤ ψ.I b pos := by
  classical
  rw [v412880.g, w838692.I]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · rw [F.w995867 (w472680 (A := Bool) (univ : Finset A)) pos fun u => isEmptyElim u]
    exact v479103 ψ _ _
  have he : w472680 (A := Bool) (univ : Finset A) =
      (w889322.w975943 b A).v038025 (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [w889322.v038025, prod_const_one, one_mul, w889322.w975943]
    rw [Fintype.sum_eq_single (Function.update (fun _ => false) b (x a₀)) fun z hz => ?_]
    · simp only [w472680, mem_univ, true_implies, forall_const, Function.update_self]
      exact w229764 ⟨fun h => ⟨fun b' hb' => Function.update_of_ne hb' _ _, fun a => h a a₀⟩,
        fun ⟨_, h⟩ u v => (h u).trans (h v).symm⟩
    exact if_neg fun ⟨h1, h2⟩ => hz (funext fun b' => if hb : b' = b then by subst hb; simp [h2 a₀]
      else by simp [h1 b' hb, Function.update_of_ne hb])
  exact (hF _ pos).symm.trans_le (by rw [he]; exact w178956 ψ _ pos _ _)

end w357961.v174784.w918413
