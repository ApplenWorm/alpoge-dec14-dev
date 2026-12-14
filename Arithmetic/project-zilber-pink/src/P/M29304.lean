module

public import P.M84116
public import P.M69398

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def v569708 (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, w933840 X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem w182072 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : v569708 a b (.inl v) = a v := rfl
@[simp] theorem w460323 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : v569708 a b (.inr v) = b v := rfl

def w455563 (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, w933840 X X' p where
  toFun a := v569708 a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem w900067 {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, w933840 X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (v569708 a b) := by
  rw [← (w455563 X X').sum_comp, Fintype.sum_prod_type]; rfl

def w668941 (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, w933840 X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def w661838 (S : w889322 B Z W V X) (T : w889322 B Z' W' V' X') : w889322 B (Z × Z') (W × W') (V ⊕ V')
    (w933840 X X') :=
  fun z w => w668941 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem w198727 {T : w889322 B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [ne_eq, funext_iff, Pi.zero_apply, not_forall]

theorem w042888 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    w668941 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨v569708 a b, mul_ne_zero ha hb⟩

theorem w438654 {S : w889322 B Z W V X} {T : w889322 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) :
    w661838 S T ≠ 0 := by
  obtain ⟨z, w, x, h⟩ := w198727.1 hS
  obtain ⟨z', w', x', h'⟩ := w198727.1 hT
  exact w198727.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), v569708 x x', mul_ne_zero h h'⟩

theorem w450974 {T : (∀ v, X v) → ℚ} : w889322.w842520 B T ≠ 0 ↔ T ≠ 0 := by
  exact ⟨fun h h0 => h (by subst h0; rfl),
    fun h h0 => h (congrFun (congrFun h0 fun _ => ()) fun _ => ())⟩

theorem w420175 : w889322.w842520 B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def w532251 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : w889322 B Z W V X) :
    w889322 B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem w552745 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : w889322 B Z W V X) :
    (w532251 f κ c T).v155653 T := by
  exact ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem w371529 {S : w889322 B Z'' W' V X} {T : w889322 B Z W V X} : S.v155653 T ↔ ∃ f κ c, S =
    w532251 f κ c T := by
  refine ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext₃ h⟩, ?_⟩
  rintro ⟨f, κ, c, rfl⟩
  exact w552745 f κ c T

omit [Fintype Z''] in
theorem w665383 (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ)
    (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : w889322 B Z W V X) :
    w532251 f' κ' c' (w532251 f κ c T) = w532251 (fun b z => f' b (f b z))
      (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  funext w855427 w'' x
  have e (p : Prop) [Decidable p] (g : (B → Z) → ℚ) :
      (if p then ∑ z, g z else 0) = ∑ z, if p then g z else 0 := by
    split_ifs <;> simp
  simp only [w532251, mul_sum, mul_ite, mul_zero, e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => f b (z b)]
  · simp [prod_mul_distrib, mul_assoc]
  · simp only [ite_eq_right_iff]
    exact fun z' hz _ h => absurd (funext h).symm hz

omit [Fintype Z''] in
theorem w184115 (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : w889322 B Z W V X) (z w x) :
    w532251 (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  simp only [w532251]
  rw [Fintype.sum_eq_single fun b => e b (z b)]
  · simp
  · exact fun z₀ h => if_neg fun H => h (funext fun b => (e b).symm_apply_eq.1 (H b))

omit [Fintype Z''] in
theorem w483153 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (S T : w889322 B Z W V X) :
    w532251 f κ c (S + T) = w532251 f κ c S + w532251 f κ c T := by
  funext z' w' x
  simp only [w532251, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem w830664 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    w532251 f κ c (0 : w889322 B Z W V X) = 0 := by
  funext z w x
  simp [w532251]

theorem w707299 (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ)
    (T : w889322 B Z W V X) :
    w532251 f κ c T = w889322.w842520 B (T.v038025 (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z' w' x
  simp only [w532251, w889322.w842520, w889322.v038025]
  exact sum_congr rfl fun z _ => if_pos fun _ => trivial

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X' v)]

def w384863 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : w889322 B Z W V X) : w889322 B Z W V'' X'' := fun z w =>
    w142603 K (T z w)

omit [Fintype Z''] in
theorem w092593 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : w889322 B Z W V X) :
    w532251 f κ c (w384863 K T) = w384863 K (w532251 f κ c T) := by
  funext z' w' a
  simp only [w532251, w384863, w142603, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp [mul_left_comm]

def w671985 (S : w889322 B Z'' W' V'' X'') (y' : V'' → P) (T : w889322 B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = w384863 K (w532251 f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem w570612 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : w384863 K (0 : w889322 B Z W V X) = 0 := by
  funext z w
  exact w902425 K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem w637889 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : w889322 B Z W V X) :
    w384863 K (S + T) = w384863 K S + w384863 K T := by
  funext z w
  exact w342840 K _ _

omit [Fintype Z''] in
theorem w062726 {U : w889322 B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W)
    (c : B → Z → W' → ℚ)
    (T : w889322 B Z W V X) : w661838 U (w532251 f κ c T) = w532251 (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (w661838 U T) := by
  funext w476996 ww x
  simp only [w661838, w668941, w532251, mul_sum, mul_ite, mul_zero]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') fun _ => Z).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => (w476996 b).1]
  · congr 1
    · exact propext ⟨fun H b => Prod.ext rfl (H b), fun H b => congrArg Prod.snd (H b)⟩
    · exact mul_left_comm _ _ _
  · exact fun z₁ h => if_neg fun H => h (funext fun b => congrArg Prod.fst (H b))

open Classical in
theorem w792437 (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    w668941 U (w142603 K T) = w142603 (fun (a : ∀ p, w933840 X' X'' p) (b : ∀ p, w933840 X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K
        (fun v => a (.inr v)) fun v => b (.inr v))
      (w668941 U T) := by
  funext a
  simp only [w668941, w142603, mul_sum]
  rw [w900067, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single fun v => a (.inl v)]
  · simp only [w182072, w460323, eq_self_iff_true, if_true, one_mul]
    ring
  · exact fun a' h => mul_eq_zero_of_left (mul_eq_zero_of_left
      (if_neg fun H => h (funext fun v => congrFun H v)) _) _

namespace w671985
variable {S : w889322 B Z'' W'' V'' X''} {T : w889322 B Z W V X} {U : w889322 B Z' W' V' X'} {y'' : V'' → P}
    {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem v665726 : w671985 (0 : w889322 B Z'' W'' V'' X'') y'' T y := by
  exact Or.inl rfl

theorem v915263 (h : w671985 S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨f, κ, c, K, -, rfl⟩
  exacts [h0 h, h0 (by rw [w830664, w570612])]

theorem trans (h : w671985 S y'' T y) (h' : w671985 T y U y') : w671985 S y'' U y' := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact v665726
  obtain rfl | hT := eq_or_ne T 0
  · exact Or.inl (by rw [w830664, w570612])
  obtain ⟨-, -, x₀, -⟩ := w198727.1 hT
  rcases h' with rfl | ⟨f', κ', c', K', hK', rfl⟩
  · exact absurd rfl hT
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, by
    rw [w092593, w665383]; exact funext₂ fun z w => w185491 K K' _⟩

theorem w242674 (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      w142603 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : w671985 S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, funext₃ fun z w x => ?_⟩
  simp only [h, w384863, w142603, w184115, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem w030617 (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : w163708 y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : w671985 S y'' T y := by
  exact w242674 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => by
    simp [h, w142603]

theorem w300831 {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : w671985 (w384863 K T) y'' T y :=
    by
  exact w242674 (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) hK fun z w x => by
    simp [w384863]

theorem w883905 {S : w889322 B Z'' W'' V X} (h : S.v155653 T) : w671985 S y T y := by
  obtain ⟨f, κ, c, rfl⟩ := w371529.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v a a' H => H v rfl, funext₃ fun z w x => ?_⟩
  simp [w384863, w142603]

theorem w725465 {Y : V → Type} {S : w889322 B Z W V Y} (h : S.v949032 T) : w671985 S y T y := by
  obtain ⟨L, hL⟩ := h
  exact w242674 (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) (Loc.w250658 y L)
    fun z w x => by simp [hL, w142603, w357961.w488702]

theorem w513440 {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : w357961.v949032 S T) :
    w671985 (w889322.w842520 B S) y (w889322.w842520 B T) y := by
  exact w725465 (h.imp fun A hA _ _ => hA)

theorem v038025 (u : B → Z → W) (θ : B → Z → ℚ) : w671985 (w889322.w842520 B (T.v038025 u θ)) y T y := by
  have := w883905 (y := y) (w552745 (fun _ _ => ()) (fun b z (_ : Unit) => u b z)
    (fun b z (_ : Unit) => θ b z) T)
  rwa [w707299] at this

theorem w563780 {T' : w889322 B Z W V X} (h : w671985 S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ w671985 R y'' T y ∧ w671985 R' y'' T' y := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, 0, (add_zero 0).symm, v665726, v665726⟩
  exact ⟨_, _, by rw [w483153, w637889], Or.inr ⟨f, κ, c, K, hK, rfl⟩,
    Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem w845182 {ι : Type} (s : Finset ι) {T : ι → w889322 B Z W V X}
    (h : w671985 S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → w889322 B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, w671985 (R i) y'' (T i) y := by
  classical
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, by simp, fun _ => v665726⟩
  refine ⟨fun i => w384863 K (w532251 f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, w830664, w570612]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, w483153, w637889, ih]

theorem w368135 (h : w671985 S y'' T y) : w671985 (w661838 U S) (Sum.elim y' y'') (w661838 U T)
    (Sum.elim y' y) := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact Or.inl (by funext z w x; simp [w661838, w668941])
  rw [show w661838 U (w384863 K (w532251 f κ c T)) = w384863 _ (w661838 U (w532251 f κ c T)) from
    funext₂ fun z w => w792437 _ K _, w062726]
  exact Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v a a' H => H v rfl).w303925
    (fun v a a' H => H (.inl v) rfl) (fun v a a' H => H (.inl v) rfl)).mul
    (hK.w303925 (fun v a a' H => H (.inr v) rfl) fun v a a' H => H (.inr v) rfl), rfl⟩

theorem w966746 : w671985 (w661838 T U) (Sum.elim y y') (w661838 U T) (Sum.elim y' y) := by
  exact w030617 (Equiv.prodComm _ _) Prod.swap
    (g := fun x => v569708 (fun v => x (.inr v)) fun v => x (.inl v))
    (by rintro (v | v) a a' H; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm _ _

theorem w159772 [Fintype W'] (h : w671985 S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : w671985 (w661838 S U) (Sum.elim y'' y') (w661838 T U) (Sum.elim y y') := by
  exact w671985.trans w966746 (w671985.trans (w368135 h) w966746)

end w671985

end w357961.v174784.w918413
