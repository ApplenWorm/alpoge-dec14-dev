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

theorem w900067 {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, w933840 X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (v569708 a b) := by
  rw [← (w455563 X X').sum_comp, Fintype.sum_prod_type]; rfl

def w668941 (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, w933840 X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def w661838 (S : w889322 B Z W V X) (T : w889322 B Z' W' V' X') : w889322 B (Z × Z') (W × W') (V ⊕ V') (w933840 X X') :=
  fun z w => w668941 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem w198727 {T : w889322 B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]

theorem w042888 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : w668941 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨v569708 a b, mul_ne_zero ha hb⟩

theorem w438654 {S : w889322 B Z W V X} {T : w889322 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) : w661838 S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := w198727.1 hS
  obtain ⟨z', w', b, hb⟩ := w198727.1 hT
  exact w198727.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), v569708 a b, mul_ne_zero ha hb⟩

theorem w450974 {T : (∀ v, X v) → ℚ} : w889322.w842520 B T ≠ 0 ↔ T ≠ 0 := by
  rw [w198727, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩

theorem w420175 : w889322.w842520 B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def w532251 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : w889322 B Z W V X) :
    w889322 B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem w552745 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : w889322 B Z W V X) :
    (w532251 f κ c T).v155653 T := ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem w371529 {S : w889322 B Z'' W' V X} {T : w889322 B Z W V X} : S.v155653 T ↔ ∃ f κ c, S = w532251 f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ w552745 f κ c T⟩

omit [Fintype Z''] in
theorem w665383 (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ) (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : w889322 B Z W V X) :
    w532251 f' κ' c' (w532251 f κ c T) = w532251 (fun b z => f' b (f b z)) (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  classical
  funext w855427 w'' x
  have pull : ∀ (p : Prop) [Decidable p] (H : (B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [w532251, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have : ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]

omit [Fintype Z''] in
theorem w184115 (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : w889322 B Z W V X) (z w x) :
    w532251 (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [w532251, Equiv.symm_apply_eq, ← funext_iff]
  simp

omit [Fintype Z''] in
theorem w483153 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (S T : w889322 B Z W V X) :
    w532251 f κ c (S + T) = w532251 f κ c S + w532251 f κ c T := by
  funext z w x
  simp only [w532251, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem w830664 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    w532251 f κ c (0 : w889322 B Z W V X) = 0 := by
  funext z w x; simp [w532251]

theorem w707299 (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ) (T : w889322 B Z W V X) :
    w532251 f κ c T = w889322.w842520 B (T.v038025 (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [w532251, w889322.w842520, w889322.v038025]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]

def w384863 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : w889322 B Z W V X) : w889322 B Z W V'' X'' := fun z w => w142603 K (T z w)

omit [Fintype Z''] in
theorem w092593 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : w889322 B Z W V X) :
    w532251 f κ c (w384863 K T) = w384863 K (w532251 f κ c T) := by
  funext z w x
  simp only [w532251, w384863, w142603, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp

def w671985 (S : w889322 B Z'' W' V'' X'') (y' : V'' → P) (T : w889322 B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = w384863 K (w532251 f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem w570612 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : w384863 K (0 : w889322 B Z W V X) = 0 :=
  funext fun _ => funext fun _ => w902425 K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem w637889 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : w889322 B Z W V X) :
    w384863 K (S + T) = w384863 K S + w384863 K T :=
  funext fun _ => funext fun _ => w342840 K _ _

omit [Fintype Z''] in
theorem w062726 {U : w889322 B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : w889322 B Z W V X) : w661838 U (w532251 f κ c T) = w532251 (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (w661838 U T) := by
  classical
  funext z w x
  simp only [w661838, w668941, w532251, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)

open Classical in
theorem w792437 (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    w668941 U (w142603 K T) = w142603 (fun (a : ∀ p, w933840 X' X'' p) (b : ∀ p, w933840 X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K (fun v => a (.inr v)) fun v => b (.inr v))
      (w668941 U T) := by
  funext a
  simp only [w668941, w142603, w900067, w182072, w460323, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]

namespace w671985
variable {S : w889322 B Z'' W'' V'' X''} {T : w889322 B Z W V X} {U : w889322 B Z' W' V' X'} {y'' : V'' → P} {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem v665726 : w671985 (0 : w889322 B Z'' W'' V'' X'') y'' T y := Or.inl rfl

theorem v915263 (h : w671985 S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, w830664, w570612])

theorem trans (h : w671985 S y'' T y) (h' : w671985 T y U y') : w671985 S y'' U y' := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  have hT := h.v915263 h0
  obtain ⟨-, -, x₀, -⟩ := w198727.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [w092593, w665383]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => w185491 ..⟩

theorem w242674 (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      w142603 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : w671985 S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, w384863, w142603, w184115, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem w030617 (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : w163708 y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : w671985 S y'' T y := by
  classical
  refine w242674 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, w142603]

theorem w300831 {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : w671985 (w384863 K T) y'' T y :=
  w242674 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [w384863]

theorem w883905 {S : w889322 B Z'' W'' V X} (h : S.v155653 T) : w671985 S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := w371529.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [w384863, w142603]

theorem w725465 {Y : V → Type} {S : w889322 B Z W V Y} (h : S.v949032 T) : w671985 S y T y := by
  obtain ⟨L, h⟩ := h
  have : S = w384863 (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ w300831 (Loc.w250658 y L)

theorem w513440 {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : w357961.v949032 S T) :
    w671985 (w889322.w842520 B S) y (w889322.w842520 B T) y :=
  let ⟨L, h⟩ := h; w725465 ⟨L, fun _ _ => h⟩

theorem v038025 (u : B → Z → W) (θ : B → Z → ℚ) : w671985 (w889322.w842520 B (T.v038025 u θ)) y T y :=
  w883905 (w371529.2 ⟨_, _, _, (w707299 (fun _ _ => ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)

theorem w563780 {T' : w889322 B Z W V X} (h : w671985 S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ w671985 R y'' T y ∧ w671985 R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, v665726, v665726⟩
  · exact ⟨_, _, by rw [w483153, w637889], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem w845182 {ι : Type} (s : Finset ι) {T : ι → w889322 B Z W V X} (h : w671985 S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → w889322 B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, w671985 (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => v665726⟩
  refine ⟨fun i => w384863 K (w532251 f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [w830664, w570612]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, w483153, w637889, ih]

theorem w368135 (h : w671985 S y'' T y) : w671985 (w661838 U S) (Sum.elim y' y'') (w661838 U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [w661838, w668941])
  have l : ∀ {E : Type} {Y : E → Type} (w : E → P), w163708 (Sum.elim y' w) y'
      fun (a : ∀ p, w933840 X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r : ∀ {E : Type} {Y : E → Type} (w : E → P), w163708 (Sum.elim y' w) w
      fun (a : ∀ p, w933840 X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).w303925 (l y) (l y'')).mul
    (hK.w303925 (r y) (r y'')), Eq.trans ?_ (congrArg _ (w062726 f κ c T))⟩
  funext z w
  exact w792437 ..

theorem w966746 : w671985 (w661838 T U) (Sum.elim y y') (w661838 U T) (Sum.elim y' y) :=
  w030617 (.prodComm ..) Prod.swap (g := fun a => v569708 (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..

theorem w159772 [Fintype W'] (h : w671985 S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : w671985 (w661838 S U) (Sum.elim y'' y') (w661838 T U) (Sum.elim y y') :=
  w966746.trans (h.w368135.trans w966746)

end w671985

end w357961.v174784.w918413
