module

public import P.M72934

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v879065
variable {A B : Type}

def Loc (e e' : v879065 A) : Prop :=
  ∃ K ∈ w240258 e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.v764731 x ≤ e'.v764731 x'

def v119115 (e : v879065 A) (e' : v879065 B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem w371529 {e e' : v879065 A} : e.v155653 e' ↔ e.v119115 e' ∧ e.Loc e' :=
  and_congr_right fun _ => w527671 e.T e'.T fun x x' => e.v764731 x ≤ e'.v764731 x'

theorem Loc.w373349 {e e' : v879065 A} (h : e.Loc e') (h' : e.v119115 e') : e.w671985 e' :=
  Relation.ReflTransGen.single (w371529.2 ⟨h', h⟩)

theorem Loc.w757327 {e e' : v879065 A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l') (f : (∀ l, e.X l) → ℚ)
    (hf : (fun x _ => f x) ∈ w240258 e.X e'.X e.d e'.d) (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.v764731 x ≤ e'.v764731 (ψ x)) : e.Loc e' := by
  refine ⟨fun x x' => f x * w344779 (x' = ψ x), w118756 hf (w801482 e'.d (fun l x x' => x' l = ψ x l)
    (fun l _ _ _ _ h h' => by simp only [hψ l _ _ h, h' l rfl]) fun _ _ => funext_iff), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · simp only [hT, mul_assoc, ← mul_sum, w013819]
  · obtain ⟨w029106, hx⟩ := mul_ne_zero_iff.1 h'
    obtain rfl : x' = ψ x := w154526.1 hx
    exact hw ω x (hT ω x ▸ mul_ne_zero w029106 h)

theorem Loc.v309051 {e e' : v879065 A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ) (hT' : ∀ ω x', e'.T ω x' = ∑ p, w344779 (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ w240258 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.v764731 x ≤ e'.v764731 (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h h' => ?_⟩
  · simp only [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), w013819]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h)
    obtain rfl := w154526.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) h'

theorem Loc.v419109 (e : v879065 A) : e.Loc e :=
  Loc.w757327 id (fun l _ _ h => h l rfl) (fun _ => 1) (w618816 1) (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem v119115.v419109 (e : v879065 A) : e.v119115 e := fun l => Or.inr ⟨l, rfl⟩

theorem v155653.v419109 (e : v879065 A) : e.v155653 e := w371529.2 ⟨v119115.v419109 e, Loc.v419109 e⟩

def v957874 (e : v879065 A) [Fintype A] (q : B → A → ℚ) : v879065 B := { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.v957874 [Fintype A] {e e' : v879065 A} (h : e.Loc e') (q : B → A → ℚ) : (e.v957874 q).Loc (e'.v957874 q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β x => ?_, fun β x x' h h' => ?_⟩
  · change ∀ l, e.X l at x
    change ∑ α, q β α * e.T α x = ∑ x' : ∀ l, e'.X l, K x x' * ∑ α, q β α * e'.T α x'
    simp only [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hw α x x' (right_ne_zero_of_mul hα) h'

theorem Loc.v663963 {e e' : v879065 A} (h : e.Loc e') (f : B → A) : (e.v663963 f).Loc (e'.v663963 f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun β => hT (f β), fun β => hw (f β)⟩

theorem w240276 (e : v879065 A) (c : ℝ) (x) : (e.up c).v764731 x = e.v764731 x + c := (add_assoc _ _ _).symm

theorem Loc.up {e e' : v879065 A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h h' => (w240276 e c x).trans_le
    ((add_le_add (hw ω x x' h h') hc).trans_eq (w240276 e' c' x').symm)⟩

theorem Loc.v388146 {e e' : v879065 A} (h : e.Loc e') : e.v388146.Loc e'.v388146 :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, w948785 hK w375664 id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem w055817 (e : v879065 A) (t : ℝ) (x : ∀ l, e.X l) : (e.v563462 t).v764731 x = t * e.v764731 x := by
  rw [show e.v764731 x = ∑ l, e.wt l (x l) + e.w579066 from rfl, mul_add, mul_sum]
  rfl

theorem Loc.v563462 {e e' : v879065 A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) : (e.v563462 t).Loc (e'.v563462 t) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, w948785 hK (t • ·) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, fun ω x x' h h' =>
    (w055817 e t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h h') ht).trans_eq (w055817 e' t x').symm)⟩

theorem w974871 (e : v879065 A) (f : v879065 B) (x) :
    (e.mul f).v764731 x = e.v764731 (fun l => x (.inl l)) + f.v764731 fun l => x (.inr l) := by
  refine (congrArg (· + (e.w579066 + f.w579066)) (Fintype.sum_sum_type fun l => (e.mul f).wt l (x l))).trans ?_
  exact add_add_add_comm ..

theorem w968454 {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)} {_ : Fintype (∀ l, X (.inl l))}
    {_ : Fintype (∀ l, X (.inr l))} (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : v879065 A} {f f' : v879065 B} (h : e.Loc e') (h' : f.Loc f') : (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l)) fun l => x' (.inr l),
    w118756 (w948785 hK id _ _ (fun l _ _ h => h (.inl l) rfl) fun l _ _ h => h (.inl l) rfl)
      (w948785 hK' id _ _ (fun l _ _ h => h (.inr l) rfl) fun l _ _ h => h (.inr l) rfl), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · exact (congrArg₂ (· * ·) (hT _ _) (hT' _ _)).trans ((w968454 (X := (e'.mul f').X) _ _).symm.trans
      (sum_congr rfl fun _ _ => mul_mul_mul_comm ..))
  · rw [w974871, w974871]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h'))
      (hw' _ _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))

theorem w856518 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, v879065 (A p)) (x) :
    (v361912 e).v764731 x = ∑ p, (e p).v764731 fun l => x ⟨p, l⟩ := by
  refine (congrArg (· + ∑ p, (e p).w579066) (Fintype.sum_sigma fun l => (v361912 e).wt l (x l))).trans ?_
  exact sum_add_distrib.symm

theorem v119115.mul {A' B' : Type} {e : v879065 A} {e' : v879065 A'} {f : v879065 B} {f' : v879065 B'} (h : e.v119115 e') (h' : f.v119115 f') :
    (e.mul f).v119115 (e'.mul f') := by
  rintro (l | l)
  · exact (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  · exact (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem w411378 : w375664 0 = 0 := by
  ext i
  fin_cases i <;> simp [w375664]

theorem w319572 (p : v297605) : w375664 (w375664 p) = p := by
  ext i
  fin_cases i <;> simp [w375664]

theorem v828228 (e : v879065 A) : e.v388146.v388146 = e := by
  simp only [v388146, w319572]

theorem w671985.lift {e e' : v879065 A} (h : e.w671985 e') (Φ : v879065 A → v879065 B)
    (hΦ : ∀ e e', e.v119115 e' → e.Loc e' → (Φ e).v119115 (Φ e') ∧ (Φ e).Loc (Φ e')) : (Φ e).w671985 (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ h => w371529.2 (hΦ _ _ (w371529.1 h).1 (w371529.1 h).2)) _ _ h

end w357961.v174784.v879065
