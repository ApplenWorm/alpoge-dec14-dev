module

public import P.M66197
public import P.M03255

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def w112030 (a : ι → v879065 A) : w501933 where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  w123660 _ := rfl

@[reducible] def v717013 (a : ι → v879065 A) (v : Matrix ρ ι ℚ) : w943200 (w112030 a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * w930260.w088085 (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).w579066

def w988794 (ρ A : Type) [Fintype A] (c : ℝ) : ρ → v879065 A := fun _ => (v879065.v425603 A).up c

open Classical in
def w415764 (c : ℝ) (k : ρ × A) : ∀ l, (v879065.w683382 (w988794 ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem w020010 (c : ℝ) : Function.Injective (w415764 (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, w415764 c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem w398779 (c : ℝ) (k : ρ × A) : (v879065.w683382 (w988794 ρ A c)).T k (w415764 c k) = 1 := by
  refine (ite_eq_left rfl).trans ((w844210 (X := fun r => (w988794 ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem w507768 {c : ℝ} {k : ρ × A} {z} (h : (v879065.w683382 (w988794 ρ A c)).T k z ≠ 0) : z = w415764 c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := w614272 h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → v879065 A) (v : Matrix ρ ι ℚ)

def w557441 (i : ι) (k : ρ × A) (x : ∀ l, (w112030 a).X l) : ∀ l, (w482381 s (w988794 ρ A c) a v).X l :=
  Sum.rec (w415764 c k) (Option.rec i x)

theorem w549878 (i k x) : (w482381 s (w988794 ρ A c) a v).T (w557441 s c a v i k x) = (v717013 a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (w020010 c (w507768 h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (w398779 c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem w379005 (z) (h : (w482381 s (w988794 ρ A c) a v).T z ≠ 0) : ∃ i k x, z = w557441 s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := w507768 (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem w123727 (i k x) : (w482381 s (w988794 ρ A c) a v).v764731 (w557441 s c a v i k x) =
    c + ((a i).w579066 + ∑ l, (w112030 a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (v879065.w683382 (w988794 ρ A c)).wt l (w415764 c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (w415764 c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases w415764 c k (some p) <;> rfl
  have h2 : ∑ l, (v879065.w683382 a).wt l (Option.rec (motive := (v879065.w683382 a).X) i x l) =
      (a i).w579066 + ∑ l, (w112030 a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem w199214 (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (w482381 s (w988794 ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (v717013 a v).ex F s s G := by
  let b := ((v717013 a v).w895386 s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.w671985 (w482381 s (w988794 ρ A c) a v) ∧ (w482381 s (w988794 ρ A c) a v).w671985 b := by
    refine w151074 (fun x => w557441 s c a v (x .o) (x .t) fun l => x (.w759487 l)) ?_ (fun x x' e => ?_)
      (fun x => (w549878 s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (w415764 c) this) l
      exacts [e .o rfl, e (.w759487 p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, w020010 c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := w379005 s c a v z hz
      exact ⟨w651222.v750602 i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := w651222.w739677 x
      refine Eq.trans ?_ (w123727 s c a v i k x).symm
      have := (v717013 a v).w286129 s s i () k x
      simp only [w930260.v764731, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.w222813 F hG) (key.1.w222813 F hG)).trans (w930260.w079485 F _ _)

@[reducible] def v023617 : w943200 (w112030 a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (v717013 a v).T (w943200.v034729 (w112030 a) (ρ × A)).T
  w := Sum.elim (v717013 a v).w fun _ => 0

theorem w849010 : (w943200.v034729 (w112030 a) (ρ × A)).v949032 (v023617 a v) :=
  .w237201 .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem w002681 : (v023617 a v).v121055 .inl = v717013 a v := rfl

def w126730 (ρ : Type) (a : ι → v879065 A) : ι ⊕ ρ → v879065 A := Sum.elim a (w988794 ρ A 0)

open Classical in
def w666068 (o : ι ⊕ ρ × A) (x : ∀ l, (w112030 a).X l) : ∀ l, (w112030 (w126730 ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem w414118 (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    w930260.w088085 (X := fun i => (a i).X) i T x =
      w930260.w088085 (X := fun j => (w126730 ρ a j).X) (.inl i) T (w666068 a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (w844210 h1 hy).trans (w844210 (X := fun j => (w126730 ρ a j).X) (i := .inl i) (x := y)
      (z := w666068 a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := w614272 h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := w614272 h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem w361427 (k : ρ × A) (ω : A) (x) :
    w930260.w088085 (X := fun j => (w126730 ρ a j).X) (.inr k.1) ((v879065.v425603 A).T ω) (w666068 a (.inr k) x) =
      if k.2 = ω ∧ x = (w112030 a).blank then 1 else 0 := by
  by_cases hx : x = (w112030 a).blank
  · refine (w844210 (X := fun j => (w126730 ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (w614272 h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem w666674 (o : ι ⊕ ρ × A) (x) :
    ∑ l, (w112030 (w126730 ρ a)).wt l (w666068 a o x l) = ∑ l, (w112030 a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (w666068 a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases w666068 a o x ⟨.inr r, l⟩ <;> rfl

theorem w903368 [DecidableEq ρ] (h : ℝ) :
    ((v023617 a v).w895386 h s).w671985 ((v717013 (w126730 ρ a) (Matrix.fromCols v 1)).w895386 h s) := by
  classical
  refine w933345 (fun x => w651222.v750602 (Sum.map id Prod.fst (x .o)) () (x .t) (w666068 a (x .o) fun l => x (.w759487 l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.w759487 ⟨i, l⟩) rfl,
      congrArg (fun o => w666068 a o (fun l => x₁ (.w759487 l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := w651222.w739677 x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (w414118 a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (w361427 a k' k.2 x).symm)
      change (w943200.v034729 (w112030 a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := w651222.w739677 x
    refine (w943200.w286129 _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (w943200.w286129 _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (w666674 a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end w357961.v174784.w142066
