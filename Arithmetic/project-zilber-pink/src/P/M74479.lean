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
  intro k k' h
  have h1 : k.1 = k'.1 := congrFun h none
  have h2 := congrFun h (some ⟨k.1, ()⟩)
  simp [w415764, h1] at h2
  exact Prod.ext h1 (Option.some.inj h2)

theorem w398779 (c : ℝ) (k : ρ × A) : (v879065.w683382 (w988794 ρ A c)).T k (w415764 c k) = 1 := by
  classical
  show (if k.1 = k.1 then _ else 0) = 1
  simp only [eq_self, ite_true]
  refine (w844210 (X := fun r => (w988794 ρ A c r).X) (i := k.1) (x := fun _ => k.2) ?_ ?_).trans
    ?_
  · intro j l hj
    simp [w415764, hj]
  · intro l
    simp [w415764]
  · simp [w988794, v879065.up, v879065.v425603]

theorem w507768 {c : ℝ} {k : ρ × A} {z} (h : (v879065.w683382 (w988794 ρ A c)).T k z ≠ 0) :
    z = w415764 c k := by
  classical
  change (if z none = k.1 then _ else 0) ≠ 0 at h
  split_ifs at h with h0
  · obtain ⟨h1, x, h2, h3⟩ := w614272 h
    simp [w988794, v879065.up, v879065.v425603] at h3
    funext l
    rcases l with _ | ⟨r, ⟨⟩⟩
    · exact h0
    · by_cases hr : r = k.1
      · subst hr
        exact (h2 ()).trans ((congrArg some h3).trans (ite_eq_left rfl).symm)
      · exact (h1 r () hr).trans (ite_eq_right hr).symm
  · exact absurd rfl h

private theorem w073493 {α : Type} (o : Option α) : o.elim 0 (fun _ => (0 : ℝ)) = 0 := by
  cases o <;> rfl

private theorem w045705 {L O Z K : Type} {X : L → Type} (x : ∀ v, w651222.w002935 O Z K X v) :
    w651222.v750602 (x .o) (x .z) (x .t) (fun l => x (.w759487 l)) = x := by
  funext v
  cases v <;> rfl

variable (s c : ℝ) (a : ι → v879065 A) (v : Matrix ρ ι ℚ)

def w557441 (i : ι) (k : ρ × A) (x : ∀ l, (w112030 a).X l) :
    ∀ l, (w482381 s (w988794 ρ A c) a v).X l :=
  Sum.rec (w415764 c k) (Option.rec i x)

theorem w549878 (i k x) :
    (w482381 s (w988794 ρ A c) a v).T (w557441 s c a v i k x) = (v717013 a v).T i () k x := by
  classical
  have hb : ∀ β, β ≠ k →
      (v879065.w683382 (w988794 ρ A c)).T β (fun l => w557441 s c a v i k x (.inl l)) = 0 := fun β hβ => by
    by_contra h
    exact hβ (w020010 c (a₁ := k) (w507768 h)).symm
  show ∑ β, ∑ α, _ = _
  rw [Finset.sum_eq_single k (fun β _ hβ => by simp [hb β hβ]) (by simp)]
  rw [Finset.sum_eq_single (i, k.2) ?_ (by simp)]
  · erw [w398779, mul_one]
    exact congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨j, ω⟩ _ w713276
    by_cases hj : i = j
    · subst hj
      have : k.2 ≠ ω := fun e => w713276 (by rw [e])
      simp [this]
    · have : (v879065.w683382 a).T (j, ω) (fun l => w557441 s c a v i k x (.inr l)) = 0 := ite_eq_right hj
      simp [this]

theorem w379005 (z) (h : (w482381 s (w988794 ρ A c) a v).T z ≠ 0) :
    ∃ i k x, z = w557441 s c a v i k x := by
  classical
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have hr := w507768 (right_ne_zero_of_mul (left_ne_zero_of_mul hα))
  have ha := right_ne_zero_of_mul hα
  change (if z (.inr none) = α.1 then _ else 0) ≠ 0 at ha
  split_ifs at ha with h0
  · refine ⟨α.1, β, fun p => z (.inr (some p)), funext fun l => ?_⟩
    rcases l with l | _ | p
    · exact congrFun hr l
    · exact h0
    · rfl
  · exact absurd rfl ha

theorem w123727 (i k x) : (w482381 s (w988794 ρ A c) a v).v764731 (w557441 s c a v i k x) =
    c + ((a i).w579066 + ∑ l, (w112030 a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  simp only [w930260.v764731]
  erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [w482381, v796793, w930260.up, v879065.w683382, w988794, v879065.up, v879065.v425603, w557441]
  erw [Finset.sum_eq_zero fun p _ => w073493 (w415764 c k (some p))]
  ring

theorem w199214 (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) :
    (w482381 s (w988794 ρ A c) a v).ex F G =
      Real.exp (-(s * Real.log (Fintype.card A)) / G) * (v717013 a v).ex F s s G := by
  have hi := w151074 (a := ((v717013 a v).w895386 s s).up (-(s * Real.log (Fintype.card A))))
    (b := w482381 s (w988794 ρ A c) a v) (fun x => w557441 s c a v (x .o) (x .t) fun l => x (.w759487 l))
    ?_ ?_ ?_ ?_ ?_
  · rw [← le_antisymm (w930260.w671985.w222813 F hi.1 hG) (w930260.w671985.w222813 F hi.2 hG), w930260.w079485]
  · intro v' x₁ x₂ hx
    rcases v' with l | _ | p
    · have : x₁ .t = x₂ .t := hx .t (by
        cases l <;> simp [w482381, v796793, w930260.up, v879065.w683382, w988794, v879065.up, v879065.v425603, w501933.v485645]
        rfl)
      show w415764 c (x₁ .t) l = w415764 c (x₂ .t) l
      rw [this]
    · exact hx .o (by simp [w482381, v796793, w930260.up, v879065.w683382, w501933.v485645])
    · exact hx (.w759487 p) rfl
  · intro x₁ x₂ h
    funext v
    rcases v with _ | _ | _ | l
    · exact congrFun h (.inr none)
    · rfl
    · exact w020010 c (funext fun l => congrFun h (.inl l))
    · exact congrFun h (.inr (some l))
  · intro x
    exact (w549878 s c a v _ _ _).symm
  · intro x' hx'
    obtain ⟨i, k, x, rfl⟩ := w379005 s c a v x' hx'
    exact ⟨w651222.v750602 i () k x, rfl⟩
  · intro x _
    obtain ⟨i, b, k, y, rfl⟩ : ∃ i b k y, x = w651222.v750602 i b k y := ⟨_, _, _, _, (w045705 x).symm⟩
    show _ = (w482381 s (w988794 ρ A c) a v).v764731 (w557441 s c a v i k y)
    rw [w123727]
    have hu : (((v717013 a v).w895386 s s).up (-(s * Real.log (Fintype.card A)))).v764731
        (w651222.v750602 i b k y) =
          ((v717013 a v).w895386 s s).v764731 (w651222.v750602 i b k y) - s * Real.log (Fintype.card A) := by
      simp only [w930260.v764731, w930260.up]
      rw [zero_add, add_zero, ← sub_eq_add_neg]
      rfl
    rw [hu, w943200.w286129, hc]
    ring

@[reducible] def v023617 : w943200 (w112030 a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (v717013 a v).T (w943200.v034729 (w112030 a) (ρ × A)).T
  w := Sum.elim (v717013 a v).w fun _ => 0

theorem w849010 : (w943200.v034729 (w112030 a) (ρ × A)).v949032 (v023617 a v) :=
  w943200.v949032.w237201 Sum.inr id (fun _ _ => rfl) fun _ => le_rfl

theorem w002681 : (v023617 a v).v121055 .inl = v717013 a v := rfl

def w126730 (ρ : Type) (a : ι → v879065 A) : ι ⊕ ρ → v879065 A := Sum.elim a (w988794 ρ A 0)

open Classical in
def w666068 (o : ι ⊕ ρ × A) (x : ∀ l, (w112030 a).X l) : ∀ l, (w112030 (w126730 ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem w414118 (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    w930260.w088085 (X := fun i => (a i).X) i T x =
      w930260.w088085 (X := fun j => (w126730 ρ a j).X) (.inl i) T (w666068 a (.inl i) x) := by
  unfold w930260.w088085
  congr 1
  refine propext
    ⟨fun h j l hj => ?_, fun h j l hj => h (.inl j) l fun e => hj (Sum.inl_injective e)⟩
  rcases j with j | r
  · exact h j l fun e => hj (congrArg _ e)
  · rfl

open Classical in
theorem w361427 (k : ρ × A) (ω : A) (x) :
    w930260.w088085 (X := fun j => (w126730 ρ a j).X) (.inr k.1) ((v879065.v425603 A).T ω)
        (w666068 a (.inr k) x) =
      if k.2 = ω ∧ x = (w112030 a).blank then 1 else 0 := by
  by_cases hx : x = (w112030 a).blank
  · subst hx
    refine (w844210 (x := fun _ => k.2) ?_ ?_).trans ?_
    · rintro (j | r) l hj
      · rfl
      · exact ite_eq_right fun e => hj (by rw [e])
    · intro l
      exact ite_eq_left rfl
    · simp [v879065.v425603]
  · rw [ite_eq_right fun h => hx h.2]
    by_contra h
    exact hx (funext fun ⟨i, l⟩ => (w614272 h).1 (.inl i) l Sum.inl_ne_inr)

theorem w666674 (o : ι ⊕ ρ × A) (x) :
    ∑ l, (w112030 (w126730 ρ a)).wt l (w666068 a o x l) = ∑ l, (w112030 a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp [w666068, w126730, w988794, v879065.up, v879065.v425603, w073493]
  rfl

theorem w903368 [DecidableEq ρ] (h : ℝ) :
    ((v023617 a v).w895386 h s).w671985 ((v717013 (w126730 ρ a) (Matrix.fromCols v 1)).w895386 h s) := by
  refine w933345 (fun x => w651222.v750602 (Sum.map id Prod.fst (x .o)) () (x .t)
    (w666068 a (x .o) fun l => x (.w759487 l))) ?_ ?_ ?_
  · intro v' x₁ x₂ hx
    rcases v' with _ | _ | _ | ⟨j | r, l⟩
    · exact congrArg _ (hx .o rfl)
    · rfl
    · exact hx .t rfl
    · exact hx (.w759487 ⟨j, l⟩) rfl
    · exact congrArg (fun o => w666068 a o (fun l => x₁ (.w759487 l)) ⟨.inr r, l⟩)
        (hx .o (by simp [w501933.v485645, w126730, w988794, v879065.up, v879065.v425603]))
  · intro x
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = w651222.v750602 o b k y := ⟨_, _, _, _, (w045705 x).symm⟩
    rcases o with i | k'
    · show v k.1 i * _ = Matrix.fromCols v 1 k.1 (.inl i) * _
      rw [Matrix.fromCols_apply_inl, w414118 (ρ := ρ)]
      rfl
    · show (w943200.v034729 (w112030 a) (ρ × A)).T k' () k y = (1 : Matrix ρ ρ ℚ) k.1 k'.1 *
          w930260.w088085 (X := fun j => (w126730 ρ a j).X) (.inr k'.1) ((v879065.v425603 A).T k.2)
            (w666068 a (.inr k') y)
      rw [Matrix.one_apply, w361427]
      by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2
      · obtain rfl : k' = k := Prod.ext h1 h2
        by_cases hy : y = fun _ => none
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hy⟩, one_mul]
          exact ite_eq_left ⟨rfl, hy⟩
        · rw [ite_eq_left rfl, ite_eq_right fun h => hy h.2, one_mul]
          exact ite_eq_right fun h => hy h.2
      all_goals simp [h1, h2, Prod.ext_iff, eq_comm (a := k.1)]
  · intro x _
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = w651222.v750602 o b k y := ⟨_, _, _, _, (w045705 x).symm⟩
    apply le_of_eq
    erw [w943200.w286129, w943200.w286129, w666674]
    rcases o with i | k'
    · rfl
    · simp [w126730, w988794, v879065.up, v879065.v425603, w651222.v750602]

end w357961.v174784.w142066
