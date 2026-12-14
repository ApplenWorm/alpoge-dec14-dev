module

public import P.M40621

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v879065
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def v602423 (a : ι → v879065 A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (w683382 a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → v879065 A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem w711972 (l) : v602423 a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem w848586 (h : j ≠ i) (l) : v602423 a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem w404492 {z : ∀ o, (w683382 a).X o} : z = v602423 a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => w848586 y h l, w711972 y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (w711972 y l).symm
      · exact (h₁ j l h).trans (w848586 y h l).symm

theorem w624309 : Function.Injective (v602423 a i) := fun y y' h => funext fun l =>
  Option.some.inj ((w711972 y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (w711972 y' l)))

theorem w230208 : (w683382 a).v764731 (v602423 a i y) = (a i).v764731 y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (w683382 a).wt (some p) (v602423 a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [w848586 y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [w711972 y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (w683382 a).wt o (v602423 a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem w147781 (a : ι → v879065 A) (ω : ι × A) (z) :
    (w683382 a).T ω z = ∑ y, w344779 (z = v602423 a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (w184558 _).trans ((congrArg _ ((w184558 _).trans
    (congrArg _ (sum_congr rfl fun _ _ => w184558 _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [w404492, w171781, mul_assoc]
  rfl

theorem w977514 (a : ι → v879065 A) (i : ι) (ω : A) (y) : (w683382 a).T (i, ω) (v602423 a i y) = (a i).T ω y := by
  simp only [w147781, w624309.eq_iff, w902014]

theorem w513030 {a : ι → v879065 A} {ω : ι × A} {z} (h : (w683382 a).T ω z ≠ 0) : ∃ y, z = v602423 a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (w147781 a ω z ▸ h)
  exact ⟨y, w154526.1 (left_ne_zero_of_mul hy)⟩

theorem w503394 {a : ι → v879065 A} {ω : ι × A} {z : ∀ o, (w683382 a).X o} (h : z none ≠ ω.1) : (w683382 a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := w513030 h'; h (hy ▸ rfl)

theorem w415553 [Fintype A] (a : ι → v879065 A) (f : ι × A → ℚ) (z : ∀ o, (w683382 a).X o) :
    ∑ α, f α * (w683382 a).T α z = ∑ ω, f (z none, ω) * (w683382 a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [w503394 hi.symm, mul_zero]

theorem w735082 (a : ι → v879065 A) (i : ι) :
    (fun z y => w344779 (z = v602423 a i y)) ∈ w240258 (w683382 a).X (a i).X (w683382 a).d (a i).d := by
  refine w801482 (w683382 a).d (fun o z y => z o = v602423 a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e : v602423 a i y o = v602423 a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [w711972, w711972, h' l rfl]
      · rw [w848586 y hj, w848586 y' hj]
  simp only [e, h o rfl]

theorem w058669 (a : ι → v879065 A) (i : ι) : ((w683382 a).v663963 (Prod.mk i)).Loc (a i) :=
  ⟨_, w735082 a i, fun ω z => w147781 a (i, ω) z, fun _ _ y _ h => (w154526.1 h).symm ▸ (w230208 y).le⟩

theorem w612460 (a : ι → v879065 A) (i : ι) : (a i).Loc ((w683382 a).v663963 (Prod.mk i)) := by
  refine Loc.v309051 (fun _ => v602423 a i) (a i).T (fun ω z => w147781 a (i, ω) z) (w647242 (w735082 a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [w624309.eq_iff, w013819]
  · obtain rfl : y' = y := w624309 (w154526.1 h)
    exact (w230208 y').ge

theorem Loc.w720720 {a : ι → v879065 A} {e : v879065 (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, w344779 (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.v764731 (n i y) ≤ (a i).v764731 y)
    {J : Type} [Finite J] (z : J → v297605) (R : J → (∀ l, e.X l) → (∀ o, (w683382 a).X o) → Prop)
    (hR : ∀ j, w509897 e.d (w683382 a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (v602423 a i y)) ↔ x = n i y) :
    e.Loc (w683382 a) := by
  refine Loc.v309051 (fun ω => v602423 a ω.1) (fun ω => (a ω.1).T ω.2) (w147781 a) (w801482 z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (w154526.1 hx)
  exact (hw _ y).trans (w230208 y).ge

theorem w105216 (a : ι → v879065 A) (g : P → ι) : ((w683382 a).v663963 (Prod.map g id)).Loc (w683382 fun p => a (g p)) := by
  refine Loc.w720720 (fun p => v602423 a (g p)) (fun ω => w147781 a _) (fun _ y => (w230208 y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (w404492 y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, w713276⟩
    refine w713276 (w848586 (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := w711972 (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((w711972 y l).trans (w711972 (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (w848586 (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (w711972 (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (w848586 y hj l)

open Classical in
private def v918387 {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def w342312 (a : ι → v879065 A) (i : ι) (z : v297605) (x : ∀ o, (w683382 a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def w314403 (a : ι → v879065 A) (i : ι) (z : v297605) (x : ∀ o, (w683382 a).X o) (y : ∀ l, (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def w939916 (a : ι → v879065 A) (i : ι) (z : v297605) (x : ∀ o, (w683382 a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def w902366 (a a' : ι → v879065 A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : v297605)
    (x : ∀ o, (w683382 a).X o) (x' : ∀ o, (w683382 a').X o) : ℚ :=
  w344779 (w342312 a' i z x') * v918387 B (fun p => w314403 a i z x p.1 ∧ w314403 a' i z x' p.2) +
    w344779 (¬w342312 a' i z x') * w344779 (w939916 a i z x)

section factor
variable {a a' : ι → v879065 A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : v297605}

private theorem w815659 {x₁ x₂ : ∀ o, (w683382 a).X o} (h : ∀ o, (w683382 a).d o = z → x₁ o = x₂ o) :
    w342312 a i z x₁ = w342312 a i z x₂ ∧ w314403 a i z x₁ = w314403 a i z x₂ ∧ w939916 a i z x₁ = w939916 a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem w967273 : w509897 (w683382 a).d (w683382 a').d z (w902366 a a' i B z) := fun _ _ _ _ h h' => by
  rw [w902366, w902366, (w815659 h').1, (w815659 h').2.1, (w815659 h).2.1,
    (w815659 h).2.2]

private theorem w538192 {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    w902366 a a' i B z x (v602423 a' j y') = w344779 (w939916 a i z x) := by
  have h : ¬w342312 a' i z (v602423 a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (w848586 y' hj l)
  rw [w902366, w656982 h, w784055 h, zero_mul, zero_add, one_mul]

private theorem w735409 (x) (y' : ∀ l, (a' i).X l) : w902366 a a' i B z x (v602423 a' i y') =
    v918387 B fun p => w314403 a i z x p.1 ∧ w314403 a' i z (v602423 a' i y') p.2 := by
  have h : w342312 a' i z (v602423 a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (w711972 y' l).symm.trans e⟩
  rw [w902366, w784055 h, w656982 (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem w695702 (hB : w509897 (a i).d (a' i).d z B) (y) (y') :
    w902366 a a' i B z (v602423 a i y) (v602423 a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, w314403 a i z (v602423 a i y) p.1 ∧ w314403 a' i z (v602423 a' i y') p.2 :=
    ⟨(y, y'), fun l _ => w711972 y l, fun l _ => w711972 y' l⟩
  refine (w735409 _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (w711972 y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (w711972 y' l))

private theorem w878175 {x} {y'} (h : w902366 a a' i B z x (v602423 a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((w735409 x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem w636446 {a a' : ι → v879065 A} (h : ∀ i, (a i).v119115 (a' i)) : (w683382 a).v119115 (w683382 a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem w739769 {a a' : ι → v879065 A} (ho : ∀ i, (a i).v119115 (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (w683382 a).Loc (w683382 a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset v297605 := fun i => insert 0 (univ.image (a' i).d)
  have w512847 (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB w733795 using fun i => w322012 (hK i) (Z i) ((w512847 i 0).2 (Or.inl rfl)) (fun l => (w512847 i _).2 (ho i l))
    fun l => (w512847 i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (w683382 a).X o) → (∀ o, (w683382 a').X o) → ℚ := fun x x' =>
    w344779 ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, w902366 a a' i (B i z) z x x'
  have hL : L ∈ w240258 (w683382 a).X (w683382 a').X (w683382 a).d (w683382 a').d :=
    w118756 (w509897.v509008 (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (w346333 _ fun i _ => w346333 _ fun z _ => w967273.v509008)
  have w246726 (i y y') : L (v602423 a i y) (v602423 a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (w784055 rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (w538192 hj ((w512847 j z).1 hz) _ _).trans (w784055 fun l _ => w848586 y hj l)
    · rw [one_mul, w733795]
      exact prod_congr rfl fun z _ => w695702 (hB i z) y y'
  have hsupp (i x y') (h : L x (v602423 a' i y') ≠ 0) : ∃ y, x = v602423 a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((w512847 j _).2 (ho j l))
    choose y hy using fun l => w878175 (hf i l) rfl
    refine ⟨y, (w404492 y).2 ⟨w154526.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact w154526.1 ((w538192 hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.v309051 (fun ω => v602423 a' ω.1) (fun ω => (a' ω.1).T ω.2) (w147781 a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = v602423 a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [w246726, ← hT]
      exact w977514 a ω.1 ω.2 y
    · rw [not_not.1 (mt w513030 hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [w230208, w230208]
    exact hw _ _ y y' h (w246726 _ y y' ▸ h')

theorem w958705 {a a' : ι → v879065 A} (h : ∀ i, (a i).w671985 (a' i)) : (w683382 a).w671985 (w683382 a') :=
  Relation.ReflTransGen.lift w683382 (fun _ _ h => w371529.2 ⟨w636446 fun i => (w371529.1 (h i)).1,
    w739769 (fun i => (w371529.1 (h i)).1) fun i => (w371529.1 (h i)).2⟩) _ _
    (w334755 (r := fun _ => v155653) (fun _ => v155653.v419109) h)

end w357961.v174784.v879065
