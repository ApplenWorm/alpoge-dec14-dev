module

public import P.M40621

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v879065
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def v602423 (a : ι → v879065 A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (w683382 a).X o :=
  Option.rec i fun p =>
    Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
      p.1 p.2

section emb
variable {a : ι → v879065 A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem w711972 (l) : v602423 a i y (some ⟨i, l⟩) = some (y l) := by
  simp [v602423]; rfl

open Classical in
theorem w848586 (h : j ≠ i) (l) : v602423 a i y (some ⟨j, l⟩) = none := by
  simp [v602423, Function.update_of_ne h]; rfl

theorem w404492 {z : ∀ o, (w683382 a).X o} : z = v602423 a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun j l h => w848586 y h l, w711972 y⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  funext o
  rcases o with _ | ⟨j, l⟩
  · exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [h2, w711972]
  · rw [h1 j l h, w848586 y h]

theorem w624309 : Function.Injective (v602423 a i) := by
  exact fun y y' h => funext fun l =>
    Option.some_injective _ ((w711972 y l).symm.trans ((congrFun h _).trans (w711972 y' l)))

theorem w230208 : (w683382 a).v764731 (v602423 a i y) = (a i).v764731 y := by
  show ∑ o : Option (Σ j, (a j).L), (w683382 a).wt o (v602423 a i y o) + 0 = _
  rw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i (fun j _ h => sum_eq_zero fun l _ =>
    (congrArg ((w683382 a).wt _) (w848586 y h l)).trans rfl) (by simp), add_zero, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun l _ => (congrArg ((w683382 a).wt _) (w711972 y l)).trans rfl) rfl
end emb

theorem w147781 (a : ι → v879065 A) (ω : ι × A) (z) :
    (w683382 a).T ω z = ∑ y, w344779 (z = v602423 a ω.1 y) * (a ω.1).T ω.2 y := by
  simp only [w404492, w171781, mul_assoc]
  simp only [w683382, w930260.w088085, w184558, mul_sum]

theorem w977514 (a : ι → v879065 A) (i : ι) (ω : A) (y) :
    (w683382 a).T (i, ω) (v602423 a i y) = (a i).T ω y := by
  rw [w147781]; simp only [w624309.eq_iff, w902014]

theorem w513030 {a : ι → v879065 A} {ω : ι × A} {z} (h : (w683382 a).T ω z ≠ 0) :
    ∃ y, z = v602423 a ω.1 y := by
  rw [w147781] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, w154526.1 (left_ne_zero_of_mul hy)⟩

theorem w503394 {a : ι → v879065 A} {ω : ι × A} {z : ∀ o, (w683382 a).X o} (h : z none ≠ ω.1) :
    (w683382 a).T ω z = 0 := by
  exact if_neg h

theorem w415553 [Fintype A] (a : ι → v879065 A) (f : ι × A → ℚ) (z : ∀ o, (w683382 a).X o) :
    ∑ α, f α * (w683382 a).T α z = ∑ ω, f (z none, ω) * (w683382 a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single (show ι from z none) (fun b _ hb => sum_eq_zero fun ω _ => by
    rw [w503394 (ω := (b, ω)) (Ne.symm hb), mul_zero]) fun h => absurd (mem_univ _) h

theorem w735082 (a : ι → v879065 A) (i : ι) :
    (fun z y => w344779 (z = v602423 a i y)) ∈ w240258 (w683382 a).X (a i).X (w683382 a).d (a i).d := by
  refine w801482 (w683382 a).d (fun o z y => z o = v602423 a i y o) (fun o x₁ x₂ y₁ y₂ h h' => ?_)
    fun _ _ => funext_iff
  have : v602423 a i y₁ o = v602423 a i y₂ o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    rcases eq_or_ne j i with rfl | hj
    · rw [w711972, w711972, h' l rfl]
    · rw [w848586 _ hj, w848586 _ hj]
  dsimp only
  rw [h o rfl, this]

theorem w058669 (a : ι → v879065 A) (i : ι) : ((w683382 a).v663963 (Prod.mk i)).Loc (a i) := by
  exact ⟨_, w735082 a i, fun ω z => w147781 a (i, ω) z, fun ω z y _ h => by
    obtain rfl := w154526.1 h; exact (w230208 y).le⟩

theorem w612460 (a : ι → v879065 A) (i : ι) : (a i).Loc ((w683382 a).v663963 (Prod.mk i)) := by
  refine Loc.v309051 (P := fun _ => ∀ l, (a i).X l) (fun _ => v602423 a i) (fun ω => (a i).T ω)
    (fun ω => w147781 a (i, ω)) (w647242 (w735082 a i)) (fun ω x => ?_) fun ω x y _ h => ?_
  · simp only [w624309.eq_iff, w013819]
  · obtain rfl := w624309 (w154526.1 h); exact (w230208 _).ge

theorem Loc.w720720 {a : ι → v879065 A} {e : v879065 (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, w344779 (x = n ω.1 y) * (a ω.1).T ω.2 y)
    (hw : ∀ i y, e.v764731 (n i y) ≤ (a i).v764731 y)
    {J : Type} [Finite J] (z : J → v297605) (R : J → (∀ l, e.X l) → (∀ o, (w683382 a).X o) → Prop)
    (hR : ∀ j, w509897 e.d (w683382 a).d (z j) (R j))
    (h : ∀ i y x, (∀ j, R j x (v602423 a i y)) ↔ x = n i y) :
    e.Loc (w683382 a) := by
  refine Loc.v309051 (P := fun ω => ∀ l, (a ω.1).X l) (fun ω => v602423 a ω.1) (fun ω => (a ω.1).T ω.2)
    (w147781 a) (w801482 z R hR fun _ _ => Iff.rfl) (fun ω x => ?_) fun ω x y _ hK => ?_
  · rw [hT]; simp only [h]
  · obtain rfl := (h _ _ _).1 (w154526.1 hK); exact (hw _ y).trans (w230208 y).ge

theorem w105216 (a : ι → v879065 A) (g : P → ι) :
    ((w683382 a).v663963 (Prod.map g id)).Loc (w683382 fun p => a (g p)) := by
  refine Loc.w720720 (fun p => v602423 a (g p)) (fun ω => w147781 a _) (fun p y => (w230208 y).le)
    (fun j : Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L) =>
      j.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun j x z => match j with
      | none => x none = g (z none)
      | some (.inl q) => z (some q) = none ∨ x (some ⟨g q.1, q.2⟩) = z (some q)
      | some (.inr q) =>
        x (some q) = none ∨ ∃ p l, (⟨g p, l⟩ : Σ i, (a i).L) = q ∧ z (some ⟨p, l⟩) ≠ none)
    ?_ fun p y x => ?_
  · rintro (_ | ⟨p, l⟩ | ⟨i, l⟩) x₁ x₂ z₁ z₂ hx hz <;> dsimp only
    · rw [hx none rfl, hz none rfl]
    · rw [hz (some ⟨p, l⟩) rfl, hx (some ⟨g p, l⟩) rfl]
    · rw [hx (some ⟨i, l⟩) rfl]
      exact propext (or_congr_right (exists_congr fun p => exists_congr fun l' =>
        and_congr_right fun h => by cases h; rw [hz (some ⟨p, l'⟩) rfl]))
  refine Iff.trans ?_ (w404492 (z := x) y).symm
  refine ⟨fun H => ⟨H none, fun i l hi => ?_, fun l => ?_⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  · obtain h | ⟨q, l', he, hn⟩ := H (some (.inr ⟨i, l⟩))
    · exact h
    rcases eq_or_ne q p with rfl | hq
    · exact absurd (congrArg Sigma.fst he).symm hi
    · exact absurd (w848586 (a := fun p => a (g p)) y hq l') hn
  · obtain h | h := H (some (.inl ⟨p, l⟩)) <;> rw [w711972] at h
    · exact absurd h (Option.some_ne_none _)
    · exact h
  rintro (_ | ⟨q, l⟩ | ⟨i, l⟩)
  · exact h0
  · rcases eq_or_ne q p with rfl | hq
    · exact Or.inr (by rw [w711972]; exact h2 l)
    · exact Or.inl (w848586 (a := fun p => a (g p)) y hq l)
  · by_cases hi : i = g p
    · subst hi; exact Or.inr ⟨p, l, rfl, by rw [w711972]; exact Option.some_ne_none _⟩
    · exact Or.inl (h1 i l hi)

open Classical in
private def v918387 {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def w342312 (a : ι → v879065 A) (i : ι) (z : v297605) (x : ∀ o, (w683382 a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def w314403 (a : ι → v879065 A) (i : ι) (z : v297605) (x : ∀ o, (w683382 a).X o) (y : ∀ l, (a i).X l) :
    Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def w939916 (a : ι → v879065 A) (i : ι) (z : v297605) (x : ∀ o, (w683382 a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def w902366 (a a' : ι → v879065 A) (i : ι)
    (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : v297605)
    (x : ∀ o, (w683382 a).X o) (x' : ∀ o, (w683382 a').X o) : ℚ :=
  w344779 (w342312 a' i z x') * v918387 B (fun p => w314403 a i z x p.1 ∧ w314403 a' i z x' p.2) +
    w344779 (¬w342312 a' i z x') * w344779 (w939916 a i z x)

section factor
variable {a a' : ι → v879065 A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : v297605}

private theorem w815659 {x₁ x₂ : ∀ o, (w683382 a).X o} (h : ∀ o, (w683382 a).d o = z → x₁ o = x₂ o) :
    w342312 a i z x₁ = w342312 a i z x₂ ∧ w314403 a i z x₁ = w314403 a i z x₂ ∧
      w939916 a i z x₁ = w939916 a i z x₂ := by
  have e : ∀ l, (a i).d l = z → x₁ (some ⟨i, l⟩) = x₂ (some ⟨i, l⟩) := fun l => h (some ⟨i, l⟩)
  have e0 : z = 0 → x₁ none = x₂ none := fun hz => h none hz.symm
  refine ⟨?_, funext fun y => ?_, ?_⟩ <;> simp +contextual only [w342312, w314403, w939916, e, e0]

private theorem w967273 : w509897 (w683382 a).d (w683382 a').d z (w902366 a a' i B z) := by
  intro x₁ x₂ x₁' x₂' h h'
  obtain ⟨-, e₁, e₂⟩ := w815659 (i := i) h
  obtain ⟨s, e₁', -⟩ := w815659 (i := i) h'
  unfold w902366
  rw [e₁, e₂, s, e₁']

private theorem w538192 {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z)
    (x) (y') :
    w902366 a a' i B z x (v602423 a' j y') = w344779 (w939916 a i z x) := by
  have hs : ¬w342312 a' i z (v602423 a' j y') := fun ⟨h0, h1⟩ =>
    hz.elim (fun hz => hj (h0 hz).symm) fun ⟨l, hl⟩ => h1 l hl (w848586 y' hj l)
  rw [w902366, w656982 hs, w784055 hs, zero_mul, zero_add, one_mul]

private theorem w735409 (x) (y' : ∀ l, (a' i).X l) :
    w902366 a a' i B z x (v602423 a' i y') =
    v918387 B fun p => w314403 a i z x p.1 ∧ w314403 a' i z (v602423 a' i y') p.2 := by
  have hs : w342312 a' i z (v602423 a' i y') :=
    ⟨fun _ => rfl, fun l _ => (w711972 y' l).trans_ne (Option.some_ne_none _)⟩
  rw [w902366, w784055 hs, w656982 (not_not.2 hs), one_mul, zero_mul, add_zero]

private theorem w695702 (hB : w509897 (a i).d (a' i).d z B) (y) (y') :
    w902366 a a' i B z (v602423 a i y) (v602423 a' i y') = B y y' := by
  have h : ∃ p : _ × _, w314403 a i z (v602423 a i y) p.1 ∧ w314403 a' i z (v602423 a' i y') p.2 :=
    ⟨(y, y'), fun l _ => w711972 y l, fun l _ => w711972 y' l⟩
  rw [w735409, v918387, dif_pos h]
  exact hB _ _ _ _
    (fun l hl => Option.some_injective _ ((h.choose_spec.1 l hl).symm.trans (w711972 y l)))
    fun l hl => Option.some_injective _ ((h.choose_spec.2 l hl).symm.trans (w711972 y' l))

private theorem w878175 {x} {y'} (h : w902366 a a' i B z x (v602423 a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  rw [w735409, v918387] at h
  split_ifs at h with hp
  · exact ⟨_, hp.choose_spec.1 l hl⟩
  · exact absurd rfl h
end factor

theorem w636446 {a a' : ι → v879065 A} (h : ∀ i, (a i).v119115 (a' i)) : (w683382 a).v119115 (w683382 a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp id fun ⟨l', h'⟩ => ⟨some ⟨i, l'⟩, h'⟩

theorem w739769 {a a' : ι → v879065 A} (ho : ∀ i, (a i).v119115 (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (w683382 a).Loc (w683382 a') := by
  classical
  choose K hK hT hw using h
  let Z i := insert 0 (univ.image (a' i).d)
  have w512847 : ∀ i l, (a i).d l ∈ Z i := fun i l =>
    mem_insert.2 ((ho i l).imp id fun ⟨l', h⟩ => mem_image.2 ⟨l', mem_univ _, h⟩)
  choose B hB w733795 using fun i => w322012 (hK i) (Z i) (mem_insert_self 0 _) (w512847 i)
    fun l => mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  let L (x : ∀ o, (w683382 a).X o) (x' : ∀ o, (w683382 a').X o) :=
    w344779 (x none = x' none) * ∏ i, ∏ z ∈ Z i, w902366 a a' i (B i z) z x x'
  have hE : ∀ i y y', L (v602423 a i y) (v602423 a' i y') = K i y y' := fun i y y' => by
    have h0 : v602423 a i y none = v602423 a' i y' none := rfl
    dsimp only [L]
    rw [w733795, w784055 h0, one_mul,
      prod_eq_single i (fun j _ hj => prod_eq_one fun z hz => ?_) (by simp)]
    · exact prod_congr rfl fun z _ => w695702 (hB i z) y y'
    · rw [w538192 hj
          ((mem_insert.1 hz).imp id fun h => (mem_image.1 h).imp fun _ h => h.2),
        w784055 (show w939916 a j z (v602423 a i y) from fun l _ => w848586 y hj l)]
  have hL : ∀ i x y', L x (v602423 a' i y') ≠ 0 → ∃ y, x = v602423 a i y := fun i x y' hx => by
    simp only [L, mul_ne_zero_iff, prod_ne_zero_iff, w154526] at hx
    choose y hy using fun l => w878175 (hx.2 i (mem_univ i) _ (w512847 i l)) rfl
    refine ⟨y, (w404492 y).2 ⟨hx.1, fun j l hj => ?_, hy⟩⟩
    have := hx.2 j (mem_univ j) _ (w512847 j l)
    rw [w538192 hj (ho j l)] at this
    exact w154526.1 this l rfl
  refine Loc.v309051 (P := fun ω => ∀ l, (a' ω.1).X l) (fun ω => v602423 a' ω.1)
    (fun ω => (a' ω.1).T ω.2) (w147781 a') (K := L)
    (w118756 (w509897.v509008 (z := 0) ?_) (w346333 _ fun i _ => w346333 _ fun z _ =>
      (w967273 (B := B i z)).v509008)) ?_ ?_
  · intro x₁ x₂ x₁' x₂' h h'
    dsimp only
    rw [h none rfl, h' none rfl]
  · rintro ⟨i, ω⟩ x
    by_cases hx : ∃ y, x = v602423 a i y
    · obtain ⟨y, rfl⟩ := hx
      rw [w977514, hT i ω y]
      exact sum_congr rfl fun y' _ => by rw [hE]
    · rw [show (w683382 a).T (i, ω) x = 0 from by_contra fun h0 => hx (w513030 h0)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hL i x y') hx), zero_mul]).symm
  · rintro ⟨i, ω⟩ x y' hc hx
    obtain ⟨y, rfl⟩ := hL i x y' hx
    exact (w230208 y).trans_le ((hw i ω y y' hc ((hE i y y').symm ▸ hx)).trans (w230208 y').ge)

theorem w958705 {a a' : ι → v879065 A} (h : ∀ i, (a i).w671985 (a' i)) : (w683382 a).w671985 (w683382 a') := by
  exact (w334755 (fun _ => v155653.v419109) h).lift w683382 fun _ _ hs => w371529.2
    ⟨w636446 fun i => (w371529.1 (hs i)).1,
      w739769 (fun i => (w371529.1 (hs i)).1) fun i => (w371529.1 (hs i)).2⟩

end w357961.v174784.v879065
