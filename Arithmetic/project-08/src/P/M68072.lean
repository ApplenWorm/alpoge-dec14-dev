module

public import P.M28054

@[expose] public section

open Filter
noncomputable section
namespace w357961.w560388.w662677
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem w214036 {k : ℕ →₀ ℤ} {c : ℤ} {v : w617383 p m} : v ∈ w796965 p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem w712084 {k : ℕ →₀ ℤ} {a : ℕ} {u : w617383 p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : w617383 p m}
    (w573381 : v ∈ w796965 p m k c) : w425505 a u v ∈ w796965 p m k c := by
  rw [w214036] at w573381 ⊢
  intro l hl
  rw [w965476, Finsupp.add_apply, Finsupp.smul_apply, w573381 l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [w573381 a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem w743046 {k : ℕ →₀ ℤ} {a : ℕ} {u : w617383 p m} (hu : ∀ l, k l ≠ k a → u l = 0) : w161170 (w519805 a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v w573381 => w712084 hu w573381) fun v w573381 => ?_
  refine ⟨w425505 a (-u) v, w712084 (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) w573381, ?_⟩
  have := w466190 a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem w826190 (v : w617383 p m) : w480725 (v657442 v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem w650187 (g : w234091 p m) (v : w617383 p m) : v481252 g (v657442 v) = v657442 (g.1 v) := by
  rw [v481252, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem w636103 {a : ℕ} {v : w617383 p m} (w573381 : v a = 0) : w735106 (Finsupp.single a 1) (v657442 v) := by
  have h : v657442 v ≤ w796965 p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, w214036]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem w994163 {L : Type*} [w694147 L] {q : ℕ} {x y : ℕ → ι → w560912 L} (P : ι → Prop)
    (h : w249114 q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : w249114 q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : w249114 q x y := by
  refine w249114.w932081 P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem w966370 {L : Type*} [w694147 L] {q : ℕ} {x x' : ℕ → ι → w560912 L} {T S U : ℕ → ι → w033884 L} {E : w033884 L}
    (A : w249114 q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : w249114 q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    w249114 q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (w249114.v712382 fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((w249114.v712382 fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (w249114.v712382 fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem w358811 {a : ℕ} {v : ι → w617383 p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    w509634 (X.w110838 a) p fun _ i => X.ζ (v657442 (v i)) := by
  have := fin.to_subtype
  refine w509634.w932081 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (v657442 (v i))) =
      fun _ _ => X.ζ (v657442 (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.w717780 (h i₀)).w002935 _

theorem w092559 {N : w816164 Ω} {y : Ω.F} (h : N.w746031 y) (D : ℕ) (t : (w702044 p)ˣ) : w287216 (N.tor p D t) • y = y :=
  w963078 fun a => w816164.w522434 (h a) _

theorem w147046 {g : w234091 p m} {k : ℕ →₀ ℤ} (h : w161170 g k k) (D : ℕ) (t : (w702044 p)ˣ) :
    Commute (X.a g) (w287216 ((X.v945348 k).tor p D t)) := by
  rw [commute_iff_eq, X.w434651, X.w684678 h]

theorem v791119 {a : ℕ} (ha : a ≠ 0) (t : ι → (w702044 p)ˣ) {s : ℕ → ι → (v879065 Ω)ˣ} {v : ι → w617383 p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.w110838 0).w697109 (s D i).1) (w537118 : ∀ D i, (X.w110838 a).w697109 (s D i).1)
    (w392112 : ∀ D i, Commute (X.a (w519805 0 (v663444 a))) (w287216 (s D i))) :
    w249114 p (fun D i => (w287216 ((X.w110838 0).tor p D (t i))⁻¹ * X.a (w519805 0 (v663444 a)) * w287216 ((X.w110838 0).tor p D (t i))) •
            w287216 (s D i) • X.ζ (v657442 (v663444 0 + v i)))
      fun D i => w287216 ((X.w110838 a).tor p D (t i) * s D i) • X.ζ (v657442 (v663444 0 + (v663444 a + v i))) := by
  have w042989 : w509634 (X.w110838 0) p fun D i => w287216 (s D i) • X.ζ (v657442 (v663444 0 + v i)) :=
    (w358811 X (v := fun i => v663444 0 + v i)
      ((fin.image (v663444 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).v791575 s0
  have w490593 : ∀ D i, (X.w110838 a).w746031 (w287216 (s D i) • X.ζ (v657442 (v663444 0 + v i))) := fun D i =>
    (w537118 D i).w990904 (X.w834862 (w826190 _) (w636103 (by simp [va, ha])))
  have w861866 : (Set.range fun i => v663444 0 + (v663444 a + v i)).Finite :=
    (fin.image fun w => v663444 0 + (v663444 a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have w400965 := (w358811 X (a := 0) w861866 fun i => by simp [v0, ha]).v791575 s0
  have w950745 := (w358811 X (a := a) w861866 fun i => by simp [va, ha]).v791575 w537118
  have hE : ∀ D i, X.a (w519805 0 (v663444 a)) • w287216 (s D i) • X.ζ (v657442 (v663444 0 + v i)) =
      w287216 (s D i) • X.ζ (v657442 (v663444 0 + (v663444 a + v i))) := fun D i => by
    rw [← mul_smul, (w392112 D i).eq, mul_smul, X.w217645 _ (w826190 _), w650187, w892202]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (w519805 0 (v663444 a)))
      (w287216 ((X.v945348 (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine w147046 X (w743046 fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := w248723.w932938 w042989 (w509634.w574338 w490593) t
  have B := w248723.w932938 w400965 w950745 t
  simp only [map_mul, map_inv] at A B ⊢
  exact (w966370 A B (fun D i => w092559 (w490593 D i) D (t i)) hE fun D i => hT D (t i)).trans
    (w249114.v712382 fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def w560527 (𝔞 : List (ℕ × (ι → w702044 p))) (D : ℕ) (i : ι) : (v879065 Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.w110838 l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def v821038 (m : ℕ) (𝔞 : List (ℕ × (ι → w702044 p))) (i : ι) : w617383 p m := (𝔞.map fun l => if l.2 i = 0 then 0 else v663444 l.1).sum
def rhs (𝔞 : List (ℕ × (ι → w702044 p))) (D : ℕ) (i : ι) : Ω.F := w287216 (w560527 X 𝔞 D i) • X.ζ (v657442 (v663444 0 + v821038 m 𝔞 i))

variable {𝔞 w367181 : List (ℕ × (ι → w702044 p))} {l : ℕ × (ι → w702044 p)} {i : ι}
theorem w043158 (h : l.2 i = 0) (D : ℕ) : w560527 X (l :: 𝔞) D i = w560527 X 𝔞 D i := by simp [w560527, h]
theorem w941295 (h : l.2 i ≠ 0) (D : ℕ) :
    w560527 X (l :: 𝔞) D i = (X.w110838 l.1).tor p D (Units.mk0 _ h) * w560527 X 𝔞 D i := by simp [w560527, h]
theorem w048831 (h : l.2 i = 0) : v821038 m (l :: 𝔞) i = v821038 m 𝔞 i := by simp [v821038, h]
theorem w049225 (h : l.2 i ≠ 0) : v821038 m (l :: 𝔞) i = v663444 l.1 + v821038 m 𝔞 i := by simp [v821038, h]

theorem w178250 (𝔞 : List (ℕ × (ι → w702044 p))) : (Set.range (v821038 m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (v663444 l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (w048831 h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (w049225 h).symm⟩

theorem w607135 {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : v821038 m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [w048831 hl]
    · rw [w049225 hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem w061598 {P : (v879065 Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.w110838 l.1).tor p D t)) (i : ι) : P (w560527 X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem w773496 (a D : ℕ) (i : ι) : (X.w110838 a).w697109 (w560527 X 𝔞 D i).1 :=
  w061598 X (P := fun u => (X.w110838 a).w697109 u.1) (fun _ => Commute.one_right _) (fun _ _ => w816164.w697109.mul)
    (fun _ _ _ => X.w533742 _ _ _) i

theorem w055980 {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (w519805 0 (v663444 a))) (w287216 (w560527 X 𝔞 D i)) := by
  refine w061598 X (P := fun u => Commute (X.a (w519805 0 (v663444 a))) (w287216 u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine w147046 X (w743046 fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem w471705 (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : w509634 (X.w110838 0) p (rhs X 𝔞) :=
  (w358811 X (v := fun i => v663444 0 + v821038 m 𝔞 i)
    (((w178250 𝔞).image (v663444 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [w607135 h0]).v791575 fun D i => w773496 X 0 D i

theorem w198927 (h : 𝔞.Perm w367181) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X w367181 D i := by
  have w573381 : v821038 m 𝔞 i = v821038 m w367181 i := (h.map _).sum_eq
  have ht : w560527 X 𝔞 D i = w560527 X w367181 D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.w533742 _ _ _ _)
  rw [rhs, rhs, w573381, ht]

theorem w072827 (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    w249114 p (fun D i => X.w868153 0 (v663444 l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have w918091 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine w994163 (fun i => l.2 i = 0) (w249114.v712382 fun D i => ?_) ?_
  · rw [rhs, rhs, w043158 X i.2, w048831 i.2, i.2, X.w951076, one_smul]
  · have S := v791119 X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => w560527 X 𝔞 D i) (v := fun i => v821038 m 𝔞 i)
      ((w178250 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => w607135 w918091 _)
      (fun i => w607135 ha _) (fun D i => w773496 X _ D _) (fun D i => w773496 X _ D _)
      fun D i => w055980 X w918091 ha D _
    refine (w249114.v712382 fun D i => ?_).trans (S.trans (w249114.v712382 fun D i => ?_))
    · rw [w248723.w868153, dite_eq_right i.2, rhs]
    · rw [rhs, w941295 X i.2, w049225 i.2]
end Right

end w357961.w560388.w662677
