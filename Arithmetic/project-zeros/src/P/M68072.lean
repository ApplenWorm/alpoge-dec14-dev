module

public import P.M28054
import P.M18057

@[expose] public section

open Filter
noncomputable section
namespace w357961.w560388.w662677
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem w743046 {k : ℕ →₀ ℤ} {a : ℕ} {u : w617383 p m} (hu : ∀ l, k l ≠ k a → u l = 0) :
    w161170 (w519805 a u) k k :=
  w560388.w743046 (w214036.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact Finsupp.erase_same
    · rw [Finsupp.erase_ne h]
      exact hu l hl)

omit [Fact p.Prime] in
theorem w826190 (v : w617383 p m) : w480725 (v657442 v) := .inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem w650187 (g : w234091 p m) (v : w617383 p m) : v481252 g (v657442 v) = v657442 (g.1 v) := w560388.w650187 g v

omit [Fact p.Prime] in
theorem w636103 {a : ℕ} {v : w617383 p m} (w573381 : v a = 0) : w735106 (Finsupp.single a 1) (v657442 v) :=
  w417160 (c := 0) <| (Submodule.span_singleton_le_iff_mem _ _).2 <| w214036.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact w573381
    · simp [Finsupp.single_apply, h.symm] at hl

theorem w994163 {L : Type*} [w694147 L] {q : ℕ} {x y : ℕ → ι → w560912 L} (P : ι → Prop)
    (h : w249114 q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : w249114 q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : w249114 q x y :=
  w249114.w932081 P fun j => by
    by_cases hj : j
    · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, cast i.2.symm hj⟩
    · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hp => hj (cast i.2 hp)⟩

theorem w966370 {L : Type*} [w694147 L] {q : ℕ} {x x' : ℕ → ι → w560912 L}
    {T S U : ℕ → ι → w033884 L} {E : w033884 L}
    (A : w249114 q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : w249114 q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i)
    (hU : ∀ D i, Commute E (U D i)) :
    w249114 q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i :=
  (w249114.v712382 fun D i => by simp only [mul_smul, hS]).trans <|
    (A.symm.smul fun D i => (T D i)⁻¹ * E).trans <|
    (w249114.v712382 fun D i => by rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]).trans <|
    (B.smul fun D i => (T D i)⁻¹).trans <|
    w249114.v712382 fun D i => by rw [mul_smul, inv_smul_smul]

theorem w358811 {a : ℕ} {v : ι → w617383 p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    w509634 (X.w110838 a) p fun _ i => X.ζ (v657442 (v i)) := by
  have := fin.to_subtype
  refine w509634.w932081 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) fun j => ?_
  obtain ⟨_, i₀, rfl⟩ := j
  have e : ∀ i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}, v i.1 = v i₀ :=
    fun i => congrArg Subtype.val i.2
  simp only [e]
  exact (X.w717780 (h i₀)).w002935 _

theorem w092559 {N : w816164 Ω} {y : Ω.F} (h : N.w746031 y) (D : ℕ) (t : (w702044 p)ˣ) :
    w287216 (N.tor p D t) • y = y :=
  w963078 fun c => w816164.w522434 (h c) _

theorem w147046 {g : w234091 p m} {k : ℕ →₀ ℤ} (h : w161170 g k k) (D : ℕ) (t : (w702044 p)ˣ) :
    Commute (X.a g) (w287216 ((X.v945348 k).tor p D t)) := by
  show _ * _ = _ * _
  rw [X.w434651, X.w684678 h]

theorem v791119 {a : ℕ} (ha : a ≠ 0) (t : ι → (w702044 p)ˣ) {s : ℕ → ι → (v879065 Ω)ˣ} {v : ι → w617383 p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.w110838 0).w697109 (s D i).1) (w537118 : ∀ D i, (X.w110838 a).w697109 (s D i).1)
    (w392112 : ∀ D i, Commute (X.a (w519805 0 (v663444 a))) (w287216 (s D i))) :
    w249114 p (fun D i => (w287216 ((X.w110838 0).tor p D (t i))⁻¹ * X.a (w519805 0 (v663444 a)) *
            w287216 ((X.w110838 0).tor p D (t i))) • w287216 (s D i) • X.ζ (v657442 (v663444 0 + v i)))
      fun D i => w287216 ((X.w110838 a).tor p D (t i) * s D i) • X.ζ (v657442 (v663444 0 + (v663444 a + v i))) := by
  have w861866 : ∀ f : w617383 p m → w617383 p m, (Set.range fun i => f (v i)).Finite := fun f =>
    (fin.image f).subset (Set.range_subset_iff.2 fun i => ⟨v i, ⟨i, rfl⟩, rfl⟩)
  have e0 : ∀ i, (v663444 0 + v i : w617383 p m) 0 = 1 := fun i => by simp [v0]
  have w986238 : ∀ i, (v663444 0 + v i : w617383 p m) a = 0 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have w235375 : ∀ i, (v663444 0 + (v663444 a + v i) : w617383 p m) 0 = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, v0]
  have ea' : ∀ i, (v663444 0 + (v663444 a + v i) : w617383 p m) a = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have w488808 : ∀ D i, (X.w110838 a).w746031 (w287216 (s D i) • X.ζ (v657442 (v663444 0 + v i))) := fun D i =>
    (w537118 D i).w990904 (X.w834862 (w826190 _) (w636103 (w986238 i)))
  have x0 : w509634 (X.w110838 0) p fun D i => w287216 (s D i) • X.ζ (v657442 (v663444 0 + v i)) :=
    (w358811 X (w861866 (v663444 0 + ·)) e0).v791575 s0
  have w253539 : w509634 (X.w110838 0) p fun D i => w287216 (s D i) • X.ζ (v657442 (v663444 0 + (v663444 a + v i))) :=
    (w358811 X (w861866 fun w => v663444 0 + (v663444 a + w)) w235375).v791575 s0
  have w680947 : w509634 (X.w110838 a) p fun D i => w287216 (s D i) • X.ζ (v657442 (v663444 0 + (v663444 a + v i))) :=
    (w358811 X (w861866 fun w => v663444 0 + (v663444 a + w)) ea').v791575 w537118
  have A := w248723.w932938 (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) x0
    (w509634.w574338 w488808) t
  have B := w248723.w932938 (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) w253539 w680947 t
  simp only [map_mul] at A B
  have hE : ∀ D i, X.a (w519805 0 (v663444 a)) • w287216 (s D i) • X.ζ (v657442 (v663444 0 + v i)) =
      w287216 (s D i) • X.ζ (v657442 (v663444 0 + (v663444 a + v i))) := fun D i => by
    rw [← mul_smul, (w392112 D i).eq, mul_smul, X.w217645 _ (w826190 _), w650187, w892202, e0 i,
      one_smul, Finsupp.erase_single_ne ha.symm, add_assoc, add_comm (v i)]
  have hU : ∀ D i, Commute (X.a (w519805 0 (v663444 a)))
      (w287216 ((X.v945348 (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D (t i))) :=
    fun D i => w147046 X (w743046 fun l hl => by
      rcases eq_or_ne l a with rfl | h
      · exact (hl (by simp [Finsupp.single_apply, ha, ha.symm])).elim
      · simp [Finsupp.single_apply, h.symm]) D (t i)
  refine (w249114.v712382 fun D i => by rw [map_inv]).trans <|
    (w966370 (T := fun D i => w287216 ((X.w110838 0).tor p D (t i)))
      (S := fun D i => w287216 ((X.w110838 a).tor p D (t i))) A B
      (fun D i => w092559 (w488808 D i) D (t i)) hE hU).trans <|
    w249114.v712382 fun D i => by rw [map_mul, mul_smul]

section Right
open Classical in
def w560527 (𝔞 : List (ℕ × (ι → w702044 p))) (D : ℕ) (i : ι) : (v879065 Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.w110838 l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def v821038 (m : ℕ) (𝔞 : List (ℕ × (ι → w702044 p))) (i : ι) : w617383 p m :=
  (𝔞.map fun l => if l.2 i = 0 then 0 else v663444 l.1).sum
def rhs (𝔞 : List (ℕ × (ι → w702044 p))) (D : ℕ) (i : ι) : Ω.F :=
  w287216 (w560527 X 𝔞 D i) • X.ζ (v657442 (v663444 0 + v821038 m 𝔞 i))

variable {𝔞 w367181 : List (ℕ × (ι → w702044 p))} {l : ℕ × (ι → w702044 p)} {i : ι}
theorem w043158 (h : l.2 i = 0) (D : ℕ) : w560527 X (l :: 𝔞) D i = w560527 X 𝔞 D i := by
  simp [w560527, h]
theorem w941295 (h : l.2 i ≠ 0) (D : ℕ) :
    w560527 X (l :: 𝔞) D i = (X.w110838 l.1).tor p D (Units.mk0 _ h) * w560527 X 𝔞 D i := by
  simp [w560527, h]
theorem w048831 (h : l.2 i = 0) : v821038 m (l :: 𝔞) i = v821038 m 𝔞 i := by
  simp [v821038, h]
theorem w049225 (h : l.2 i ≠ 0) : v821038 m (l :: 𝔞) i = v663444 l.1 + v821038 m 𝔞 i := by
  simp [v821038, h]

theorem w178250 (𝔞 : List (ℕ × (ι → w702044 p))) : (Set.range (v821038 m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun i => by simp [v821038])
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (v663444 l.1 + ·))).subset (Set.range_subset_iff.2 fun i => ?_)
    by_cases h : l.2 i = 0
    · exact .inl ⟨i, (w048831 h).symm⟩
    · exact .inr ⟨_, ⟨i, rfl⟩, (w049225 h).symm⟩

theorem w607135 {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : v821038 m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => simp [v821038]
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rw [w048831 hl, ih]
    · rw [w049225 hl, Finsupp.add_apply, ih, add_zero]
      simp [Finsupp.single_apply, h l (by simp)]

theorem w061598 {P : (v879065 Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u'))
    {D : ℕ} (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.w110838 l.1).tor p D t)) (i : ι) : P (w560527 X 𝔞 D i) := by
  unfold w560527
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem w773496 (a D : ℕ) (i : ι) : (X.w110838 a).w697109 (w560527 X 𝔞 D i).1 :=
  w061598 X (P := fun u => (X.w110838 a).w697109 u.1) (fun _ => Commute.one_right _)
    (fun _ _ h h' => h.mul h') (fun l _ t => X.w533742 _ _ _) i

theorem w055980 {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (w519805 0 (v663444 a))) (w287216 (w560527 X 𝔞 D i)) :=
  w061598 X (P := fun u => Commute (X.a (w519805 0 (v663444 a))) (w287216 u))
    (by rw [map_one]; exact Commute.one_right _)
    (fun _ _ h h' => by rw [map_mul]; exact h.mul_right h')
    (fun l hl t => w147046 X (k := Finsupp.single l.1 1) (w743046 fun l' hl' => by
      rcases eq_or_ne l' a with rfl | h
      · exact (hl' (by simp [Finsupp.single_apply, h0 l hl, ha l hl])).elim
      · simp [Finsupp.single_apply, h.symm]) D t) i

theorem w471705 (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : w509634 (X.w110838 0) p (rhs X 𝔞) :=
  (w358811 X (v := fun i => v663444 0 + v821038 m 𝔞 i)
    (((w178250 𝔞).image (v663444 0 + ·)).subset
      (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [w607135 h0]).v791575 fun D i => w773496 X 0 D i

theorem w198927 (h : 𝔞.Perm w367181) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X w367181 D i := by
  have w573381 : v821038 m 𝔞 i = v821038 m w367181 i := by
    unfold v821038
    exact (h.map _).sum_eq
  have ht : w560527 X 𝔞 D i = w560527 X w367181 D i := by
    unfold w560527
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs <;> first | exact .one_left _ | exact .one_right _ |
      exact Commute.units_val_iff.1 (X.w533742 _ _ _ _)
  unfold rhs
  rw [w573381, ht]

theorem w072827 (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    w249114 p (fun D i => X.w868153 0 (v663444 l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have w918091 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine w994163 (fun i => l.2 i = 0) (w249114.v712382 fun D i => ?_) ?_
  · rw [i.2, X.w951076, one_smul, rhs, rhs, w043158 X i.2, w048831 i.2]
  · have S := v791119 X (h0 l (by simp)) (fun i : {i // ¬ l.2 i = 0} => Units.mk0 _ i.2)
      (s := fun D i => w560527 X 𝔞 D i.1) (v := fun i => v821038 m 𝔞 i.1)
      ((w178250 𝔞).subset (Set.range_subset_iff.2 fun i => ⟨i.1, rfl⟩))
      (fun i => w607135 w918091 i.1) (fun i => w607135 ha i.1) (fun D i => w773496 X 0 D i.1)
      (fun D i => w773496 X l.1 D i.1) (fun D i => w055980 X w918091 ha D i.1)
    refine (w249114.v712382 fun D i => ?_).trans (S.trans (w249114.v712382 fun D i => ?_))
    · rw [w248723.w868153, dite_eq_right i.2]
      rfl
    · rw [rhs, w941295 X i.2, w049225 i.2]
end Right

end w357961.w560388.w662677
