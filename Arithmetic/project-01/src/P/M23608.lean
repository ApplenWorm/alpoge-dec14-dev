import P.M93450
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D w955610.w803503 Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra w687479 Ω]
theorem w428924 (dom : w390190) [IsAlgClosed Ω] {f : ℕ → E291425.v838904 w687479 N} {j n : ℕ} {a : Fin N → Ω} (h : v364617 f j n a) :
    range a ⊆ v510590 (range (w059429 f j a n)) := by
  rintro _ ⟨l, rfl⟩; exact w571802.2 (h.v858917.2 ▸ dom N _ Ω a h.v858917.1 l)
theorem w214226 {ξ η w005195 η' : Fin N → Ω} (a : range ξ ⊆ v510590 (range w005195)) (b : range η ⊆ v510590 (range η')) :
    range (Sum.elim ξ η) ⊆ v510590 (range (Sum.elim w005195 η')) := by
  rw [Sum.elim_range, Sum.elim_range]
  exact union_subset (a.trans (w885135 subset_union_left)) (b.trans (w885135 subset_union_right))
theorem w298929 (fix : w719271) [IsAlgClosed Ω] (F : IntermediateField w687479 Ω) {g : E291425.v838904 w687479 N} {x y : Fin N → Ω}
    (H : ∀ y', y' ≠ y → w001567 w687479 (Sum.elim x y') = w001567 w687479 (Sum.elim x y) → v089970 g y' ≠ v089970 g y) (m1 : ∀ l, x l ∈ F)
    (w066881 : ∀ l, v089970 g y l ∈ F) {l} (al : IsAlgebraic F (y l)) : y l ∈ F := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap w687479 F).injective
  obtain ⟨u, hu⟩ := fix F Ω _ al fun τ => by_contra fun n => by
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[w687479] Ω, ∀ a, φ a = τ a := ⟨(τ.restrictScalars w687479).toAlgHom, fun _ => rfl⟩
    have e : ∀ a ∈ F, φ a = a := fun a ha => (hφ a).trans (τ.commutes ⟨a, ha⟩)
    refine H (φ ∘ y) (fun k => n ((hφ _).symm.trans (congrFun k l))) ?_ (funext fun s => .trans ?_ (e _ (w066881 s)))
    · rw [← w879837 φ (Sum.elim x y), Sum.comp_elim, show φ ∘ x = x from funext fun s => e _ (m1 s)]
    · simp only [v089970, den, ← w079632, v713420, map_div₀]
  exact hu ▸ u.2
theorem w018709 (deg : w969794) (dom : w390190) (fix : w719271) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (w260135 N)) (f f' : ℕ → E291425.v838904 w687479 N)
    (j a : ℕ) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), 2 ≤ T → w943908 S T → v364617 f j a ξ →
    v364617 f' j a η → Top S (Sum.elim (w059429 f j ξ a) (w059429 f' j η a)) → N < v857391 w687479 (Sum.elim (w059429 f j ξ a) (w059429 f' j η a)) →
    T ^ c < (v858917 f' j a).d → ∃ i < a, ∃ η' : Fin N → Ω, η' ≠ w059429 f' j η i ∧
      w001567 w687479 (Sum.elim (w059429 f j ξ i) η') = w001567 w687479 (Sum.elim (w059429 f j ξ i) (w059429 f' j η i)) ∧
      v089970 (f' (j + i)) η' = v089970 (f' (j + i)) (w059429 f' j η i) := (deg N).imp fun c deg T S f f' j a Ω _ _ _ ξ η h d o o' t r lt => by
  by_contra! H
  have w382937 : ∀ {x : Fin N → Ω} l, x l ∈ IntermediateField.adjoin w687479 (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inr ⟨l, rfl⟩)
  have w977778 : ∀ {x : Fin N → Ω} l, ξ l ∈ IntermediateField.adjoin w687479 (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inl ⟨l, rfl⟩)
  have step : ∀ i < a, ∀ l, w059429 f' j η i l ∈ IntermediateField.adjoin w687479 (range ξ ∪ range (w059429 f' j η (i + 1))) := by
    exact fun i hi l => w298929 fix _ (H i hi) (w161922 w977778 f j i) w382937 (IntermediateField.isAlgebraic_adjoin_iff.2
      (w571802.1 (w885135 subset_union_right (w571802.2 (dom N _ Ω _ (o' i hi) l)))))
  have all : ∀ t ≤ a, ∀ l, η l ∈ IntermediateField.adjoin w687479 (range ξ ∪ range (w059429 f' j η t)) := fun t => by
    induction t with
    | zero => exact fun _ => w382937
    | succ t ih => exact fun ht l => IntermediateField.adjoin_le_iff.2 (union_subset (range_subset_iff.2 w977778)
        (range_subset_iff.2 (step t ht))) (ih (by omega) l)
  refine lt.not_ge (deg T S _ Ω (w059429 f j ξ a) η (IntermediateField.adjoin w687479 (range ξ)) h d o'.v858917.1 (o'.v858917.2 ▸ t)
    (w161922 (fun l => IntermediateField.subset_adjoin _ _ (mem_range_self l)) f j a)
    (fun x hx => w571802.1 (w346901 (w428924 dom o) (w365601 hx))) ?_ ?_)
  · rw [o'.v858917.2, ← IntermediateField.adjoin_union]; exact all a le_rfl
  · rw [o'.v858917.2]
    by_contra! k
    refine r.not_ge ((w608003 (z' := w059429 f j ξ a) ?_).trans (by simpa using w072893 (w059429 f j ξ a)))
    rw [Sum.elim_range]
    exact union_subset (w509514 _) (range_subset_iff.2 fun l => w571802.2 (k l))
def rel (g : E291425.v838904 w687479 N) (l : Fin N) : MvPolynomial ((Fin N ⊕ Fin N) ⊕ Fin N) w687479 :=
  rename (Sum.inl ∘ Sum.inr) (w117276 g l.succ) * rename Sum.inr (w117276 g 0) -
    rename (Sum.inl ∘ Sum.inr) (w117276 g 0) * rename Sum.inr (w117276 g l.succ)
theorem w243459 {g : E291425.v838904 w687479 N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (a : den g (z ∘ Sum.inl ∘ Sum.inr) ≠ 0)
    (b : den g (z ∘ Sum.inr) ≠ 0) : (∀ l, aeval z (rel g l) = 0) ↔ v089970 g (z ∘ Sum.inl ∘ Sum.inr) = v089970 g (z ∘ Sum.inr) := by
  simp only [rel, map_sub, map_mul, aeval_rename, w079632, funext_iff, v089970, div_eq_div_iff a b, sub_eq_zero]
  exact forall_congr' fun l => Eq.congr_right (mul_comm _ _)
theorem w282340 {ι Ω' : Type} [Field Ω'] [Algebra w687479 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : w001567 w687479 z' ≤ w001567 w687479 z)
    (e : Fin N → ι) {g : E291425.v838904 w687479 N} (k : den g (z ∘ e) ≠ 0) : den g (z' ∘ e) ≠ 0 := by
  rw [den, ← w079632, ← aeval_rename] at k ⊢
  exact fun n => k (h n)
theorem w096719 {ι κ Ω' : Type} [Field Ω'] [Algebra w687479 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : w001567 w687479 z' ≤ w001567 w687479 z)
    (e : κ → ι) : w001567 w687479 (z' ∘ e) ≤ w001567 w687479 (z ∘ e) := fun q hq =>
  (aeval_rename e z q).symm.trans (h ((aeval_rename e z' q).trans hq))
theorem w532439 (dom : w390190) [IsAlgClosed Ω] {g : E291425.v838904 w687479 N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (b : den g (z ∘ Sum.inr) ≠ 0)
    (e : v089970 g (z ∘ Sum.inl ∘ Sum.inr) = v089970 g (z ∘ Sum.inr)) : range z ⊆ v510590 (range (z ∘ Sum.inl)) := by
  rintro _ ⟨i | l, rfl⟩
  · exact w509514 _ ⟨i, rfl⟩
  · exact w346901 (range_subset_iff.2 fun s => w365601 (e ▸ w161922 (a := z ∘ Sum.inl ∘ Sum.inr)
      (fun s => IntermediateField.subset_adjoin _ _ (mem_range_self (f := z ∘ Sum.inl) (.inr s))) (fun _ => g) 0 1 s)) (w571802.2 (dom N g Ω _ b l))
theorem v383015 (int : w397049) (dom : w390190) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (w260135 N)) (g : E291425.v838904 w687479 N) (Ω : Type)
    [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (ξ η η' : Fin N → Ω) (q : w260135 N), 2 ≤ T → w943908 S T →
    q.totalDegree + 2 * g.d ≤ T → Top S (Sum.elim ξ η) → den g η ≠ 0 → η' ≠ η →
    w001567 w687479 (Sum.elim ξ η') = w001567 w687479 (Sum.elim ξ η) → v089970 g η' = v089970 g η → aeval (Sum.elim ξ η) q ≠ 0 → ∃ ρ : w260135 N,
      ρ.totalDegree ≤ T ^ c ∧ aeval (Sum.elim ξ η) ρ ≠ 0 ∧ ∀ a b, w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b) →
        eval (Sum.elim a b) ρ ≠ 0 → den g b ≠ 0 → ∃ b', b' ≠ b ∧ w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b') ∧
          eval (Sum.elim a b') q ≠ 0 ∧ den g b' ≠ 0 ∧ v089970 g b = v089970 g b' :=
  (int ((Fin N ⊕ Fin N) ⊕ Fin N) (Fin N ⊕ Fin N)).imp fun c int T S g Ω _ _ _ ξ η η' q h d dq t y ne i e n => by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  have y' : den g η' ≠ 0 := w282340 i.le Sum.inr y
  have ev : ∀ (K : Type) [Field K] [Algebra w687479 K] (x y y' : Fin N → K), aeval (Sum.elim (Sum.elim x y) y')
      (rename (Sum.map Sum.inl id) q * rename Sum.inr (w117276 g 0) * (X (.inr l) - X (.inl (.inr l)))) =
        aeval (Sum.elim x y') q * den g y' * (y' l - y l) := fun K _ _ x y y' => by
    simp [aeval_rename, Sum.elim_comp_map, w079632, den]
  have w575353 := (w243459 (z := Sum.elim (Sum.elim ξ η) η') y y').2 e.symm
  obtain ⟨ρ, r1, r2, w080042⟩ := int T (rename Sum.inl '' S ∪ range (rel g)) Ω (Sum.elim (Sum.elim ξ η) η') Sum.inl _ h (by
      rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩)
      · exact (totalDegree_rename_le _ _).trans (d p hp)
      · exact (totalDegree_sub _ _).trans ((max_le (w081416 (w380279 _ _) (w380279 _ _) _ _)
          (w081416 (w380279 _ _) (w380279 _ _) _ _)).trans (by omega)))
    ⟨by rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩); exacts [(aeval_rename _ _ _).trans (t.1 p hp), w575353 s], fun Ω' _ _ _ z o k =>
      (w608003 (w532439 dom (w282340 k Sum.inr y') ((w243459 (w282340 k (Sum.inl ∘ Sum.inr) y) (w282340 k Sum.inr y')).1
        fun s => o _ (.inr ⟨s, rfl⟩)))).trans ((t.2 Ω' _ (fun p hp => (aeval_rename _ _ _).symm.trans
          (o _ (.inl ⟨p, hp, rfl⟩))) (w096719 k Sum.inl)).trans (w608003 ((range_comp_subset_range Sum.inl (Sum.elim (Sum.elim ξ η) η')).trans (w509514 _))))⟩
    (w532439 dom (z := Sum.elim (Sum.elim ξ η) η') y' e.symm) (le_trans ((totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ q) ((totalDegree_rename_le _ _).trans (w380279 g 0))))
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)))) (by have := g.d_pos; omega))
    ((ev Ω ξ η η').trans_ne (mul_ne_zero (mul_ne_zero (fun k => n (i.le k)) y') (sub_ne_zero.2 hl)))
  refine ⟨ρ, r1, r2, fun a b j k w271599 => ?_⟩
  obtain ⟨O, r, P, m, e'⟩ := w389911 j
  obtain ⟨w617143, w020316⟩ := w080042 O r P m (by rwa [← e'] at k)
  have w209388 := P.w001567 w617143
  have w986238 : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  rw [Sum.comp_elim, e'] at w020316 w209388
  have w574720 := (ev w687479 a b (r ∘ η')).symm.trans_ne w020316
  have w251368 := right_ne_zero_of_mul (left_ne_zero_of_mul w574720)
  exact ⟨r ∘ η', fun k => right_ne_zero_of_mul w574720 (by rw [k, sub_self]), i ▸ w986238 ▸ P.w178353 (fun s => m (.inl s)) fun s => w617143 (.inr s),
    left_ne_zero_of_mul (left_ne_zero_of_mul w574720), w251368, (w243459 (z := Sum.elim (Sum.elim a b) (r ∘ η')) w271599 w251368).1 fun s => w209388 (w575353 s)⟩

end w901613.K
