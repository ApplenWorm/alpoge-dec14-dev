import P.M36587
import P.M51527
import P.M53432

set_option autoImplicit false
noncomputable section
namespace w258468.w338631.w145145
open MvPolynomial hiding funext
open w056723.w437932 (w430761 w488775 w346320)
open w803620.w180686 hiding w373349 v668078 w542889
variable {k ι : Type} [Field k] [Fintype ι]
def w143419 (k ι σ κ : Type) [Field k] (D c : ℕ) : Prop := ∀ (Z : Set (ι → k)) (w : MvPolynomial (ι ⊕ σ) k) (f : κ → MvPolynomial (ι ⊕ σ) k),
  w873598 D Z → w.totalDegree ≤ D → (∀ j, (f j).totalDegree ≤ D) → w488775 c {z | ∃ x ∈ Z, ∃ s, eval (Sum.elim x s) w ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (f j)}
theorem w373349 {σ κ : Type} [Fintype σ] [Fintype κ] {D c : ℕ} (w791763 : w732326 k (D + 1) c) (l : Fintype.card ι + Fintype.card σ + Fintype.card κ + Fintype.card κ ≤ D + 1) : w143419 k ι σ κ D c := by
  intro Z w f w512847 hw hf
  have := w791763 ((ι ⊕ σ) ⊕ κ) κ ({A : MvPolynomial ι k // A.totalDegree ≤ D ∧ ∀ y ∈ Z, eval y A = 0} ⊕ κ) .inr
    (Sum.elim (fun A => rename (.inl ∘ .inl) A.1) fun j => X (.inr j) - rename .inl (f j)) (rename .inl w) (by simpa only [Fintype.card_sum] using l) (by
      rintro (A | j)
      · exact (totalDegree_rename_le _ _).trans (A.2.1.trans D.le_succ)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (Nat.le_add_left _ _))
          ((totalDegree_rename_le _ _).trans ((hf j).trans D.le_succ)))) ((totalDegree_rename_le _ _).trans (hw.trans D.le_succ))
  convert this using 1
  ext z
  constructor
  · rintro ⟨x, hx, s, h0, rfl⟩
    refine ⟨Sum.elim (Sum.elim x s) _, ⟨?_, (eval_rename _ _ _).trans_ne h0⟩, rfl⟩
    rintro (A | j)
    · exact (eval_rename _ _ _).trans (A.2.2 x hx)
    · simp [eval_rename]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨(v ∘ .inl) ∘ .inl, w512847 _ fun A a b => by simpa only [Sum.elim_inl, eval_rename, Function.comp_assoc] using h1 (.inl ⟨A, a, b⟩), (v ∘ .inl) ∘ .inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨(eval_rename _ _ _).symm.trans_ne h2, funext fun j => by simpa [eval_rename, sub_eq_zero] using h1 (.inr j)⟩

variable [DecidableEq ι] [IsAlgClosed k] [CharZero k]
theorem v668078 (u : Finset ι) (p : Set (ι → k) → Prop) (hp : ∀ Z W, W ⊆ Z → p Z → p W) {M e B : ℕ} (he : w143419 k ι (ι ⊕ ι) ι M e) (l : M ≤ e) (H : ∀ Z, w873598 e Z → p Z → w153461 u Z → w161820 B Z) (c : ℕ) :
    c * 2 ≤ M → ∀ Z R, w873598 M Z → p Z → R ≠ 0 → R.totalDegree < c → (∀ x ∈ Z, w603763 u x R = 0) → w161820 (2 ^ c * (B + e + 1)) Z := by
  induction c with
  | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    intro hM Z R w512847 w851574 w575353 hc hR
    have lb : B + e + 1 ≤ 2 ^ c * (B + e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [pow_succ', mul_assoc, two_mul]
    generalize 2 ^ c * (B + e + 1) = w971503 at ih lb ⊢
    have sub : ∀ S, S ≠ 0 → S.totalDegree < c → w161820 w971503 {x ∈ Z | w603763 u x S = 0} := fun S s0 hS => ih (by omega) _ S
      (fun x hx => ⟨w512847 x fun A a b => hx A (by omega) fun y hy => b y hy.1, w841166 u (fun y hy => hy.2) fun A a => hx A (by omega)⟩)
      (hp _ _ (fun _ => And.left) w851574) s0 hS fun _ => And.right
    by_cases un : IsUnit R
    · exact .v509967 fun x hx => (un.map (w603763 u x)).ne_zero (hR x hx)
    rcases irreducible_or_factor un with ir | ⟨a, b, ha, hb, rfl⟩
    · by_cases d0 : pderiv none R = 0
      · obtain ⟨q, rfl⟩ := v456095 d0
        exact (H Z (w512847.mono l) w851574 ⟨q, fun z => w575353 (by rw [z, map_zero]), hR⟩).mono (by omega)
      have d1 := w107538 none R
      have d2 := v585129 w575353 un
      have w130284 : w873598 e (w430761 {x ∈ Z | w603763 u x (pderiv none R) ≠ 0}) := by
        have := he Z _ (fun i => X (.inl i)) (w512847.mono (by omega)) ((v957260 _ (w792774 u (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun _ => (totalDegree_X _).le) fun _ => (totalDegree_X _).le) (pderiv none R)).trans (by omega)) fun _ => (totalDegree_X _).le.trans (by omega)
        simp only [ev, w611470, eval_X, Sum.elim_inl, Sum.elim_inr, exists_and_right, ← and_assoc, exists_eq_right', Ne, ← not_forall, ← w722131] at this
        exact fun x hx => this x fun A a b => hx A a fun y hy => hy A b
      have le : w430761 {x ∈ Z | w603763 u x (pderiv none R) ≠ 0} ⊆ Z := fun x hx => w512847 x fun A _ b => hx A fun y hy => b y hy.1
      have g : w161820 w971503 (w430761 {x ∈ Z | w603763 u x (pderiv none R) ≠ 0}) := by
        by_cases d : w153461 u {x ∈ Z | w603763 u x (pderiv none R) ≠ 0}
        · exact (H _ w130284 (hp _ _ le w851574) (d.imp fun q hq => ⟨hq.1, fun x hx => w841166 u hq.2 fun A _ => hx A⟩)).mono (by omega)
        · obtain ⟨⟨x, hx⟩, w399631⟩ := w403806 u ir.prime (fun x hx => ⟨hR x hx.1, hx.2⟩) d
          refine ⟨{_}, by rw [Set.encard_singleton]; exact Nat.one_le_cast.2 (by omega), Set.sUnion_singleton _, ?_⟩
          rintro _ rfl
          exact ⟨⟨⟨x, fun A a => a x hx⟩, fun A B h => (w399631 A B fun y hy => h y fun A a => a y hy).imp (fun a y hy => hy A a) fun a y hy => hy B a⟩,
            w130284.mono (by omega)⟩
      convert g.v005054 (sub _ d0 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (em' _).imp (fun h A a => a x ⟨hx, h⟩) fun h => ⟨hx, h⟩) (Set.union_subset le fun _ => And.left)
    · have a0 := left_ne_zero_of_mul w575353
      have w277002 := right_ne_zero_of_mul w575353
      have d1 := v585129 a0 ha
      have d2 := v585129 w277002 hb
      rw [totalDegree_mul_of_isDomain a0 w277002] at hc
      convert (sub a a0 (by omega)).v005054 (sub b w277002 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (mul_eq_zero.1 ((map_mul _ a b).symm.trans (hR x hx))).imp (And.intro hx) (And.intro hx))
        (Set.union_subset (fun _ => And.left) fun _ => And.left)

theorem w542889 {g₀ : ℕ → ℕ} (w791763 : ∀ σ, w732326 k σ (g₀ σ)) (T n : ℕ) : ∀ δ, 7 * Fintype.card ι + 2 ≤ δ → (w353116 g₀)^[n] δ ≤ T → ∀ Z : Set (ι → k), w873598 δ Z → {u | ¬ w153461 u Z}.ncard < n → w161820 (w236842 T n) Z := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro δ hδ hT Z w512847 hn
    have he : w143419 k ι (ι ⊕ ι) (Option (ι ⊕ ι)) δ (g₀ (δ + 1)) := w373349 (w791763 _) (by simp only [Fintype.card_sum, Fintype.card_option]; omega)
    have w864910 : w353116 g₀ δ ≤ T := (v467638 g₀ n _).trans hT
    have w234606 : δ + (g₀ (δ + 1) + 1) * 2 ≤ w353116 g₀ δ := Nat.le_add_left _ _
    have h2 : w143419 k ι (ι ⊕ ι) ι (δ + (g₀ (δ + 1) + 1) * 2) (w353116 g₀ δ) := fun Z w f a b d x hx =>
      w373349 (w791763 _) (by simp only [Fintype.card_sum]; omega) Z w f a b d x fun A q => hx A (q.trans (Nat.le_add_right _ _))
    have hB := fun u : Finset ι => v668078 u (fun Z : Set (ι → k) => ({v | ¬ w153461 v Z} \ {u}).ncard < n)
      (fun Z W l h => lt_of_le_of_lt (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun v (w573381 : ¬ w153461 v W) (d : w153461 v Z) =>
        w573381 (d.imp fun _ a => ⟨a.1, fun x hx => a.2 x (l hx)⟩))) h) h2 w234606
      (fun Z a b d => ih _ (by omega) hT Z a (lt_of_le_of_lt (Set.ncard_le_ncard (Set.subset_sdiff_singleton Set.Subset.rfl fun z => z d)) b)) (g₀ (δ + 1) + 1) (Nat.le_add_left _ _)
    by_cases d : w153461 ∅ Z
    · obtain ⟨c, c0, hc⟩ := d
      refine .v509967 fun x hx => c0 (Eq.trans ?_ (hc x hx))
      rw [w603763, aeval_rename]
      refine (aeval_X_left_apply c).symm.trans (congrArg (aeval · c) (funext ?_))
      rintro (j | j) <;> simp [gen]
    obtain ⟨u, hu, w382937⟩ := Set.exists_max_image {u | ¬ w153461 u Z} Finset.card (Set.toFinite _) ⟨∅, d⟩
    obtain ⟨R, w575353, hR⟩ := rel u fun i hi => by_contra fun a => Nat.not_succ_le_self _ ((Finset.card_insert_of_notMem hi).ge.trans (w382937 _ a))
    obtain ⟨z, hz⟩ : ∃ z, eval z R ≠ 0 := by_contra fun a => w575353 (MvPolynomial.funext fun z => (not_not.1 (not_exists.1 a z)).trans (map_zero _).symm)
    have := he Z 1 (gen u (fun i => X (.inl i)) fun j => X (.inr j)) w512847 (by simp) (fun o => (w792774 u _ _
      (fun _ => (totalDegree_X _).le) (fun _ => (totalDegree_X _).le) o).trans (by omega)) z
    simp only [w611470, eval_X, Sum.elim_inl, Sum.elim_inr] at this
    by_contra g
    refine hz (this (fun A a b => by_contra fun a0 => g ((hB u Z A (w512847.mono (by omega)) ?_ (fun z => a0 (by rw [z, map_zero])) (Nat.lt_succ_of_le a) fun x hx =>
      (w722131 u x A).2 fun s => b _ ⟨x, hx, s, by simp, rfl⟩).mono (w411932 (by omega) w864910 n))) R ?_)
    · exact (Set.ncard_sdiff_singleton_lt_of_mem hu).trans_le (Nat.le_of_lt_succ hn)
    · rintro _ ⟨x, hx, s, -, rfl⟩
      exact (w722131 u x R).1 (hR x hx) s

end w258468.w338631.w145145
namespace w258468.w338631
open MvPolynomial
theorem w435437 : w258468.w476712 := by
  rintro ⟨c, hc, w791763⟩
  refine ⟨_, w414135 hc, ?_⟩
  rintro σ k _ _ _ N l Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := w145145.w542889 (fun s => w791763 s k) _ (2 ^ σ + 1) (7 * σ + 2) (by rw [Fintype.card_fin]; omega) le_rfl Z
    (fun x hx => e.ge fun A hA => hx A ((hT A hA).trans (by omega)) fun y hy => e.le hy A hA) (Nat.lt_succ_of_le ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos l)))
  generalize w236842 _ _ = B at h1 h3 ⊢
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩
end w258468.w338631
