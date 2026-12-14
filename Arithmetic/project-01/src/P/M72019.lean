import P.M45741
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D w955610.w803503 Set
variable {N : ℕ} {ι Ω : Type} [Field Ω] [Algebra w687479 Ω] {E : IntermediateField ℚ w687479}
def w409063 (E : IntermediateField ℚ w687479) (g : Ω ≃+* Ω) : Prop := ∀ c ∈ E, g (algebraMap w687479 Ω c) = algebraMap w687479 Ω c
theorem w588463.v905798 {P : w287700 N} {k : ℕ} {ξ η : Fin N → Ω} (hP : ∀ a b, P a b → ∀ l, a l ∈ E ∧ b l ∈ E) {g : Ω ≃+* Ω} (hg : w409063 E g)
    (h : w588463 P k ξ η) : w588463 P k (g ∘ ξ) (g ∘ η) := by
  obtain ⟨g₀, e⟩ : ∃ g₀ : w687479 →+* w687479, ∀ c, algebraMap w687479 Ω (g₀ c) = g.symm (algebraMap w687479 Ω c) := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w687479 Ω).injective
    haveI : IsScalarTower ℚ w687479 Ω := .of_algebraMap_eq' (RingHom.ext_rat _ _)
    let g' : Ω ≃ₐ[ℚ] Ω := { g.symm with commutes' := fun q => by simp }
    exact ⟨g'.restrictNormal w687479, g'.restrictNormal_commutes w687479⟩
  have ev : ∀ {ι : Type} (z : ι → Ω) (q : MvPolynomial ι w687479), aeval (g ∘ z) q = g (aeval z (map g₀ q)) := fun z q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q a b => simp [a, b]
    | mul_X p i a => simp [a]
  have i : ∀ x : Fin N → Ω, v658437 x → v658437 (g ∘ x) := fun x h => algebraicIndependent_iff.2 fun q hq =>
    map_injective g₀ g₀.injective ((algebraicIndependent_iff.1 h _ (by simpa [ev] using hq)).trans (map_zero _).symm)
  refine ⟨i _ h.1, i _ h.2.1, fun q hq => ?_⟩
  rw [← Sum.comp_elim, ev, h.2.2 _ ⟨(Finset.sup_mono (support_map_subset _ _)).trans hq.1, fun a b p => ?_⟩, map_zero]
  have : g₀ ∘ Sum.elim a b = Sum.elim a b := funext fun s => (algebraMap w687479 Ω).injective
    ((e _).trans (g.symm_apply_eq.2 (hg _ (by rcases s with l | l; exacts [(hP a b p l).1, (hP a b p l).2])).symm))
  rw [← this, eval_map, ← eval₂_comp, hq.2 a b p, map_zero]
theorem w483594 (fix : w719271) [IsAlgClosed Ω] {x : ι → Ω} {s : Ω} (al : IsAlgebraic (IntermediateField.adjoin w687479 (range x)) s)
    (h : ∀ g : Ω ≃+* Ω, w409063 E g → g ∘ x = x → g s = s) : s ∈ IntermediateField.adjoin w687479 (range x) := by
  haveI := charZero_of_injective_algebraMap (algebraMap w687479 (IntermediateField.adjoin w687479 (range x))).injective
  obtain ⟨u, hu⟩ := fix _ Ω _ al fun τ => h τ.toRingEquiv (fun c _ => τ.commutes (algebraMap w687479 _ c))
    (funext fun l => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (mem_range_self l)⟩)
  exact hu ▸ u.2
theorem w333789 [Fintype ι] (z : ι → Ω) {p : MvPolynomial ι w687479} {D : ℕ} (h : p.totalDegree ≤ D) :
    w357067 w687479 z D (aeval z p) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine O.valuation.map_sum_le fun m hm => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (b := max 1 (w874281 O z)) (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i))
      (Finset.mem_univ i))) _))).trans ?_
  rw [one_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hm).trans h)
theorem v054334 (int : w299484) (fix : w719271) (w566004 : w164138) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (w260135 N)) (E : IntermediateField ℚ w687479)
    (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (ξ w009972 : Fin N → Ω) (C : Finset (Fin N → Ω)) (l : Fin N), 2 ≤ T →
    w943908 S T → w035300 S N → v658437 ξ → w009972 ∈ C → C.card ≤ T → (∀ η ∈ C, v658437 η ∧ w662836 S (Sum.elim ξ η)) →
    (∀ g : Ω ≃+* Ω, w409063 E g → g ∘ w009972 ∈ C → ∀ η ∈ C, g ∘ η ∈ C) → ∃ A B : w047994 N, w878349 E A ∧ w878349 E B ∧ B ≠ 0 ∧
      A.totalDegree ≤ T ^ c ∧ B.totalDegree ≤ T ^ c ∧ ∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A := by
  classical
  obtain ⟨c, int⟩ := int (Fin 4 × Fin N) (Fin N)
  refine ⟨c + 2, fun T S E Ω _ _ _ ξ w009972 C l h d w573381 i m cd hC st => ?_⟩
  obtain ⟨i0, w012489⟩ := hC _ m
  have eq : ∀ g : Ω ≃+* Ω, w409063 E g → g ∘ w009972 ∈ C → g (∑ η ∈ C, (w009972 l - η l)) = ∑ η ∈ C, (g (w009972 l) - η l) := fun g a b => by
    have j : Function.Injective fun η : Fin N → Ω => g ∘ η := g.injective.comp_left
    have := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (st g a b)) (Finset.card_image_of_injective C j).ge
    conv_rhs => rw [← this, Finset.sum_image j.injOn]
    simp
  have fx : ∀ g : Ω ≃+* Ω, w409063 E g → g ∘ w009972 = w009972 → g (∑ η ∈ C, (w009972 l - η l)) = ∑ η ∈ C, (w009972 l - η l) := fun g a b => by
    rw [eq g a (b.symm ▸ m), show g (w009972 l) = w009972 l from congrFun b l]
  have : ∀ η ∈ C, ∃ r : w047994 N, r.totalDegree ≤ T ^ c ∧ aeval w009972 r ≠ 0 ∧ w357067 w687479 w009972 (T ^ c) (aeval w009972 r * (w009972 l - η l)) := by
    intro η hη
    have o : w662836 (w005260 S) (w574720 ξ w009972 ξ η) := w778274.2 ⟨w012489, w012489, (hC η hη).2⟩
    have j := w456381 i i0 i (hC η hη).1
    obtain ⟨r, r1, r2, w080042, -⟩ := int T _ Ω _ (Prod.mk 1) 1 h (w219026 d) (w919165 w573381 j o)
      (fun s => w571802.1 (w069020 w573381 j o 1 ⟨s, rfl⟩)) (by simp) (by simp)
    exact ⟨r, r1, r2, fun O hO => by rw [mul_sub]; exact O.valuation.map_sub_le (w080042 (1, l) O hO) (w080042 (3, l) O hO)⟩
  choose! r r1 r2 w080042 using this
  have al : ∀ η ∈ C, IsIntegral (IntermediateField.adjoin w687479 (range w009972)) (η l) := fun η hη =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (w571802.1 (((w573381.eq i (hC η hη).1 (hC η hη).2).trans
      (w573381.eq i i0 w012489).symm).le (w509514 _ ⟨l, rfl⟩)))).isIntegral
  have dp : ∀ s ⊆ C, (∏ η ∈ s, r η).totalDegree ≤ T ^ (c + 1) := fun s hs => (w668019 s fun η hη => r1 η (hs hη)).trans
    (w019502 h ((Finset.card_le_card hs).trans (cd.trans (pow_one T).ge)) le_rfl (by omega))
  obtain ⟨A, a1, a2⟩ := w003350 i0 (e := T ^ (c + 1) + T ^ c) (mul_mem (w407519 (fun l =>
    IntermediateField.subset_adjoin _ _ (mem_range_self l)) (∏ η ∈ C, r η)) (w483594 fix
      (IsIntegral.sum _ fun η hη => (al _ m).sub (al η hη)).isAlgebraic fx)) fun O hO => by
    rw [Finset.mul_sum]
    refine O.valuation.map_sum_le fun η hη => ?_
    rw [← Finset.prod_erase_mul C r hη, map_mul (aeval w009972), mul_assoc, map_mul, pow_add]
    exact mul_le_mul' (w333789 w009972 (dp _ (C.erase_subset η)) O hO) (w080042 η hη O hO)
  obtain ⟨A', B', w747348, w583709, w462446, w810668, w623347, w355749⟩ := w566004 N E Ω w009972 _ A _ (T ^ (c + 2)) i0
    (Finset.prod_ne_zero_iff.2 fun η hη => w550146 (r2 η hη)) (a1.trans (w571527 h le_rfl le_rfl (by omega)))
    ((dp C subset_rfl).trans (w181628 h (by omega))) a2.symm fun g a b => fx g a (funext b)
  refine ⟨A', B', w747348, w583709, w462446, w810668, w623347, fun η₁ hη => ?_⟩
  have z : ∀ x : Fin N → Ω, v658437 x → w001567 w687479 x = ⊥ := fun x k => (RingHom.injective_iff_ker_eq_bot _).1 k
  obtain ⟨τ, rfl⟩ := v905798 ((z _ i0).trans (z _ (hC _ hη).1).symm)
  have := congrArg τ w355749
  rw [map_mul, show τ (∑ η ∈ C, (w009972 l - η l)) = _ from eq τ.toRingEquiv (fun c _ => τ.commutes c) hη] at this
  exact (congrArg (· * _) (v713420 τ.toAlgHom w009972 B')).trans (this.trans (v713420 τ.toAlgHom w009972 A').symm)
theorem v921748.v078602 {O : ValuationSubring Ω} {r : Ω → w687479} (P : v921748 O r) {J : Type} (s : Finset J) {u : Ω} {t : J → Ω} (h : u ∈ O)
    (k : ∀ j ∈ s, t j ∈ O) : r (∑ j ∈ s, (u - t j)) = ∑ j ∈ s, (r u - r (t j)) := by
  induction s using Finset.cons_induction with
  | empty => exact P.v665726
  | cons j s _ ih =>
    rw [Finset.forall_mem_cons] at k
    have := P.red.add _ (sub_mem h k.1) _ k.1
    rw [sub_add_cancel] at this
    rw [Finset.sum_cons, Finset.sum_cons, P.red.add _ (sub_mem h k.1) _ (sum_mem fun j m => sub_mem h (k.2 j m)), ih k.2,
      eq_sub_of_add_eq this.symm]
theorem fin (int : w397049) (hq : w686478) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : w693077 E p₀ D θ) (P T : ℕ) (I : Type) (cc : I → μ.X → w687479)
    (S : Set (w260135 N)) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (ξ w009972 : Fin N → Ω) (C : Finset (Fin N → Ω))
    (l : Fin N) (A B : w047994 N) (Dg : w287700 N) (H : ℝ), 2 ≤ T → w943908 S T → w035300 S N → v658437 ξ → w009972 ∈ C → C.card ≤ T → C.card ≤ P →
    C.card ≤ p₀ → C.card * (2 * H + 2) ≤ θ * P → w313887 (N := N) μ P cc → w878349 E A → w878349 E B → A.totalDegree ≤ T →
    (∀ a b, Dg a b → (∀ x, μ.τ x ∘ a = b) ∧ ∀ l, b l ∈ E) → w582796 ξ w009972 (T ^ c) Dg →
    (∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A) → (∀ η ∈ C, v658437 η ∧ w662836 S (Sum.elim ξ η) ∧
      w380327 ξ η T fun a b => eval b B ≠ 0 ∧ ((∃ b₀, Dg a b₀) → v679732 b ≤ H ∧
        ∀ i, μ.v641011 (cc i) (fun y => eval y A / eval y B) a b ≤ 1 / P ^ 7)) → A = 0 := by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + 2, fun E p₀ D θ μ P T I cc S Ω _ _ _ ξ w009972 C l A B Dg H h d w573381 i m c1 c2 w915672 w905775 w794211 w657810 w453553 dA dg g e hC =>
    by_contra fun n => ?_⟩
  have : ∀ η ∈ C, ∃ ρ : w047994 N, ρ.totalDegree ≤ T ^ c ∧ aeval ξ ρ ≠ 0 ∧ ∀ O r, v921748 O r → (∀ l, ξ l ∈ O) → eval (r ∘ ξ) ρ ≠ 0 →
      (∀ l, η l ∈ O) ∧ eval (r ∘ η) B ≠ 0 ∧ ((∃ b₀, Dg (r ∘ ξ) b₀) → v679732 (r ∘ η) ≤ H ∧
        ∀ i, μ.v641011 (cc i) (fun y => eval y A / eval y B) (r ∘ ξ) (r ∘ η) ≤ 1 / P ^ 7) := fun η hη => by
    obtain ⟨-, o, q, w087246, w105579, w358612⟩ := hC η hη
    obtain ⟨ρ, r1, r2, w080042⟩ := int T S Ω _ Sum.inl q h d (w573381.w109963 i o) (w330118 i (w072722 ξ η) (w573381 Ω ξ η i o)) w087246 w105579
    refine ⟨ρ, r1, r2, fun O r P a b => ?_⟩
    obtain ⟨w617143, w020316⟩ := w080042 O r P a b
    rw [Sum.comp_elim] at w020316
    exact ⟨fun l => w617143 (.inr l), w358612 _ _ (P.w178353 a fun l => w617143 (.inr l)) w020316⟩
  choose! ρ r1 r2 w080042 using this
  obtain ⟨a, b, p, j, k⟩ := g (rename Sum.inl (∏ η ∈ C, ρ η) * rename Sum.inr A) ((totalDegree_mul _ _).trans (w571527 h
    ((totalDegree_rename_le _ _).trans ((w668019 C r1).trans (w019502 h (c1.trans (pow_one T).ge) le_rfl le_rfl)))
    ((totalDegree_rename_le _ _).trans (dA.trans (pow_one T).ge)) (by omega))) (by
      rw [map_mul, aeval_rename, aeval_rename, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 r2) (mt (algebraicIndependent_iff.1 (hC _ m).1 A) n))
  obtain ⟨O, r, Q, z, e'⟩ := w389911 j
  obtain rfl : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  obtain rfl : r ∘ w009972 = b := congrArg (· ∘ Sum.inr) e'
  rw [map_mul, eval_rename, eval_rename, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at k
  have y := fun η hη => w080042 η hη O r Q (fun l => z (.inl l)) (k.1 η hη)
  have w603763 : ∀ η₁ ∈ C, eval (r ∘ η₁) A / eval (r ∘ η₁) B = ∑ η ∈ C, (r (η₁ l) - r (η l)) := fun η₁ hη => by
    rw [div_eq_iff (y _ hη).2.1, Q.ev (y _ hη).1, Q.ev (y _ hη).1, ← e _ hη, Q.red.mul _ (w713358 Q.w628036 (y _ hη).1 B) _
      (sum_mem fun η a => sub_mem ((y _ hη).1 l) ((y η a).1 l)), Q.v078602 C ((y _ hη).1 l) fun η a => (y η a).1 l, mul_comm]
  have hh : ∀ η ∈ C, v154339 (r (η l)) ≤ H := fun η a => ((hq.2.1 N _).2.1 l).trans ((y η a).2.2 ⟨_, p⟩).1
  obtain ⟨x, hx⟩ := w794211 _ C (fun _ y => eval y A / eval y B) _ _ (fun η => r ∘ η) c2 (dg _ _ p).1 fun η a =>
    ⟨div_mem (w019401 w657810 (dg _ _ p).2) (w019401 w453553 (dg _ _ p).2), div_ne_zero k.2 (y _ m).2.1,
      ((congrArg v154339 (w603763 _ m)).trans_le (hq.2.2 _ C _ _ H (hh _ m) hh)).trans w905775, ((y η a).2.2 ⟨_, p⟩).2⟩
  obtain ⟨η, a, b⟩ := (μ.w173738 x).finset_image_add_of_nonempty
    (fun η => eval (r ∘ η) A / eval (r ∘ η) B - eval (r ∘ w009972) A / eval (r ∘ w009972) B) ⟨_, m⟩
  refine (b.trans_lt (hx η a)).ne ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl w603763]
  simp [← Finset.mul_sum, μ.int x _ (Finset.card_pos.2 ⟨_, m⟩) w915672]
theorem w004781 {f : ℕ → E291425.v838904 w687479 N} {L W i t : ℕ} {U : ℝ} (s : w224615 f L W U) (hi : i ≤ L)
    (w628036 : ∀ j < L, ∀ l, w878349 E ((f j).F l)) {ψ} {B : w047994 N} (h : w043594 E (W ^ t) ψ B) {b : Fin N → w687479} (o : v364617 f 0 i b)
    (n : eval (w059429 f 0 b i) B ≠ 0) : ∃ B', w043594 E (W ^ (t + 3 * i + 1)) (fun y => ψ (w059429 f 0 y i)) B' ∧ B' ≠ 0 := by
  obtain ⟨A, a1, a2, a3, w560602, w531508⟩ := h
  obtain ⟨p, p1, p2, w042049⟩ := w742253 (v858917 f 0 i) A a3
  obtain ⟨q, w087246, w105579, w358612⟩ := w742253 (v858917 f 0 i) B w560602
  have v : ∀ j < i, ∀ l, w878349 E ((f (0 + j)).F l) := fun j _ => w628036 _ (by omega)
  have d : ∀ p : w047994 N, p.totalDegree ≤ W ^ t * (v858917 f 0 i).d → (p * w614456 f 0 i).totalDegree ≤ W ^ (t + 3 * i + 1) := fun p k =>
    (totalDegree_mul _ _).trans (w571527 s.two (k.trans (w019502 s.two le_rfl (s.w624794 (by omega)).2 le_rfl))
      (s.w968514 (by omega)) (by omega))
  refine ⟨q * w614456 f 0 i, ⟨p * w614456 f 0 i, (w984274 E _).mul_mem (p2 E a1 (w891836 v)) (w869829 v),
    (w984274 E _).mul_mem (w105579 E a2 (w891836 v)) (w869829 v), d p p1, d q w087246, fun y k => ?_⟩,
    mul_ne_zero (w550146 ((w358612 _ b o.v858917.1).trans_ne (mul_ne_zero (pow_ne_zero _ o.v858917.1) (o.v858917.2 ▸ n)))) (w550146 (w864893.1 o))⟩
  rw [map_mul, mul_ne_zero_iff] at k
  have o := (w864893.2 k.2).v858917
  have e1 : eval y p = _ * eval _ A := w042049 _ y o.1
  have e2 : eval y q = _ * eval _ B := w358612 _ y o.1
  rw [map_mul, map_mul, mul_div_mul_right _ _ k.2, e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ o.1), o.2]
  exact w531508 _ (o.2 ▸ right_ne_zero_of_mul (e2 ▸ k.1))

end w901613.K
