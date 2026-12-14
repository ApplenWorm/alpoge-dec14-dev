import P.M15281
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
open Projectivization (mk)
theorem split {G : w704041 w687479 1} {d : ℕ} (h : G.IsHomogeneous (1 + d)) :
    ∃ t ≠ 0, ∃ G' : w704041 w687479 1, G'.IsHomogeneous d ∧ G = v957874 t * G' := by
  have e := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have l := aeval_natDegree_le G h.totalDegree_le ![Polynomial.X, 1] (n := 1) fun i => by fin_cases i <;> simp
  generalize aeval (![Polynomial.X, 1] : Fin 2 → Polynomial w687479) G = p at e l
  by_cases k : p.natDegree ≤ d
  · refine ⟨![-1, 0], by simp, _, p.isHomogeneous_homogenize, ?_⟩
    rw [← e, ← one_mul p, Polynomial.homogenize_mul _ _ (by simp) k, one_mul]; simp [v957874]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have q0 : q ≠ 0 := by rintro rfl; simp at k
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul' q0, Polynomial.natDegree_X_sub_C] at l
    refine ⟨![r, 1], by simp, _, q.isHomogeneous_homogenize, ?_⟩
    rw [← e, Polynomial.homogenize_mul _ _ (by simp) (by omega)]; simp [v957874]
theorem w283547 (d : ℕ) : ∀ {G : w704041 w687479 1}, G.IsHomogeneous d → G ≠ 0 → ∃ T : Finset w047994, (∀ a, a ∈ T ↔ eval a.rep G = 0) ∧
    T.card ≤ d ∧ (0 < d → T.Nonempty) ∧ ((∀ a ∈ T, ¬ w629898 G a.rep) → T.card = d) := by
  induction d with
  | zero =>
    intro G h n
    obtain ⟨c, rfl⟩ : ∃ c, G = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (h.totalDegree n)⟩
    exact ⟨∅, fun a => by simpa using n, le_rfl, fun h => h.false.elim, fun _ => rfl⟩
  | succ d ih =>
    intro G h n
    obtain ⟨t, t0, G', h', rfl⟩ := split (add_comm d 1 ▸ h)
    obtain ⟨T, a, b, -, c⟩ := ih h' (right_ne_zero_of_mul n)
    have e : ∀ x : w047994, eval x.rep (v957874 t) = 0 ↔ x = mk w687479 t t0 := fun x => by rw [w255639 t0 x.rep_nonzero, x.mk_rep]
    refine ⟨insert (mk w687479 t t0) T, fun x => by rw [Finset.mem_insert, map_mul, mul_eq_zero, a, e],
      (Finset.card_insert_le _ _).trans (by omega), fun _ => Finset.insert_nonempty _ _, fun k => ?_⟩
    rw [Finset.card_insert_of_notMem fun m => k _ (Finset.mem_insert_self _ _) (w339601.2 (.inr (.inr ⟨(e _).2 rfl, (a _).1 m⟩))),
      c fun x m y => k x (Finset.mem_insert_of_mem m) (w339601.2 (.inr (.inl y)))]
variable {e : ℕ} (Ψ : w901613.v838904 w687479 1 e)
def v182749 (a : w047994) : w047994 := mk w687479 _ (Ψ.w928304 a.rep_nonzero)
theorem w410870 (a : w047994) : ∃ c : w687479, c ≠ 0 ∧ (v182749 Ψ a).rep = c • Ψ.v089970 a.rep :=
  let ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep w687479 _ (Ψ.w928304 a.rep_nonzero)
  ⟨c, c.ne_zero, h.symm⟩
structure w433119 (g : w047994 → w047994) (e : ℕ) (w230289 : Finset w047994) (w664428 : w047994 → Finset w047994) : Prop where
  cr : w230289.card ≤ 2 * e
  mem : ∀ a b, a ∈ w664428 b ↔ g a = b
  le : ∀ b, (w664428 b).card ≤ e
  ne : ∀ b, (w664428 b).Nonempty
  eq : ∀ b ∉ w230289.image g, (w664428 b).card = e
theorem v532100 (e0 : 0 < e) : ∃ w230289 w664428, w433119 (v182749 Ψ) e w230289 w664428 ∧ ∀ (G : w704041 w687479 1) d, G.IsHomogeneous d → ∀ a,
    (w629898 G (v182749 Ψ a).rep → w629898 (bind₁ Ψ.F G) a.rep) ∧ (a ∉ w230289 → w629898 (bind₁ Ψ.F G) a.rep → w629898 G (v182749 Ψ a).rep) := by
  obtain ⟨w230289, c1, c2, -⟩ := w283547 _ (toD Ψ e0).w854214 (toD Ψ e0).w258796
  have k : ∀ (G : w704041 w687479 1) d, G.IsHomogeneous d → ∀ a,
      (w629898 G (v182749 Ψ a).rep → w629898 (bind₁ Ψ.F G) a.rep) ∧ (a ∉ w230289 → w629898 (bind₁ Ψ.F G) a.rep → w629898 G (v182749 Ψ a).rep) := by
    intro G d h a
    obtain ⟨c, c0, e⟩ := w410870 Ψ a
    have p : ∀ j, eval a.rep (pderiv j (bind₁ Ψ.F G)) =
        ∑ i, eval (Ψ.v089970 a.rep) (pderiv i G) * eval a.rep (pderiv j (Ψ.F i)) := fun j => by
      refine (congrArg _ ((toD Ψ e0).w434092 G j)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (· * _) (Ψ.w339930 _ _))
    rw [e, w287085 h c0]
    simp only [w629898, p, Ψ.w339930]
    refine ⟨fun x => ⟨x.1, fun j => by simp [x.2]⟩, fun n x => ⟨x.1, congrFun (eq_zero_of_vecMul_eq_zero
      (M := of fun i j => eval a.rep (pderiv j (Ψ.F i))) (fun z => n ((c1 a).2 (.trans ?_ z))) (funext x.2))⟩⟩
    exact RingHom.map_det _ _
  choose w664428 f1 f2 w207706 w816711 using fun b : w047994 => w283547 _ ((w591182 b.rep).aeval _ Ψ.hom) (Ψ.w346953 e0 fun z =>
    w077056 (u := 0) b.rep_nonzero (by simp [z, w629898]))
  have m : ∀ a b, a ∈ w664428 b ↔ v182749 Ψ a = b := fun a b => (f1 b a).trans (by
    rw [show eval a.rep (aeval Ψ.F (v957874 b.rep)) = _ from Ψ.w339930 _ _, w255639 b.rep_nonzero (Ψ.w928304 a.rep_nonzero), b.mk_rep]; rfl)
  exact ⟨w230289, w664428, ⟨c2.trans (by simp [toD]), m, fun b => (f2 b).trans_eq (mul_one e), fun b => w207706 b (by omega),
    fun b n => (w816711 b fun a x y => w077056 b.rep_nonzero ((k _ _ (w591182 _) a).2
      (fun z => n (Finset.mem_image.2 ⟨a, z, (m a b).1 x⟩)) y)).trans (mul_one e)⟩, k⟩
theorem w433119.w226739 {g e w230289 w664428} (h : w433119 g e w230289 w664428) (T : Finset w047994) : ∃ T' : Finset w047994, e * T'.card ≤ T.card + e * (2 * e) ∧
    ∀ b, (∀ a, g a = b → a ∈ T) → b ∈ T' := by
  refine ⟨(T.image g).filter (fun b => b ∉ w230289.image g ∧ w664428 b ⊆ T) ∪ w230289.image g, (Nat.mul_le_mul_left _
    (Finset.card_union_le _ _)).trans ((mul_add _ _ _).trans_le (add_le_add ?_
      (Nat.mul_le_mul_left _ (Finset.card_image_le.trans h.cr)))), fun b k => ?_⟩
  · refine le_trans ?_ (Finset.card_le_card (s := ((T.image g).filter fun b => b ∉ w230289.image g ∧ w664428 b ⊆ T).biUnion w664428)
      (Finset.biUnion_subset.2 fun b m => (Finset.mem_filter.1 m).2.2))
    rw [Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 fun x y z => n (((h.mem _ _).1 y).symm.trans ((h.mem _ _).1 z)),
      Finset.sum_const_nat fun b m => h.eq b (Finset.mem_filter.1 m).2.1, mul_comm]
  · obtain ⟨a, m⟩ := h.ne b
    rw [h.mem] at m
    exact Finset.mem_union.2 (or_iff_not_imp_right.2 fun n => Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a, k a m, m⟩, n, fun x y => k x ((h.mem _ _).1 y)⟩)

end w901613.w546555.U
