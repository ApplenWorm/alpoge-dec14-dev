import P.M72022
import P.M90835
import P.M33594
set_option autoImplicit false

namespace w740347.w230289
open MvPolynomial Filter w955610 E291425 Matrix
noncomputable section
variable {σ : w816080} {T ι : Type}

def w656176 (x : σ.I → T → w687479) (t : T) : σ.Q := ((fun i => x i t : σ.I → w687479) : σ.Q)
def w733127 (S : (T → σ.Q) → Prop) : Prop := ∃ c : σ.I → (T → w687479) → Prop, ∀ x, S (w656176 x) ↔ ∀ᶠ i in σ.U, c i (x i)
def w862040 (σ : w816080) (T : Type) : Subalgebra σ.Q ((T → σ.Q) → σ.Q) where
  carrier := {f | ∃ g : σ.I → (T → w687479) → w687479, ∀ x, f (w656176 x) = ((fun i => g i (x i) : σ.I → w687479) : σ.Q)}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g * g', fun x => (congrArg₂ (· * ·) (a x) (b x)).trans (Germ.coe_mul _ _).symm⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun x => (congrArg₂ (· + ·) (a x) (b x)).trans (Germ.coe_add _ _).symm⟩
  algebraMap_mem' c := ⟨fun i _ => σ.rep c i, fun _ => (σ.w940832 c).symm⟩
theorem w811529 (t : T) : (fun x => x t) ∈ w862040 σ T := ⟨fun _ u => u t, fun _ => rfl⟩
variable {y : (T → σ.Q) → ι → σ.Q} {S S' : (T → σ.Q) → Prop}
theorem w142876 (h : ∀ j, (fun x => y x j) ∈ w862040 σ T) (G : MvPolynomial ι σ.Q) : (fun x => aeval (y x) G) ∈ w862040 σ T :=
  (congrArg (· ∈ w862040 σ T) (funext fun x => w011106 (Pi.evalAlgHom σ.Q (fun _ => σ.Q) x) (fun j x => y x j) G)).mp
    (eval₂_mem (fun _ _ => (w862040 σ T).algebraMap_mem _) h)
theorem w101467 [Fintype ι] [DecidableEq ι] {A : (T → σ.Q) → Matrix ι ι σ.Q} (h : ∀ l k, (fun x => A x l k) ∈ w862040 σ T) :
    (fun x => (A x).det) ∈ w862040 σ T :=
  (congrArg (· ∈ w862040 σ T) (funext fun x => ((Pi.evalAlgHom σ.Q (fun _ => σ.Q) x).comp (w862040 σ T).val).map_det _)).mp
    (of fun l k => (⟨_, h l k⟩ : w862040 σ T)).det.2
theorem w430571 [Finite ι] (h : ∀ j, (fun x => y x j) ∈ w862040 σ T) (R : σ.I → (ι → w687479) → Prop) :
    w733127 fun x => ∀ᶠ i in σ.U, R i fun j => σ.rep (y x j) i := by
  choose g e using h
  exact ⟨fun i u => R i fun j => g j i u, fun x => eventually_congr ((eventually_all.2 fun j => σ.w041691 (e j x)).mono fun i q =>
    by rw [funext q])⟩
theorem w012518 {f : (T → σ.Q) → σ.Q} (h : f ∈ w862040 σ T) : w733127 fun x => f x = 0 :=
  h.elim fun g e => ⟨fun i u => g i u = 0, fun x => (e x).congr_left.trans Germ.coe_eq⟩
theorem w733127.v560486 (h : w733127 S) : w733127 fun x => ¬ S x := h.elim fun c e => ⟨fun i u => ¬ c i u, fun x =>
  (not_congr (e x)).trans Ultrafilter.eventually_not.symm⟩
theorem w733127.v873474 (h : w733127 S) (h' : w733127 S') : w733127 fun x => S x ∧ S' x := h.elim fun c e => h'.elim fun c' e' =>
  ⟨fun i u => c i u ∧ c' i u, fun x => (and_congr (e x) (e' x)).trans eventually_and.symm⟩
theorem w733127.all [Finite ι] {S : ι → (T → σ.Q) → Prop} (h : ∀ j, w733127 (S j)) : w733127 fun x => ∀ j, S j x := by
  choose c e using h
  exact ⟨fun i u => ∀ j, c j i u, fun x => (forall_congr' fun j => e j x).trans eventually_all.symm⟩
theorem w629840 (D : v930451 σ) {y : (T → σ.Q) → Fin (D.M + 1) → σ.Q} (h : ∀ j, (fun x => y x j) ∈ w862040 σ T) : w733127 fun x => y x ∈ D.P := by
  obtain ⟨s, e⟩ := IsNoetherian.noetherian D.I
  refine (congrArg w733127 (funext fun x => propext (and_congr funext_iff.not (and_congr_left' ?_)))).mpr
    ((w733127.all fun j => w012518 (h j)).v560486.v873474 ((w733127.all fun g : s => w012518 (w142876 h g.1)).v873474
      ((w733127.all fun j => w430571 h fun _ u => ∃ q : ℚ, u j = q).v873474 (w430571 h fun i u => ∃ (m n : ℕ) (c : w687479), m < n ∧
        (v987712 (D.f i))^[n] u = c • (v987712 (D.f i))^[m] u))))
  rw [← e, Submodule.span_le, Subtype.forall]
  rfl
theorem w350603 (sat : w404137) {N : Type} [Countable N] [Nonempty N] {S : N → (T → σ.Q) → Prop} (h : ∀ n, w733127 (S n))
    (f : ∀ s : Finset N, ∃ x, ∀ n ∈ s, S n x) : ∃ x, ∀ n, S n x := by
  classical
  obtain ⟨ε, u⟩ := exists_surjective_nat N
  choose c e using h
  obtain ⟨t, q⟩ := sat σ _ (fun n => c (ε n)) fun n => by
    obtain ⟨x, q⟩ := f ((Finset.Iic n).image ε)
    rw [show x = w656176 fun i t => σ.rep (x t) i from funext fun t => (σ.w940832 _).symm] at q
    exact ((eventually_all_finset _).2 fun m l => (e _ _).1 (q _ (Finset.mem_image_of_mem ε l))).mono fun i a =>
      ⟨_, fun m l => a m (Finset.mem_Iic.2 l)⟩
  exact ⟨w656176 t, u.forall.2 fun n => (e _ _).2 (q n)⟩
theorem w565763 [Fintype ι] {v : ι → σ.Q} (z : ∀ i, v i ≠ 0) (h : ∀ i j, σ.w868153 ![v i, v j] = 0) : σ.w868153 v = 0 := by
  classical
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact (congrArg _ (Subsingleton.elim _ _)).trans (σ.w130340 0)
  have : ∀ s : Finset ι, ∃ (κ : Type) (_ : Fintype κ) (b : κ → σ.Q), σ.w868153 b = 0 ∧ (∃ k, v o = b k) ∧ ∀ i ∈ s, ∃ k, v i = b k := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => v o, σ.w130340 _, ⟨(), rfl⟩, by simp⟩
    | insert a s _ ih =>
      obtain ⟨κ, _, b, w277002, ⟨k, e⟩, q⟩ := ih
      refine ⟨κ × Fin 2, inferInstance, (v o)⁻¹ • fun p => b p.1 * ![v a, v o] p.2, ?_, ⟨(k, 1), by simp [← e, z]⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨(k, 0), by simp [← e, z]⟩, fun i m => (q i m).elim fun l u => ⟨(l, 1), ?_⟩⟩⟩
      · rw [σ.w056427 _ (inv_ne_zero (z o)), σ.w048989 (fun c => z o (e.trans (congrFun c k))) (fun c => z a (congrFun c 0)), w277002, h, add_zero]
      · simp [← u, mul_comm (v i), z]
  obtain ⟨κ, _, b, w277002, -, q⟩ := this Finset.univ
  exact le_zero_iff.1 ((σ.w017567 (fun c => z o (congrFun c o)) fun i => q i (Finset.mem_univ i)).trans_eq w277002)
theorem w361913 {E Q : Type} [Field E] [Field Q] [Algebra E Q] [Countable E] {s : Set Q} (h : s.Countable) :
    Countable (IntermediateField.adjoin E s) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le E s).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 h.le_aleph0) le_rfl))
variable (w457624 : w296086) {D : w161820 σ} {K : IntermediateField D.E σ.Q} {x : Fin (D.M + 1) → σ.Q}
theorem w214124 : X 0 ∉ D.I := fun h => X_ne_zero _ (D.w619158.1 _ h (isHomogeneous_X _ _))
theorem v893965.v164908 (g : v893965 D.I K x) : x 0 ≠ 0 := fun e => w214124 (g _ ⟨X 0, map_X _ _⟩ 1 (isHomogeneous_X _ _) ((aeval_X _ _).trans e))
theorem v893965.smul (g : v893965 D.I K x) {c : σ.Q} (z : c ≠ 0) : v893965 D.I K (c • x) := fun G a e b q =>
  g G a e b ((mul_eq_zero.1 ((w387345 b c x).symm.trans q)).resolve_left (pow_ne_zero _ z))
include w457624
theorem w225675 (m : x ∈ D.P) (z : x 0 ≠ 0) : (x 0)⁻¹ • x ∈ D.P := (w457624 σ D.tov930451).1 x m _ (inv_ne_zero z)
  (((m.2.2.1 0).and (σ.w250863 (x 0))).mono fun _ ⟨⟨q, a⟩, b⟩ => ⟨q⁻¹, by rw [b, a, Rat.cast_inv]⟩)
theorem w067910 (sat : w404137) (K : IntermediateField D.E σ.Q) [Countable K] : ∃ z ∈ D.P, v893965 D.I K z ∧ z 0 = 1 := by
  have := D.prime
  have : Countable (w387038 D.M K) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let N := {p : w387038 D.M K × ℕ // (map (algebraMap K σ.Q) p.1).IsHomogeneous p.2 ∧ map (algebraMap K σ.Q) p.1 ∉ D.I}
  have o : N := ⟨(X 0, 1), (isHomogeneous_X _ _).map _, by rw [map_X]; exact w214124⟩
  have := Nonempty.intro o
  obtain ⟨x, q⟩ := w350603 sat (S := fun (p : N) x => x ∈ D.P ∧ ¬ aeval x (map (algebraMap K σ.Q) p.1.1) = 0)
    (fun p => (w629840 D.tov930451 w811529).v873474 (w012518 (w142876 w811529 _)).v560486) fun s => by
      obtain ⟨x, a, b⟩ := D.dense _ _ (IsHomogeneous.prod s _ _ fun p _ => p.2.1) fun c =>
        (Ideal.IsPrime.prod_mem_iff.1 c).elim fun p u => p.2.2 u.2
      rw [map_prod] at b
      exact ⟨x, fun p m => ⟨a, Finset.prod_ne_zero_iff.1 b p m⟩⟩
  have g : v893965 D.I K x := by
    rintro _ ⟨G, rfl⟩ e a b
    exact by_contra fun c => (q ⟨(G, e), a, c⟩).2 b
  exact ⟨_, w225675 w457624 (q o).1 g.v164908, g.smul (inv_ne_zero g.v164908), inv_mul_cancel₀ g.v164908⟩
theorem v113546 (sat : w404137) {W : Set σ.Q} (h : W.Countable) : ∃ (K : ℕ → IntermediateField D.E σ.Q) (z : ℕ → Fin (D.M + 1) → σ.Q),
    Monotone K ∧ W ⊆ K 0 ∧ ∀ n, w588642 D.I K 0 n (z n) ∧ z n ∈ D.P := by
  have : Countable D.E := w361913 (Set.countable_range _)
  choose g g1 g2 w731638 using fun s : {s : Set σ.Q // s.Countable} => @w067910 σ w457624 D sat (IntermediateField.adjoin D.E s.1) (w361913 s.2)
  let V : ℕ → {s : Set σ.Q // s.Countable} := Nat.rec ⟨W, h⟩ fun _ s => ⟨s.1 ∪ Set.range (g s), s.2.union (Set.countable_range _)⟩
  exact ⟨fun n => IntermediateField.adjoin D.E (V n).1, fun n => g (V n), monotone_nat_of_le_succ fun n =>
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left, IntermediateField.subset_adjoin _ _, fun n =>
      ⟨⟨g2 _, (g1 _).2.1, w731638 _, fun j => IntermediateField.subset_adjoin _ _ (.inr ⟨j, rfl⟩)⟩, g1 _⟩⟩
theorem v513559 {K : ℕ → IntermediateField D.E σ.Q} {n : ℕ} (h : w588642 D.I K 0 n x) (m : x ∈ D.P) :
    ∃ c : σ.Q, c ≠ 0 ∧ w588642 D.I K 0 n (c • v987712 D.F x) ∧ c • v987712 D.F x ∈ D.P := by
  have := D.prime
  obtain ⟨-, a, b⟩ := w457624 σ D.tov930451
  obtain ⟨t, G, b⟩ := b D.E D.w309973
  have f : ∀ K : IntermediateField D.E σ.Q, ∀ j, D.F j ∈ w201609 _ K := fun K j => w640019.2 fun α => K.algebraMap_mem ⟨_, D.w309973.1 j α⟩
  have g : v893965 D.I (K n) (v987712 D.F x) := fun H u e v w => v202846 D.dim (two_pos.trans_le D.two) D.maps
    (fun i => ⟨(b i).1, fun j => ((b i).2 j).1⟩) (h.1 _ (w953620 u (f _)) _ (v.aeval _ a) ((aeval_bind₁ _ _ _).trans w))
  obtain ⟨c, p⟩ := D.w006465 x m
  have c0 : c ≠ 0 := fun e => p.1 (by rw [e, zero_smul])
  have q := w225675 w457624 p (g.smul c0).v164908
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at q
  exact ⟨_, inv_ne_zero g.v164908, ⟨g.smul (inv_ne_zero g.v164908), q.2.1, inv_mul_cancel₀ g.v164908, fun j =>
    mul_mem (inv_mem (w611232 (f _ 0) h.2.2.2)) (w611232 (f _ j) h.2.2.2)⟩, q⟩
end
end w740347.w230289
