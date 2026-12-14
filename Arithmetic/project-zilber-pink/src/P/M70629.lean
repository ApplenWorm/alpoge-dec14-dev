import P.M37310
import P.M78877
import P.M06210
import P.M00373
import P.M41695

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w397618.w534253 MvPolynomial Set w399838.K
open scoped Classical
def w744794 (F : ℕ → ℕ) : Prop := w133799 fun T m R => ∀ (E : Set T.G) x, m.v542217 w340002 x → 1 ∈ E → (∀ g ∈ E, g⁻¹ ∈ E ∧ w413139 m R m g) →
  m.Γ ≤ .closure (E ∩ m.Γ) → ∀ j ≤ R, ∀ f ∈ T.v062926 m.Γ, T.v593690 j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → ∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0
theorem w744794.mono : J.v858877 w744794 := fun _ _ l h T m R a E x b c d e j u f v t z =>
  h T m R a E x b c d e j u f v t fun w s => z w (s.trans (l R))
namespace w778720
theorem v576431 {G α : Type} [Group G] {E : Set G} (w419095 : ∀ g ∈ E, g⁻¹ ∈ E) (φ : G → α) (h : ∀ a b s, φ a = φ b → φ (a * s) = φ (b * s))
    (Z : Finset α) (z : ∀ g ∈ Subgroup.closure E, φ g ∈ Z) {g} (u : g ∈ Subgroup.closure E) :
    ∃ t : List G, t.length ≤ Z.card ∧ (∀ s ∈ t, s ∈ E) ∧ φ g = φ t.prod := by
  obtain ⟨i, l, e⟩ := w006465 (f := fun i => {a ∈ (Z : Set α) | ¬ ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ a = φ t.prod}) (c := Z.card)
    (fun i a u => ⟨u.1, fun ⟨t, p, q⟩ => u.2 ⟨t, p.trans i.le_succ, q⟩⟩) (Z.finite_toSet.subset (sep_subset _ _))
    ((ncard_le_ncard (sep_subset _ _) Z.finite_toSet).trans (ncard_coe_finset Z).le)
  have k : ∀ a ∈ Subgroup.closure E, ∀ s ∈ E, (∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ a = φ t.prod) →
      ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ (a * s) = φ t.prod := fun a m s n ⟨t, p, q, r⟩ => by_contra fun o =>
    (e ⟨z _ (mul_mem m (Subgroup.subset_closure n)), o⟩).2 ⟨t ++ [s], by simpa using p, List.forall_mem_append.2 ⟨q, by simpa using n⟩,
      by simpa using h _ _ s r⟩
  refine Exists.imp (fun t => And.imp_left (le_trans · l)) ?_
  induction u using Subgroup.closure_induction_right with
  | one => exact ⟨[], i.zero_le, by simp, rfl⟩
  | mul_right a m s n p => exact k a m s n p
  | mul_inv_cancel a m s n p => exact k a m _ (w419095 s n) p
variable {T : w534253} (m : T.w558391) {E : Set T.G} {g : T.G} {R : ℕ}
theorem w750584 (x : T.X) (P : MvPolynomial m.κ w340002) : aeval (w594299 m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ P).symm
theorem w542231 (P : MvPolynomial m.κ w340002) : aeval m.z P ∈ T.v062926 m.Γ := (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval w340002 m.z).ge ⟨P, rfl⟩)
theorem w784564 {f} (h : f ∈ T.v062926 m.Γ) : ∃ P : MvPolynomial m.κ w340002, aeval m.z P = f :=
  (Algebra.adjoin_range_eq_range_aeval w340002 m.z).le ((m.full f).1 h)
theorem w557567 (h : g ∈ m.Γ) (x : T.X) : w594299 m (g • x) = w594299 m x := funext fun i =>
  (congrArg (T.ev (g • x)) (m.w053239 i g h)).symm.trans (T.w231077 g _ x)
theorem w193368 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [w001073, inv_inv]
theorem v784864 (x : T.X) (f : T.R) : IsAlgebraic (Algebra.adjoin w340002 (range (w594299 m x))) (T.ev x f) :=
  ((m.w159352 f).map_of_comp_eq (T := Algebra.adjoin w340002 (range (w594299 m x))) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict
    (Algebra.adjoin w340002 (range (w594299 m x))) fun a => m.w349825 (S := (Algebra.adjoin w340002 (range (w594299 m x))).toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Algebra.adjoin w340002 _ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
      (fun i => Algebra.subset_adjoin (R := w340002) ⟨i, rfl⟩) a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic
variable (E) in
def w230289 (w y : m.κ → ℂ) : Prop := ∃ g ∈ E, ∃ a : T.X, w = w594299 m a ∧ y = w594299 m (g • a)
theorem w960701 (o : 1 ∈ E) (a : T.X) : w230289 m E (w594299 m a) (w594299 m a) := ⟨1, o, a, rfl, by rw [one_smul]⟩
theorem w255345 (o : 1 ∈ E) : w129986 w340002 (w230289 m E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact w960701 m o _
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact w671337 fun i => (T.w231077 g (m.z i) a).subst (v784864 m (g • a) _)
  · rintro w _ ⟨g, -, a, rfl, -⟩ s z
    obtain ⟨c, u, n⟩ := ((m.w715738 _).1 ⟨a, rfl⟩).1
    obtain ⟨b, rfl⟩ := (m.w715738 w).2 ⟨⟨c, u, fun i t e => n i t ((aeval_X _ i).symm.trans (s _ ((aeval_X _ i).trans e)))⟩, fun P e => z P (by
      rintro _ ⟨-, -, b, rfl, -⟩
      rw [w750584, e, map_zero])⟩
    exact w960701 m o b
  rintro S _ _ h c u ⟨g, e, a, rfl, rfl⟩ z
  obtain ⟨ι, _, γ, ⟨i, q⟩, fx⟩ := m.norm (.X - .C (T.ρ g⁻¹ (aeval m.z h)))
  choose Q hQ using fun n => w784564 m (fx n)
  have k : (∏ i, (Polynomial.X - Polynomial.C (T.ρ g⁻¹ (aeval m.z h))).map (T.ρ (γ i) : T.R →+* T.R)).map (T.ev a : T.R →+* ℂ) =
      Polynomial.X ^ Fintype.card ι := Polynomial.ext fun n => by
    have ce : ∀ w : m.κ → ℂ, aeval w (if n = Fintype.card ι then 1 else 0 : MvPolynomial m.κ w340002) = (Polynomial.X ^ Fintype.card ι).coeff n :=
      fun w => by rw [Polynomial.coeff_X_pow]; split_ifs; exacts [map_one _, map_zero _]
    have := c.2 (Q n - if n = Fintype.card ι then 1 else 0) fun w t => by
      obtain ⟨-, -, b, rfl, -⟩ := u w t
      have v : ∀ i, T.ev b (T.ρ (γ i) (T.ρ g⁻¹ (aeval m.z h))) = 0 := fun i => by
        rw [w001073, w193368, ← w750584]
        exact z _ t _ ⟨g, e, _, (w557567 m (inv_mem (γ i).2) b).symm, rfl⟩
      rw [map_sub, ce, w750584, hQ, sub_eq_zero]
      refine (Polynomial.coeff_map (T.ev b : T.R →+* ℂ) n).symm.trans (congrArg (Polynomial.coeff · n) ?_)
      rw [Polynomial.map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i _ => by simpa using v i
    rw [map_sub, ce, w750584, hQ, sub_eq_zero] at this
    exact (Polynomial.coeff_map _ n).trans this
  replace k := congrArg (Polynomial.eval (T.ev a (T.ρ g⁻¹ (aeval m.z h)))) k
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [q]; simp), Polynomial.eval_pow,
    Polynomial.eval_X, w193368, ← w750584] at k
  exact by_contra fun n => pow_ne_zero _ n k.symm
theorem v791119 (b : 0 < R) (c : Fintype.card m.κ ≤ R) (w419095 : ∀ g ∈ E, g⁻¹ ∈ E) (l : m.Γ ≤ .closure (E ∩ m.Γ)) (s : w413139 m R m g) {a a' : T.X}
    (e : w594299 m a = w594299 m a') : ∃ t : List T.G, t.length ≤ R ^ R ∧ (∀ s ∈ t, s ∈ E) ∧ w594299 m (g • a') = w594299 m (g • t.prod • a) := by
  obtain ⟨γ, u, rfl⟩ := m.sep _ m.op.1 le_rfl a a' fun f h => by
    obtain ⟨P, rfl⟩ := w784564 m h
    exact (w750584 m a' P).symm.trans (e ▸ w750584 m a P)
  choose Q w087246 w105579 w358612 w862949 using s
  obtain ⟨t, t1, t2, w823203⟩ := v576431 (E := E ∩ m.Γ) (fun g h => ⟨w419095 g h.1, inv_mem h.2⟩) (fun γ j => T.ρ γ⁻¹ (T.ρ g⁻¹ (m.z j)))
    (fun a b s h => funext fun j => by rw [mul_inv_rev, mul_inv_rev, w735624 s⁻¹, w735624 s⁻¹]; exact congrArg _ (congrFun h j))
    (Fintype.piFinset fun j => (Q j).roots.toFinset) (fun γ h => Fintype.mem_piFinset.2 fun j => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (w087246 j).ne_zero).2 (by
        have : (Q j).map (T.ρ γ⁻¹ : T.R →+* T.R) = Q j := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (by
          obtain ⟨P, -, p⟩ := w358612 j i
          rw [p]
          exact w542231 m P _ (inv_mem ((Subgroup.closure_le _).2 inter_subset_right h)))
        rw [← this]
        exact (Polynomial.eval_map ..).trans ((Polynomial.eval₂_hom _ _).trans (by rw [w862949, map_zero]))))) (l u)
  refine ⟨t, t1.trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ R fun j _ => (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (w105579 j))).trans (Nat.pow_le_pow_right b c))), fun s h => (t2 s h).1, funext fun j => ?_⟩
  have := congrArg (T.ev a) (congrFun w823203 j)
  rwa [w193368, w193368, w193368, w193368] at this
theorem v113546 (w001567 : w660895) (w296653 : w879633) {F : ℕ → ℕ} (G : w265480 F) (w779923 : w447751 F) : w744794 (w733626 (v023688 (w733626 F))) := by
  intro T m R a E x r o s l j w915629 f fx dg z g u
  have : Countable w340002 := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ w340002) => mem_algebraicClosure_iff.1 a).to_subtype
  have b := a.1
  have w840385 := J.v124077 G R
  have G' := J.w603612 (J.w308532 G)
  obtain ⟨P, rfl⟩ := w784564 m fx
  rw [v169275.w195925 m j P dg] at z ⊢
  have n1 : w219439 (w601798 G' b) (F R) 1 := ⟨(J.w671028 G R).trans (J.w218692 (J.w308532 G) R)⟩
  have w570428 : w219439 (w601798 G' b) ((A 70)^[F R + 1] (F R + 1)) 3 := ⟨(((J.w308532 G).mono.le_iterate_of_le (fun R => w349825 G (by decide) R) _ _).trans
    (J.w844177 (J.w308532 G) (J.v124077 (J.w308532 G) _) _)).trans ((G'.mono (o097893 (w601798 G' b) _ 2)).trans ((w601798 G' b).v639272 2).ge)⟩
  refine (w750584 m _ _).symm.trans ((w345994 w001567 w296653 (w255345 m o) (B := fun ρ => {w | ∃ t : List T.G, t.length ≤ ρ * (R ^ R + 1) ∧ (∀ s ∈ t, s ∈ E) ∧
    w = w594299 m (t.prod • x)}) (O := {w594299 m (g • x)}) ?_ ?_ ⟨_, [], Nat.zero_le _, by simp, rfl⟩ (R := F R + 1) (b.trans (by omega))
    (a.2.1.trans_lt (by omega)) (K.P.w377051 (R := F R) ?_ (Nat.le_succ _)) le_rfl rfl).2 _
      ((homogeneousComponent_isHomogeneous j P).totalDegree_le.trans (by omega)) ?_)
  · rintro ρ _ ⟨t, t1, t2, rfl⟩
    refine ⟨w960701 m o _, ⟨fun i => ⟨_, mem_algebraicClosure_iff.2 ((w193368 _ x _).subst (w558391.w873009 r _))⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, h, a', e, rfl⟩
    obtain ⟨t', p1, p2, w042049⟩ := v791119 m (K.P.v224196 b) a.2.1 (fun g h => (s g h).1) l (s g h).2 e
    refine ⟨g :: (t' ++ t), by rw [List.length_cons, List.length_append, add_one_mul]; omega,
      List.forall_mem_cons.2 ⟨h, List.forall_mem_append.2 ⟨p2, t2⟩⟩, by rw [w042049, List.prod_cons, List.prod_append, mul_smul, mul_smul]⟩
  · rintro Y st ρ _ ⟨t, -, t2, rfl⟩ y _ rfl
    have : ∀ g ∈ Subgroup.closure E, w594299 m (g • t.prod • x) ∈ Y := fun g u => by
      induction u using Subgroup.closure_induction_left with
      | one => rwa [one_smul]
      | mul_left g h g' _ p => exact st _ p _ ⟨g, h, _, rfl, by rw [mul_smul]⟩
      | inv_mul_cancel g h g' _ p => exact st _ p _ ⟨_, (s g h).1, _, rfl, by rw [mul_smul]⟩
    simpa [mul_smul] using this _ (mul_mem u (inv_mem (list_prod_mem fun s h => Subgroup.subset_closure (t2 s h))))
  · rintro _ ⟨_, _⟩ _ p e ⟨g, h, y, rfl, rfl⟩
    obtain ⟨y', rfl⟩ := w779923 T m R a m.κ _ a.2.1 (s g h).2 _ _ _ p e ⟨y, Prod.ext rfl (funext fun i => w193368 g y _)⟩
    exact ⟨g, h, y', rfl, funext fun i => w193368 g y' _⟩
  rintro _ ⟨t, t1, t2, rfl⟩
  exact (w750584 m _ _).trans (z t (t1.trans (o097893 (w601798 G' b) _ 99)) t2)

end w778720
end w399838.M
