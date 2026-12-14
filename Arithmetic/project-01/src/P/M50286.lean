import P.M41489
import P.M88479
import P.M25469
import P.M90707
set_option autoImplicit false

namespace w858682.M.P
end w858682.M.P
namespace w438756.M.P
open w858682 w858682.M.P
variable [v139598]
open MvPolynomial IntermediateField w955610 E291425 w740347 w456828 w439130.V.w618655 w456828.B.Z w438756.M.K
open w456828.C (w676138)
attribute [local irreducible] w456828.w731930

theorem w715738 : w188430 := fun M κ δ σ Ω _ _ β w085426 I hI q S j m l w002935 => by
  classical
  obtain ⟨L, _, _, _, y, tb⟩ := v042171 Ω (Fin m × Fin κ)
  have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have inj : ∀ i : Fin m, Function.Injective fun p : Fin κ => (i, p) := fun i => Prod.mk_right_injective i
  have o : β (σ.h σ.μ) = 1 := (algebraMap Ω L).injective ((w085426 L).one.trans (map_one _).symm)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ j := l
  have km : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding σ.e
  have c := w002935.2.1
  simp only [Fintype.card_fin] at c
  have t1 : 4 * j + 4 ≤ T 11 j := w560616 2 0 (.add (.mul (j := 0) .v952775 (.v570375 (w433651 0 j))) .v952775)
  have t2 : T 5 j ≤ T 11 j := w459084 (by omega) le_rfl
  have w823203 : T 8 (T 11 j) ≤ T 25 j := w560616 9 11 (Le.T 8 (j := 0) (.v570375 le_rfl))
  let β' := algebraMap Ω L ∘ β
  obtain ⟨w, w579066, hw⟩ : ∃ w : Fin m → Fin (κ + 1) → L, (∀ i (p : Fin κ), w i p.succ = y (i, p)) ∧ ∀ i, eval (w i) (v504839 (β' ∘ σ.h)) = 0 := by
    choose θ hθ using fun i => v485831 (tb.1.comp _ (inj i)) (β ∘ σ.h) σ.deg σ.pos o
    exact ⟨fun i => Fin.cons (θ i) _, fun _ _ => rfl, fun i => (w297641 _ _).symm.trans (hθ i)⟩
  let Y := fun i => Sum.elim (β' ∘ S) fun p : Fin κ => w i p.succ
  have iY : ∀ i, AlgebraicIndependent ℚ (Y i) := fun i => by
    convert (w002935.1.sumElim_comp (tb.1.comp _ (inj i))).comp _ Sum.swap_leftInverse.injective using 1
    funext t; rcases t with t | p
    exacts [rfl, w579066 i p]
  have w665339 : ∀ i, B.w889322 (T 11 j) (Y i) (Sum.elim β' (w i)) := fun i => ⟨iY i, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, by
    rintro (t | p)
    · obtain ⟨H, a, b, c⟩ := w179757 (algebraMap Ω L) (w002935.2.2 t)
      exact w336717 (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
        ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ (by omega)
    · exact p.cases (v115716 (β := β') (S := S) ⟨w576049 _ w002935.1, w002935.2.1, fun l => w179757 _ (w002935.2.2 l)⟩ σ.h σ.deg (w085426 L).one (hw i) (by omega) (by omega))
        fun p => w979580 (w103022 (Y i) (.inr p)) (by omega)⟩
  have al : ∀ (E : IntermediateField Ω L) i a g, (∀ p, y (i, p) ∈ E) → w854558 g (Y i) a → IsAlgebraic E a := fun E i a g u h =>
    w053979 (iY i) h (by
      rintro (t | p)
      exacts [⟨algebraMap Ω E (β (S t)), rfl⟩, ⟨⟨_, u p⟩, (w579066 i p).symm⟩])
  let E := fun i => algebraicClosure (adjoin Ω (y '' {p | p.1 ≠ i})) L
  have cl : ∀ i, IsAlgClosed (E i) := fun i => (algebraicClosure.isAlgClosure _ L).isAlgClosed
  have G : ∀ i (P : w387038 κ (E i)), aeval (w i) P = 0 → v504839 ((algebraMap Ω (E i) ∘ β) ∘ σ.h) ∣ P := fun i =>
    gen (E i) L κ _ (w i) (w773095 (K := E i) _ ▸ (w085426 (E i)).w403806) (funext (w579066 i) ▸ w287967 tb.1 {p | p.1 ≠ i} (inj i) fun _ h => h rfl)
      ((w297641 _ _).trans (hw i))
  let a := fun i l => eval (w i) (v504839 (β' ∘ σ.a l))
  have a0 : ∀ i, a i (σ.e 0) ≠ 0 := fun i z => (w085426 (E i)).del (by
    rw [w681938.v251885, bind₁_X_right, w773095, w773095]
    exact G i _ ((w297641 _ _).trans z))
  let x := fun i l => a i l / a i (σ.e 0)
  have w379932 : ∀ i (p : Fin κ), x i (σ.e p.succ) = w i p.succ := fun i p => by
    obtain ⟨Q, e⟩ := (w085426 L).w074208 p
    have := congrArg (eval (w i)) e
    rw [map_sub, map_mul, map_mul, eval_X, w773095, w773095, w773095, hw, zero_mul, sub_eq_zero] at this
    exact (div_eq_iff (a0 i)).2 (this.trans (mul_comm _ _))
  have w986635 : ∀ i l, w854558 (T 25 j) (Y i) (x i l) := fun i l => w979580 (B.v784864 L _ _ _ _ _ _ (w665339 i) ⟨up (.inl ∘ σ.a l) .inr, up (.inl ∘ σ.a (σ.e 0)) .inr,
    w236634 (w579304 _ _ (by omega) (by omega)) t2, w236634 (w579304 _ _ (by omega) (by omega)) t2, (w471978 _ _ _).trans_ne (a0 i), by
      rw [w471978, w471978]; exact mul_div_cancel₀ _ (a0 i)⟩) w823203
  refine ⟨L, _, ‹_›, ‹_›, _, x, ⟨fun i => ⟨?_, _, div_self (a0 i)⟩, fun s => ?_⟩, fun i => div_self (a0 i), by simpa only [w379932, w579066] using tb,
    by simp only [w379932]; exact w986635, fun b z sp h => ?_⟩
  · rw [show x i = (a i (σ.e 0))⁻¹ • a i from funext fun l => div_eq_inv_mul _ _]
    refine v879065.w662836.smul hI.1 (fun P p => v879065.w083832 fun n => ?_) _
    obtain ⟨Q, e⟩ := (hI.2 _ n (homogeneousComponent_isHomogeneous n P)).1 (hI.1 P p n)
    have := congrArg (aeval (w i)) e
    simp only [aeval_bind₁, map_mul, w773095, w297641] at this
    exact this.trans (mul_eq_zero_of_left (hw i) _)
  · have := w749787.w855018 (tb.1.comp (fun p : s × Fin κ => (p.1.1, p.2)) (Subtype.val_injective.prodMap Function.injective_id))
    refine Eq.trans (le_antisymm (w749787.w345936 ?_) (w749787.w345936 ?_)) (this.trans (by simp))
    · rintro _ ⟨i, u, l, rfl⟩
      exact al _ i _ _ (fun p => subset_adjoin _ _ ⟨(⟨i, u⟩, p), rfl⟩) (w986635 i l)
    · rintro _ ⟨p, rfl⟩
      exact w749787.w885977 (subset_adjoin _ _ ⟨_, p.1.2, _, ((w379932 _ _).trans (w579066 _ _)).symm⟩)
  choose w' h1 h2 h3 using h
  simp only [w773095] at h1 h2 h3
  have k : ∀ s : Finset (Fin m), w440010 (Sum.elim β' fun p : Fin m × Fin (κ + 1) => if p.1 ∈ s then w p.1 p.2 else 0)
      (Sum.elim b fun p => if p.1 ∈ s then w' p.1 p.2 else 0) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine w972899 (v := β') (fun f e => sp f ((map_eq_zero (algebraMap Ω L)).1 ((w468006 _ _ _).trans e))) ?_
      rintro (t | p)
      exacts [⟨X t, 1, by simp, by simp, by simp⟩, ⟨0, 1, by simp, by simp, by simp⟩]
    | insert i s n ih =>
      obtain ⟨v, e⟩ : ∃ v : Fin m × Fin (κ + 1) → E i, ∀ p, (v p : L) = if p.1 ∈ s then w p.1 p.2 else 0 := ⟨fun p => ⟨if p.1 ∈ s then w p.1 p.2 else 0, by
        split_ifs with u
        exacts [mem_algebraicClosure_iff.2 (al _ p.1 _ _ (fun r => subset_adjoin _ _ ⟨(p.1, r), fun o : p.1 = i => n (o ▸ u), rfl⟩)
          ((w665339 p.1).2.2 (.inr p.2))), zero_mem _]⟩, fun _ => rfl⟩
      have e' : algebraMap (E i) L ∘ Sum.elim (algebraMap Ω (E i) ∘ β) v = Sum.elim β' fun p => if p.1 ∈ s then w p.1 p.2 else 0 :=
        funext (Sum.rec (fun _ => rfl) e)
      have := w411932 (v := Sum.elim (algebraMap Ω (E i) ∘ β) v) (fun f z => ih f (by rw [← e', ← w468006, z, map_zero])) (.inl ∘ σ.h) σ.deg
        (w085426 (E i)).one (G i) (h1 i)
      rw [e'] at this
      refine w972899 this ?_
      rintro (t | ⟨l, p⟩)
      · exact ⟨X (.inr (.inl t)), 1, by simp, by simp, by simp⟩
      rcases eq_or_ne l i with rfl | u
      exacts [⟨X (.inl p), 1, by simp, by simp, by simp⟩, ⟨X (.inr (.inr (l, p))), 1, by simp, by simp [u], by simp [u]⟩]
  have k := k Finset.univ
  simp only [Finset.mem_univ, if_true] at k
  refine w972899 k ?_
  rintro (t | ⟨i, l⟩)
  · exact ⟨X (.inl t), 1, by simp, by simp [β'], by simp⟩
  · refine ⟨up (.inl ∘ σ.a l) fun p => .inr (i, p), up (.inl ∘ σ.a (σ.e 0)) fun p => .inr (i, p), ?_⟩
    simp only [w471978]
    exact ⟨h2 i, mul_div_cancel₀ _ (a0 i), (h3 i l).symm⟩

end w438756.M.P
