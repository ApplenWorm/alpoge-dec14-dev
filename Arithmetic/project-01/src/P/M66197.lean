module

public import P.M89947

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066
open Flat (w844658)

theorem w584296 {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → v297605) (z : Fin 2 → M) :
    (w930260.v791575 M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem w163720 {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → v297605) (z) : (w930260.v791575 M y).v764731 z = 0 := by
  simp [w930260.v764731, w930260.v791575]

theorem w974871 (a b : w930260) (z) : (a.mul b).v764731 z = a.v764731 (fun v => z (.inl v)) + b.v764731 fun v => z (.inr v) := by
  have : (a.mul b).v764731 z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.w579066 + b.w579066) :=
    congrArg (· + (a.w579066 + b.w579066)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [w930260.v764731]
  ring

theorem w713754 (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : v297605) :
    (w930260.v791575 M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (w930260.v791575 M ![p, q]).T ≠ 0 := fun h => by
    have := (w584296 _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [w930260.ex, ite_eq_right h0, w930260.w383758, w646768]

namespace w943200
variable {H : w501933} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def w427422 (J : Type) [Fintype J] (X : w943200 H K) : w943200 H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section w427422
variable {J J' : Type} [Fintype J] [Fintype J'] (X : w943200 H K)

omit [Fintype K] in
theorem w175812 (e : J → J') (he : Function.Injective e) : (w427422 J X).v949032 (w427422 J' X) := by
  classical
  exact .w237201 (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem w042894 : (w427422 (Option J) X).v949032 (X ⊞ w427422 J X) := by
  classical
  refine .w237201 (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem w532989 : (X ⊞ w427422 J X).v949032 (w427422 (Option J) X) := by
  classical
  refine .w237201 (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem w068177 [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (w427422 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : w930260 := (w930260.v791575 J ![0, !₂[0, h]]).mul (X.w895386 h s)
  let r : (∀ v, ((w427422 J X).w895386 h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (w651222.v750602 (x .o).2 (x .z).2 (x .t) fun l => x (.w759487 l))
  have key : ((w427422 J X).w895386 h s).w671985 b ∧ b.w671985 ((w427422 J X).w895386 h s) := by
    refine w151074 r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.w759487 l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.w759487 l))]
    · refine Eq.trans ?_ (congrArg (· * _) (w584296 _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨w651222.v750602 (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.w759487 l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := w651222.w739677 x
      rw [w286129, w974871]
      exact ((congrArg₂ (· + ·) (w163720 _ _) (w286129 X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.w222813 F hG) (key.2.w222813 F hG)).trans ?_
  rw [w930260.w354129, w713754, w325771 hh]
end w427422

theorem w531504 [Nonempty K] (P : w943200 H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.w263080 K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : w930260 := (P.w895386 h h).mul (w930260.v791575 K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.w263080 K).w895386 h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (w651222.v750602 (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.w759487 l)) ![(x .z).2, x .t]
  have key : ((P.w263080 K).w895386 h s).w671985 b := by
    refine w933345 r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.w759487 l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (w584296 _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := w651222.w739677 x
      rw [w286129, w974871]
      exact ((congrArg₂ (· + ·) (w286129 P h h a c.1.1 c.1.2 x) (w163720 _ _)).trans (add_zero _)).ge
  refine (key.w222813 F hG).trans_eq ?_
  rw [w930260.w354129, w713754, w489305 hs]

open Classical in
@[reducible] def v034729 (H : w501933) (K : Type) [Fintype K] : w943200 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem w820540 [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (v034729 H K).ex F h s G := by
  classical
  have key : (w930260.v791575 K ![0, !₂[0, s]]).w671985 ((v034729 H K).w895386 h s) := by
    refine w933345 (fun x : Fin 2 → K => w651222.v750602 (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (w584296 _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (w163720 _ _).trans_le (w486189 (v034729 H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.w222813 F hG)
  rw [w713754, w325771 hs]

open Classical in
@[reducible] def v749107 (H : w501933) (k₀ : K) (g : ℝ) : w943200 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem w288256 (k₀ : K) (g : ℝ) (hG : 0 < G) : (v749107 H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : w930260 := (w930260.v791575 (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, w930260.up, w930260.v791575]
  have hx : ((v749107 H k₀ g).w895386 h s).T (w651222.v750602 () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.w671985 ((v749107 H k₀ g).w895386 h s) ∧ ((v749107 H k₀ g).w895386 h s).w671985 b := by
    refine w151074 (fun _ => w651222.v750602 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := w651222.w739677 x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [w486189]
      simp [b, w930260.v764731, w930260.up, w930260.v791575]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.w222813 F hG) (key.1.w222813 F hG)).trans ?_
  rw [w930260.ex, ite_eq_right h0, w930260.w221883, w930260.w383758]
  simp

theorem w196612 (P : w943200 H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (w933345 (a := P.w895386 h s) (b := P.w895386 h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).w222813 F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.w759487 l) rfl]

end w943200
end w357961.v174784.w142066
