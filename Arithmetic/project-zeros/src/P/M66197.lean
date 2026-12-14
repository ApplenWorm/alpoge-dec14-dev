module

public import P.M89947

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066
open Flat (w844658)

theorem w584296 {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → v297605) (z : Fin 2 → M) :
    (w930260.v791575 M y).T z = if z 0 = z 1 then 1 else 0 := by
  simp only [w930260.v791575, Fin.forall_fin_two]; by_cases h : z 0 = z 1 <;> simp [h, eq_comm]

theorem w163720 {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → v297605) (z) :
    (w930260.v791575 M y).v764731 z = 0 := by
  simp [w930260.v764731, w930260.v791575]

theorem w713754 (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : v297605) :
    (w930260.v791575 M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 : (w930260.v791575 M ![p, q]).T (fun _ => m) = 1 := by simp [w930260.v791575]
  rw [w930260.w668142 F G fun h => by rw [h] at h1; exact zero_ne_one h1, w930260.w383758, w646768]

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
  refine v949032.w237201 (Prod.map e id) (Prod.map e id) (fun a b => funext fun k => funext fun x => ?_)
    fun _ => le_rfl
  by_cases h : a.1 = b.1 <;> simp [h, he.eq_iff]

omit [Fintype K] in
theorem w042894 : (w427422 (Option J) X).v949032 (X ⊞ w427422 J X) := by
  refine v949032.w237201 (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) (fun a b => ?_) fun ⟨j, _⟩ => ?_
  · obtain ⟨_ | i, a⟩ := a <;> obtain ⟨_ | j, b⟩ := b <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · cases j <;> exact le_rfl

omit [Fintype K] in
theorem w532989 : (X ⊞ w427422 J X).v949032 (w427422 (Option J) X) := by
  refine v949032.w237201 (Sum.elim (fun a => (none, a)) fun a => (some a.1, a.2))
    (Sum.elim (fun b => (none, b)) fun b => (some b.1, b.2)) (fun a b => ?_) fun a => ?_
  · rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩ <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · rcases a with a | a <;> exact le_rfl

theorem w068177 [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (w427422 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b := (w930260.v791575 J ![(0 : v297605), !₂[0, h]]).mul (X.w895386 h s)
  let r : (∀ v, ((w427422 J X).w895386 h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl i => ![(x w651222.o).1, (x w651222.z).1] i | .inr .o => (x w651222.o).2 | .inr .z => (x w651222.z).2
    | .inr .t => x w651222.t | .inr (.w759487 l) => x (w651222.w759487 l)
  have key := w151074 (a := (w427422 J X).w895386 h s) (b := b) r ?_ ?_ ?_ ?_ ?_
  · have hb : b.ex F G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
      rw [w930260.w354129, w713754, w325771 hh]
    exact hb ▸ le_antisymm (key.1.w222813 F hG) (key.2.w222813 F hG)
  · rintro (i | (_ | _ | _ | l)) x₁ x₂ hx
    · fin_cases i <;> [exact congrArg (·.1) (hx w651222.o rfl); exact congrArg (·.1) (hx w651222.z rfl)]
    exacts [congrArg (·.2) (hx w651222.o rfl), congrArg (·.2) (hx w651222.z rfl), hx _ rfl, hx _ rfl]
  · intro x₁ x₂ hr; funext v; cases v
    exacts [Prod.ext (congrFun hr (.inl (0 : Fin 2))) (congrFun hr (.inr .o)),
      Prod.ext (congrFun hr (.inl (1 : Fin 2))) (congrFun hr (.inr .z)), congrFun hr (.inr .t),
      congrFun hr (.inr (.w759487 _))]
  · intro x
    by_cases hx : (x w651222.o).1 = (x w651222.z).1 <;>
      simp [b, r, w930260.mul, w930260.v791575, Fin.forall_fin_two, hx, eq_comm]
  · intro x' _
    refine ⟨fun v => match v with
      | .o => (x' (.inl (0 : Fin 2)), x' (.inr .o)) | .z => (x' (.inl (1 : Fin 2)), x' (.inr .z))
      | .t => x' (.inr .t) | .w759487 l => x' (.inr (.w759487 l)), funext ?_⟩
    rintro (i | (_ | _ | _ | _)) <;> try fin_cases i
    all_goals rfl
  · intro x _
    simp only [w930260.v764731, b, w930260.mul]; erw [Fintype.sum_sum_type]; simp [w930260.v791575, r, w651222.sum_eq]
end w427422

theorem w531504 [Nonempty K] (P : w943200 H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.w263080 K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b := (P.w895386 h h).mul (w930260.v791575 K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.w263080 K).w895386 h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl .o => x w651222.o | .inl .z => (x w651222.z).1.1 | .inl .t => (x w651222.z).1.2
    | .inl (.w759487 l) => x (w651222.w759487 l) | .inr i => ![(x w651222.z).2, x w651222.t] i
  have hb : b.ex F G = P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
    rw [w930260.w354129, w713754, w489305 hs]
  refine hb ▸ (w933345 (a := (P.w263080 K).w895386 h s) (b := b) r ?_ (fun x => ?_)
    fun x _ => ?_).w222813 F hG
  · rintro ((_ | _ | _ | l) | i) x₁ x₂ hx
    pick_goal 5
    · fin_cases i <;> [exact congrArg (·.2) (hx w651222.z rfl); exact hx w651222.t rfl]
    exacts [hx w651222.o rfl, congrArg (·.1.1) (hx w651222.z rfl), congrArg (·.1.2) (hx w651222.z rfl),
      hx _ rfl]
  · by_cases hx : (x w651222.z).2 = x w651222.t <;>
      simp [b, r, w930260.mul, w930260.v791575, Fin.forall_fin_two, hx, eq_comm]
  · simp only [w930260.v764731, b, w930260.mul]; erw [Fintype.sum_sum_type]; simp [w930260.v791575, r, w651222.sum_eq]

open Classical in
@[reducible] def v034729 (H : w501933) (K : Type) [Fintype K] : w943200 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem w820540 [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (v034729 H K).ex F h s G := by
  classical
  have hT : ∀ x : Fin 2 → K, (w930260.v791575 K ![(0 : v297605), !₂[0, s]]).T x =
      (v034729 H K).T (x 0) () (x 1) H.blank := fun x => by
    rw [w584296]; by_cases hx : x 0 = x 1 <;> simp [hx]
  have := (w933345 (a := w930260.v791575 K ![(0 : v297605), !₂[0, s]]) (b := (v034729 H K).w895386 h s)
    (fun (x : Fin 2 → K) => w651222.v750602 (x 0) () (x 1) H.blank) ?_ hT fun x _ => ?_).w222813 F hG
  · rwa [w713754, w325771 hs] at this
  · rintro (_ | _ | _ | _) x₁ x₂ hx
    exacts [hx (0 : Fin 2) rfl, rfl, hx (1 : Fin 2) rfl, rfl]
  · rw [w163720]; exact (w486189 (K := K) (v034729 H K) h s _ _ _).ge

open Classical in
@[reducible] def v749107 (H : w501933) (k₀ : K) (g : ℝ) : w943200 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem w288256 (k₀ : K) (g : ℝ) (hG : 0 < G) : (v749107 H k₀ g).ex F h s G = Real.exp (g / G) := by
  let a := (w930260.v791575 (V := Empty) Unit Empty.elim).up g
  have h1 : (w930260.v791575 (V := Empty) Unit Empty.elim).T Empty.elim = 1 := by simp [w930260.v791575]
  have ha : a.ex F G = Real.exp (g / G) := by
    rw [w930260.w079485, w930260.w668142 F G fun h => by rw [h] at h1; exact zero_ne_one h1, w930260.w383758]
    simp
  have key : a.w671985 ((v749107 H k₀ g).w895386 h s) ∧ ((v749107 H k₀ g).w895386 h s).w671985 a := by
    refine w151074 (fun _ => w651222.v750602 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext (·.elim)) (fun x => by simp [a, w930260.up, w930260.v791575, w651222.v750602])
      (fun x hx => ⟨Empty.elim, ?_⟩) fun x _ => ?_
    · obtain ⟨_, _, k, y, rfl⟩ := w651222.w739677 x
      have : k = k₀ ∧ y = H.blank := by by_contra w713276; exact hx (by simp [w651222.v750602, w713276])
      rw [this.1, this.2]
    · rw [w486189]; simp [a, w930260.v764731, w930260.up, w930260.v791575]
  exact ha ▸ le_antisymm (key.2.w222813 F hG) (key.1.w222813 F hG)

theorem w196612 (P : w943200 H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (w933345 (a := P.w895386 h s) (b := P.w895386 h' s) (fun x => x) ?_ (fun _ => rfl)
    fun _ _ => le_rfl).w222813 F hG
  rintro (_ | _ | _ | _) x₁ x₂ hx
  exacts [hx _ rfl, Subsingleton.elim _ _, hx _ rfl, hx _ rfl]

end w943200
end w357961.v174784.w142066
