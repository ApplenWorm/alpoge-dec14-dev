module

public import P.M76971
public import P.M13762

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w190916
open w930260
open Flat (w844658)
variable (F : Flat) {a b : w930260}

theorem w385255 {V : Type} [Fintype V] [DecidableEq V] (y : V → v297605) : F.g y = w844658 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [v412880.g, F.w995867 _ _ fun u => hV.elim u, zero_div, ← w848425 (V := V) 0]
    exact congrArg w844658 (Subsingleton.elim ..)
  · exact F.w385255 y

theorem w940219 (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.w830936 F = a.w579066 := by
  rw [w830936, show a.wt = 0 from Subsingleton.elim .., w315049.w345339 _ ha, w250731,
    F.w995867 _ _ fun u => hV.elim u, zero_add]

theorem v930846 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem w498572 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).w830936 F = a.w830936 F + b.w830936 F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → v297605 := Sum.elim a.y b.y
  have h1 := w912204 F.tov412880 y (w081962 ha Sum.inl) (w081962 hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [w059605 _ _ ha, w059605 _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).w433045
  have h2 : (w819932 F.tov412880 y).w167355 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (w819932 F.tov412880 a.y).w167355 a.T a.wt + (w819932 F.tov412880 b.y).w167355 b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (w819932 F.tov412880 y).w471691 (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (v930846 ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (w819932 F.tov412880 y).w471691 (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (w085598 (w081962 ha _) (w081962 hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (w819932 F.tov412880 y).w167355 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.w579066 + b.w579066) = _
  rw [h2, w830936, w830936]
  ring

open Classical in
@[reducible] def v361912 {M : Type} [Fintype M] (Y : M → w930260) : w930260 where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  w579066 := ∑ m, (Y m).w579066

theorem w856518 {M : Type} [Fintype M] (Y : M → w930260) (z : ∀ p, (v361912 Y).X p) :
    (v361912 Y).v764731 z = ∑ m, (Y m).v764731 fun l => z ⟨m, l⟩ := by
  have : (v361912 Y).v764731 z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).w579066 := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem v666559 {M : Type} [Fintype M] {Y : M → w930260} (h : ∀ m, (Y m).T ≠ 0) : (v361912 Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem w167850 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → w930260) :
    (v361912 Y).v155653 (v361912 fun m => Y (e m)) :=
  v155653.w932081 (a := v361912 Y) (b := v361912 fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [w856518, w856518]
      exact (e.sum_comp fun m => (Y m).v764731 fun l => z ⟨m, l⟩).ge

theorem w210785 {M : Type} [Fintype M] [IsEmpty M] (Y : M → w930260) (h : ∀ m, (Y m).T ≠ 0) :
    (v361912 Y).w830936 F = ∑ m, (Y m).w830936 F := by
  rw [w940219 F (a := v361912 Y) ⟨fun p => isEmptyElim p.1⟩ (v666559 h)]
  simp

theorem w338655 {M : Type} [Fintype M] (Y : Option M → w930260) (h : ∀ m, (Y m).T ≠ 0) :
    (v361912 Y).w830936 F = ((Y none).mul (v361912 fun m => Y (some m))).w830936 F := by
  refine le_antisymm (v155653.w015842 F ?_ (v666559 h)) (v155653.w015842 F ?_ (v930846 (h _) (v666559 fun _ => h _)))
  · refine v155653.w932081 (a := v361912 Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((w856518 Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (w974871 ..).trans (congrArg _ (w856518 ..))).le
  · refine v155653.w932081 (b := v361912 Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((w856518 ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (w974871 ..).trans (congrArg _ (w856518 ..))).ge

theorem w569598 {M : Type} [Fintype M] (Y : M → w930260) (h : ∀ m, (Y m).T ≠ 0) : (v361912 Y).w830936 F = ∑ m, (Y m).w830936 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → w930260, (∀ m, (Y m).T ≠ 0) → (v361912 Y).w830936 F = ∑ m, (Y m).w830936 F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (v155653.w015842 F (w167850 e Y) (v666559 h)) ?_
    have := v155653.w015842 F (w167850 e.symm fun m => Y (e m)) (v666559 fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact w210785 F Y h
  · rw [w338655 F Y h, w498572 F (h _) (v666559 fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : w930260) (n : ℕ) : w930260 where
  V := a.V
  X v := Fin n → a.X v
  T := w857491 n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  w579066 := n * a.w579066

theorem w653076 (ha : a.T ≠ 0) (n : ℕ) : (pow a n).w830936 F = n * a.w830936 F := by
  rw [w830936, w830936, mul_add, ← w315049.w373042 _ ha]

theorem w487397 (a : w930260) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).v764731 z = ∑ i, a.v764731 fun v => z v i := by
  have : (pow a n).v764731 z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.w579066 := rfl
  rw [this, sum_comm]
  simp [v764731, sum_add_distrib]

open Classical in
@[reducible] def w501155 (a : w930260) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : w930260 :=
  { pow a n with T := fun z => if w361913 c (z u) = k then w857491 n a.T z else 0 }

theorem w911821 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (w501155 a u c n k).T ≠ 0 → (w501155 a u c n k).w830936 F ≤ n * s) : a.w830936 F ≤ s := by
  classical
  rw [w830936, ← le_sub_iff_add_le]
  refine w315049.w182352 _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, w361913 (fun a => a) (z v) = τ v) :
      v804236 (fun _ a => a) a.T n τ z = (w501155 a u c n (w361913 c (z₀ u))).T z :=
    (w073928 _ _ hz).trans
      (ite_eq_left (w752577 c ((hz u).trans (w906849 hz₀ u).symm))).symm
  have h0 : (w501155 a u c n (w361913 c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (w906849 hz₀) ▸ hz₀⟩
  have h1 := (w819932 F.tov412880 a.y).w616904 (n := 1) (T := (w501155 a u c n (w361913 c (z₀ u))).T)
    (wt := (pow a n).wt) (w := w287727 a.wt τ) (fun _ x _ => x) (fun v x => w361913 (fun a => a) x = τ v)
    (fun z hz => by simp [w857491, hT z hz]) (fun _ => w202643 _ _)
    (fun z hz => by simp [w401327 a.wt hz]) hp
  have h2 : (w819932 F.tov412880 a.y).w167355 (w501155 a u c n (w361913 c (z₀ u))).T (pow a n).wt + n * a.w579066 ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end w357961.v174784.w190916
