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
  · obtain rfl : y = fun _ => 0 := funext hV.elim
    rw [w848425, v412880.g, F.w995867 _ _ fun u => hV.elim u, zero_div]
  · exact F.w385255 y

theorem w940219 (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.w830936 F = a.w579066 := by
  have hw : a.wt = 0 := funext hV.elim
  rw [w830936, hw, w315049.w345339 _ ha]
  simp [w819932, F.w995867 _ _ fun u => hV.elim u]

theorem v930846 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec (motive := (a.mul b).X) x x', _root_.mul_ne_zero hx hx'⟩

theorem w498572 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).w830936 F = a.w830936 F + b.w830936 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  have e := le_antisymm
    (w315049.w471691 (w819932 F.tov412880 (a.mul b).y) (T := w595371 (push Sum.inl a.T) (push Sum.inr b.T))
      (Sum.rec (motive := fun v => (a.mul b).X v → _) (fun v z => (Function.update x v z, x'))
        fun v z => (x, Function.update x' v z))
      (fun z => by
        simp only [w595371, push, w930260.mul]
        congr 1 <;> congr 1 <;> funext v
        exacts [(Function.update_self (β := a.X) v (z (.inl v)) x).symm,
          (Function.update_self (β := b.X) v (z (.inr v)) x').symm])
      (v930846 ha hb) (ws := (a.mul b).wt) fun v z => by
        cases v with
        | inl v => simpa [w930260.mul, filter_eq'] using
            (congrArg (a.wt v) (Function.update_self v z x)).ge
        | inr v => simpa [w930260.mul, filter_eq'] using
            (congrArg (b.wt v) (Function.update_self v z x')).ge)
    (w315049.w471691 (w819932 F.tov412880 (a.mul b).y) (T := (a.mul b).T)
      (Sum.rec (motive := fun v => _ → (a.mul b).X v) (fun v p => p.1 v) fun v p => p.2 v)
      (fun _ => rfl) (Function.ne_iff.2 ⟨fun _ => (x, x'), _root_.mul_ne_zero hx hx'⟩)
      (ws := fun (v : a.V ⊕ b.V) p => (∑ u with Sum.inl u = v, a.wt u (p.1 u)) +
        ∑ u with Sum.inr u = v, b.wt u (p.2 u))
      fun v z => by cases v <;> simp [w930260.mul, filter_eq'])
  have k := w912204 F.tov412880 (a.mul b).y (S := push Sum.inl a.T)
    (T := push Sum.inr b.T) (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x, hx⟩)
    (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x', hx'⟩)
    (fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inl u = v, a.wt u (q u))
    fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inr u = v, b.wt u (q u)
  beta_reduce at k
  have := (e.trans k).trans (congrArg₂ (· + ·) (w059605 F.tov412880 Sum.inl ha (a.mul b).y a.wt)
    (w059605 F.tov412880 Sum.inr hb (a.mul b).y b.wt))
  change _ = (w819932 F.tov412880 a.y).w167355 a.T a.wt + (w819932 F.tov412880 b.y).w167355 b.T b.wt at this
  have h0 : (a.mul b).w579066 = a.w579066 + b.w579066 := rfl
  rw [w830936, w830936, w830936]
  linarith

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
  simp [v764731, Fintype.sum_sigma, sum_add_distrib]

theorem v666559 {M : Type} [Fintype M] {Y : M → w930260} (h : ∀ m, (Y m).T ≠ 0) :
    (v361912 Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem w167850 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → w930260) :
    (v361912 Y).v155653 (v361912 fun m => Y (e m)) := by
  refine v155653.w932081 (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
    (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => ?_
  rw [w856518, w856518]
  exact (e.sum_comp fun m => (Y m).v764731 fun l => z ⟨m, l⟩).ge

private def v242729 {M : Type} [Fintype M] (Y : Option M → w930260) :
    (v361912 Y).V → ((Y none).mul (v361912 fun m => Y (some m))).V
  | ⟨none, l⟩ => .inl l
  | ⟨some m, l⟩ => .inr ⟨m, l⟩

private def w124028 {M : Type} [Fintype M] (Y : Option M → w930260) :
    ∀ p, ((Y none).mul (v361912 fun m => Y (some m))).X (v242729 Y p) → (v361912 Y).X p
  | ⟨none, _⟩, x => x
  | ⟨some _, _⟩, x => x

theorem w338655 {M : Type} [Fintype M] (Y : Option M → w930260) (h : ∀ m, (Y m).T ≠ 0) :
    (v361912 Y).w830936 F = ((Y none).mul (v361912 fun m => Y (some m))).w830936 F := by
  refine le_antisymm (v155653.w015842 F ?_ (v666559 h))
    (v155653.w015842 F ?_ (v930846 (h none) (v666559 fun m => h (some m))))
  · refine v155653.w932081 (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (fun v => by cases v <;> rfl) (fun _ _ => True)
      (Sum.rec (motive := fun v => (v361912 Y).X (Sum.elim (fun l => ⟨none, l⟩)
        (fun p => ⟨some p.1, p.2⟩) v) → ((Y none).mul (v361912 fun m => Y (some m))).X v)
        (fun _ => id) fun _ => id)
      (fun z _ => Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => by
      rw [w974871, w856518, Fintype.sum_option]
      exact add_le_add le_rfl (w856518 (fun m => Y (some m)) fun p => z ⟨some p.1, p.2⟩).ge
  · refine v155653.w932081 (v242729 Y) (fun p => by rcases p with ⟨_ | m, l⟩ <;> rfl)
      (fun _ _ => True) (w124028 Y) (fun z _ => (Fintype.prod_option fun o =>
        (Y o).T fun l => w124028 Y ⟨o, l⟩ (z (v242729 Y ⟨o, l⟩))).symm)
      (fun _ _ _ => trivial) fun z _ => by
      rw [w974871, w856518 Y, Fintype.sum_option]
      exact add_le_add le_rfl (w856518 _ _).le

theorem w569598 {M : Type} [Fintype M] (Y : M → w930260) (h : ∀ m, (Y m).T ≠ 0) :
    (v361912 Y).w830936 F = ∑ m, (Y m).w830936 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → w930260, (∀ m, (Y m).T ≠ 0) → (v361912 Y).w830936 F = ∑ m, (Y m).w830936 F)
    ?_ ?_ ?_ M
  · intro α β _ e ih Y h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := v155653.w015842 F (w167850 e Y) (v666559 h)
    have h2 := v155653.w015842 F (w167850 e.symm fun m => Y (e m)) (v666559 fun _ => h _)
    simp only [Equiv.apply_symm_apply] at h2
    rw [le_antisymm h1 h2, ih _ fun _ => h _]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro Y h
    rw [w940219 (a := v361912 Y) F ⟨fun p => p.1.elim⟩ (v666559 h)]
    simp
  · intro α _ ih Y h
    rw [w338655 F Y h, w498572 F (h none) (v666559 fun _ => h _), ih _ fun _ => h _,
      Fintype.sum_option]

@[reducible] def pow (a : w930260) (n : ℕ) : w930260 where
  V := a.V
  X v := Fin n → a.X v
  T := w857491 n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  w579066 := n * a.w579066

theorem w653076 (ha : a.T ≠ 0) (n : ℕ) : (pow a n).w830936 F = n * a.w830936 F := by
  simp only [w830936, pow, w315049.w373042 _ ha]
  ring

theorem w487397 (a : w930260) (n : ℕ) (z : ∀ v, (pow a n).X v) :
    (pow a n).v764731 z = ∑ i, a.v764731 fun v => z v i := by
  simp only [v764731, pow, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]

open Classical in
@[reducible] def w501155 (a : w930260) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) :
    w930260 :=
  { pow a n with T := fun z => if w361913 c (z u) = k then w857491 n a.T z else 0 }

theorem w911821 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (w501155 a u c n k).T ≠ 0 → (w501155 a u c n k).w830936 F ≤ n * s) : a.w830936 F ≤ s := by
  rw [w830936, ← le_sub_iff_add_le]
  refine w315049.w182352 _ ha fun n τ hP => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hP
  have hτ := w906849 hz₀
  have hk : ∀ z : ∀ v, Fin n → a.X v, (∀ v, w361913 (fun x => x) (z v) = τ v) →
      w361913 c (z u) = w361913 c (z₀ u) :=
    fun z hz => w752577 c ((hz u).trans (hτ u).symm)
  generalize w361913 c (z₀ u) = k at hk
  have key := w315049.w616904 (w819932 F.tov412880 a.y) (T := (w501155 a u c n k).T) (n := 1)
    (wt := (w501155 a u c n k).wt) (w := w287727 a.wt τ) (fun _ x _ => x)
    (fun v x => w361913 (fun x => x) x = τ v)
    (fun z hz => (w073928 _ _ hz).trans ((ite_eq_left (hk z hz)).symm.trans
      (Fin.prod_univ_one fun _ => (w501155 a u c n k).T z).symm))
    (fun _ => w202643 _ _) (fun z hz => by rw [w401327 a.wt hz]; simp) hP
  have hL : (w501155 a u c n k).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, by simpa [w501155, hk z₀ hτ, w073928 _ _ hτ] using hz₀⟩
  have h0 : (w501155 a u c n k).w830936 F = (w819932 F.tov412880 a.y).w167355 (w501155 a u c n k).T (w501155 a u c n k).wt +
    n * a.w579066 := rfl
  rw [Nat.cast_one, one_mul] at key
  change (w819932 F.tov412880 a.y).val (v804236 (fun _ x => x) a.T n τ) + _ ≤ _ at key
  linarith [h n k hL]

end w357961.v174784.w190916
