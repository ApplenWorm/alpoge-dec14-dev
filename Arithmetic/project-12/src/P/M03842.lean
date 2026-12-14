module

public import P.M99404
public import P.M92021

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.v287214

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem w319572 (p : v297605) : w375664 (w375664 p) = p := by
  ext i
  fin_cases i <;> simp [w375664]

theorem w279172 (t : ℝ) (p : v297605) : w375664 (t • p) = t • w375664 p := by
  ext i
  fin_cases i <;> simp [w375664]

theorem v828228 (e : v879065 A) : e.v388146.v388146 = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => w319572 (e.d l))

theorem w125658 (e : v879065 A) (t : ℝ) : (e.v563462 t).v388146 = e.v388146.v563462 t :=
  congrArg (fun d => { e.v563462 t with d := d }) (funext fun l => w279172 t (e.d l))

theorem w255152 (e : v879065 A) (f : v879065 B) : (e.mul f).v388146 = e.v388146.mul f.v388146 := by
  have hd : (e.mul f).v388146.d = (e.v388146.mul f.v388146).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem w972818 (e : v879065 A) : e.up 0 = e := congrArg (fun w => { e with w579066 := w }) (add_zero e.w579066)

theorem w759140 (e : v879065 A) : e.Eqv e := ⟨v879065.w671985.v419109 e, v879065.w671985.v419109 e⟩

theorem w136838 {e e' : v879065 A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem w104452 {e e' e'' : v879065 A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem w290393 {e e' : v879065 A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem w625468 {e e' : v879065 A} (h : e.Eqv e') : e.v388146.Eqv e'.v388146 := ⟨h.1.v388146, h.2.v388146⟩

theorem w043492 {e e' : v879065 A} {f f' : v879065 B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem w240184 {e : v879065 A} (h : e.w712604) : e.v388146.w712604 := w104452 (w625468 h) v879065.w963598

theorem w227563 (hG : 0 < G) {t t' u u' : v879065 A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (v908891 s t u).ex F G = (v908891 s t' u').ex F G :=
  le_antisymm ((w264072 ht.1 hu.1).w222813 F hG) ((w264072 ht.2 hu.2).w222813 F hG)

theorem w465261 (hG : 0 < G) {b b' : κ → v879065 A} {a a' : ι → v879065 A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (w482381 s b a m).ex F G = (w482381 s b' a' m).ex F G :=
  le_antisymm ((w590455 (fun k => (hb k).1) (fun i => (ha i).1) m).w222813 F hG)
    ((w590455 (fun k => (hb k).2) (fun i => (ha i).2) m).w222813 F hG)

theorem w536594 (hm : w012116 F F') (t u : v879065 A) : (v908891 s t u.v388146).ex F G = (v908891 s u t.v388146).ex F' G := by
  rw [← w483122, ← w483122, w110623 hm, Matrix.transpose_one]
  simp only [v828228]

theorem w624469 (hG : 0 < G) {τ : v879065 A} (hτ : τ.w464261 F ≤ 0) (u : v879065 A) :
    (v908891 s τ u).ex F G ≤ (v908891 s (v879065.v425603 A) u).ex F G := by
  have w469651 : ((v908891 0 τ (v879065.v425603 A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold w930260.ex
    split_ifs with h
    · exact zero_le_one
    · rw [w930260.w006697 F (v908891 0 τ (v879065.v425603 A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((w485205 s τ u).w222813 F hG).trans ?_
  rw [w930260.w354129]
  exact mul_le_of_le_one_right (w930260.w068577 F G _) w469651

theorem w084191 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (v480059 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => w489524.2 (Eventually.of_forall fun _ => hp)

theorem w359526 : (v706521 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : w879198 C R)

theorem w397752 (c : C) (k : R) : r.v388146.v122109 ⟨c, 0⟩ ⟨k, 0⟩ = r.v122109 ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [w141786.v122109, w141786.w703749, Matrix.transpose_one, Function.comp_def, Tag.v480196, neg_zero]

end w357961.v174784.v287214
