module

public import P.M20465
public import P.M07352
public import P.M24480
public import P.M17198
public import P.M21605
public import P.M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w426935

theorem w154686 (w : v690086.w178017 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : w131897 → Γ} {T' : w131897 → Δ}
    (hT : w369767 (v908891 T T')) {x y z : w.W.M.F} (hx : v050344 T x) (hy : v050344 T y) (hz : v050344 T' z)
    (w254376 : w521195 x) (w328037 : w521195 y) (w830813 : w521195 z) (h0 : w521195 (0 : w.W.M.F)) :
    (x ⊞₂ z) ⊞₂ y = x ⊞₂ (y ⊞₂ z) := by
  have w085608 : v050344 T' (0 : w.W.M.F) := fun g _ => w834850 g
  have e1 := (w920300.w566687.w297391 w hT hx hy hz w085608 w254376 w328037 w830813 h0).1
  have e2 := (w920300.w566687.w297391 w hT hx hy w085608 hz w254376 w328037 h0 w830813).1
  rw [w360789, w360789] at e1
  rw [w360789, w305512] at e2
  rw [e1, ← e2]

theorem w573467 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {a : w131897 → A} {b : w131897 → B}
    {c : w131897 → C} (h : w369767 fun ω => (a ω, b ω, c ω)) : w369767 (v908891 a c) := by
  let e : A × (B × C) ≃ (A × C) × B :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun y => (y.1.1, (y.2, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : w369767 (v908891 (v908891 a c) b) := h.comp (w546029 e)
  exact w369767.v206528 h2

theorem w551732 (h : v166225 L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Δ : ι → Type}
    [∀ j, Fintype (Γ j)] [∀ j, Fintype (Δ j)] (Z : ∀ j, w131897 → Γ j) (Z' : ∀ j, w131897 → Δ j)
    (w512847 : w369767 (v908891 (fun ω j => Z j ω) (fun ω j => Z' j ω))) (t : ι → ℝ≥0) :
    w883580.w392675 h.W (fun j => v908891 (Z j) (Z' j)) t = w883580.w392675 h.W Z t ⊞₂ w883580.w392675 h.W Z' t := by
  let e : ((∀ j, Γ j) × (∀ j, Δ j)) ≃ ∀ j, Γ j × Δ j :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : w369767 fun ω j => v908891 (Z j) (Z' j) ω := w512847.comp (w546029 e)
  have hP' := w834876.1 hP
  exact w883580.Field.v690086.w964176 Z Z' hP'.2 (fun j => w369767.v255836 (hP'.1 j)) t

end w426935

namespace w426935

theorem w438018 (E : w541013 L) (F : E.w168529) :
    (w425992 F ⊞₂ w536291 F) ⊞₂ w311291 F = (w425992 F ⊞₂ F.w653813) ⊞₂ w311291 F := by
  have hfr := F.X.w536483 F.S.r le_rfl
  have w651203 : w369767 (v908891 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.X.U) := w573467 hfr
  let κ : (Fin F.S.r → w778835 E.w.D F.S.w245590) → ∀ j : Fin F.S.r, w778835 E.w.D (F.S.N j) :=
    fun u j => -v349236.w785909.w249855 (F.S.N j) (u j)
  have hZU : w369767 (v908891 (fun ω (j : Fin F.S.r) => w873665 F j ω) F.X.U) := by
    have h := w651203.w153800 κ
    have e : (fun ω (j : Fin F.S.r) => w873665 F j ω) =
        fun ω => (fun j : Fin F.S.r => F.X.X' j ω) + κ (F.X.U ω) := by
      funext ω j
      simp only [w873665, κ, Pi.add_apply, sub_eq_add_neg]
    rw [e]
    exact h
  have w129980 := hZU.swap
  have hUX := w651203.swap
  have w721042 : ∀ j : Fin F.S.r, w369767 fun ω => F.X.U ω j := (w834876.1 hUX.v206528).1
  have w081952 : ∀ j : Fin F.S.r, w369767 (w873665 F j) := (w834876.1 hZU.v206528).1
  have hX1 : ∀ j : Fin F.S.r, w369767 (F.X.X' j) := (w834876.1 w651203.v206528).1
  have w133564 := Ext.w038301 E.w.toExt
  have h0 : w521195 (0 : E.w.W.M.F) := by
    have h := w386961 (W := E.w.W) (Loc.w966344 hUX.v206528.1 (Z' := fun _ : w131897 => ()) (fun _ _ _ => rfl))
    rwa [w246748] at h
  have w032601 : w848504 {x : E.w.W.M.F | w521195 x} :=
    ⟨h0, fun c x hx => w133564.2.2 c x hx, fun x hx y hy => w133564.2.1 x y hx hy⟩
  have w997381 := (w140289 (X := E.w.W.M.F) F.X.U).1
  have w984981 := (w140289 (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => w873665 F j ω).1
  have w140973 := (w140289 (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => F.X.X' j ω).1
  have hfU : v050344 F.X.U (w311291 F) := w997381.w381257 fun j _ =>
    w997381.smul _ _ (v050344.mono (w866599 (w721042 j).1) fun ω ω' h => congrFun h j)
  have w446949 : w521195 (w311291 F) := w032601.w381257 fun j _ => w032601.smul _ _ (w386961 (w721042 j).1)
  have w085801 : v050344 (fun ω (j : Fin F.S.r) => w873665 F j ω) (w536291 F) := w984981.w381257 fun j _ =>
    w984981.smul _ _ (v050344.mono (w866599 (w081952 j).1) fun ω ω' h => congrFun h j)
  have w249481 : w521195 (w536291 F) := w032601.w381257 fun j _ => w032601.smul _ _ (w386961 (w081952 j).1)
  have hfX : v050344 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.w653813 := w140973.w381257 fun j _ =>
    w140973.smul _ _ (v050344.mono (w866599 (hX1 j).1) fun ω ω' h => congrFun h j)
  have w755849 : w521195 F.w653813 := w032601.w381257 fun j _ => w032601.smul _ _ (w386961 (hX1 j).1)
  have hm1 : 1 ≤ F.m' := le_trans F.w562341 F.w206267
  have w577631 : ∀ j, w920300.w733139 E.w E.sc E.w229224 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.w881334, E.g, E.w654594, E.w989337, w346616.w205903.w608962 F j⟩
  have hfu : v050344 F.X.U (w425992 F) := w997381.smul _ _ (w997381.w381257 fun j _ =>
    v050344.mono (E.ℛ.fix (fun ω => F.X.U ω j) (w577631 j) F.w243707 (w721042 j)) fun ω ω' h => congrFun h j)
  have w247376 : w521195 (w425992 F) := w032601.smul _ _ (w032601.w381257 fun j _ =>
    E.ℛ.w252960 (fun ω => F.X.U ω j) (w577631 j) F.w243707 (w721042 j))
  have eL : (w425992 F ⊞₂ w536291 F) ⊞₂ w311291 F = w425992 F ⊞₂ (w311291 F ⊞₂ w536291 F) :=
    w154686 E.w w129980 hfu hfU w085801 w247376 w446949 w249481 h0
  have w316332 : (w425992 F ⊞₂ F.w653813) ⊞₂ w311291 F = w425992 F ⊞₂ (w311291 F ⊞₂ F.w653813) :=
    w154686 E.w hUX hfu hfU hfX w247376 w446949 w755849 h0
  let t : Fin F.S.r → ℝ≥0 := fun j => (F.σ j).toNNReal
  have hk : ∀ j : Fin F.S.r, w851296 E.w.W (v908891 (fun ω => F.X.U ω j) (w873665 F j)) =
      w851296 E.w.W (v908891 (fun ω => F.X.U ω j) (F.X.X' j)) := by
    intro j
    unfold w851296
    congr 2
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.ker_def, v908891, Prod.mk.injEq, w873665]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨h1, sub_left_inj.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  have mZ := w551732 E.w.tov166225 (fun j ω => F.X.U ω j) (w873665 F) w129980 t
  have w125775 := w551732 E.w.tov166225 (fun j ω => F.X.U ω j) (fun j : Fin F.S.r => F.X.X' j) hUX t
  have w597002 : w883580.w392675 E.w.W (fun j => v908891 (fun ω => F.X.U ω j) (w873665 F j)) t =
      w883580.w392675 E.w.W (fun j : Fin F.S.r => v908891 (fun ω => F.X.U ω j) (F.X.X' j)) t := by
    unfold w883580.w392675
    congr 1
    funext j
    rw [hk j]
  have w717726 : w311291 F ⊞₂ w536291 F = w311291 F ⊞₂ F.w653813 :=
    calc w311291 F ⊞₂ w536291 F = w883580.w392675 E.w.W (fun j => v908891 (fun ω => F.X.U ω j) (w873665 F j)) t := mZ.symm
      _ = w883580.w392675 E.w.W (fun j : Fin F.S.r => v908891 (fun ω => F.X.U ω j) (F.X.X' j)) t := w597002
      _ = w311291 F ⊞₂ F.w653813 := w125775
  rw [eL, w316332, w717726]

end w426935

theorem w363571 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 ((w262893.w425992 F ⊞₂ w262893.w536291 F) ⊞₂ w262893.w311291 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 ((w262893.w425992 F ⊞₂ F.w653813) ⊞₂ w262893.w311291 F)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [w426935.w438018 E F]
  have hβ : 0 ≤ E.g.β := E.g.w751549.le
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hβ (inv_nonneg.2 (pow_nonneg (by linarith) _))
  linarith

end w920300.w541013.w262893

end
