module

public import P.M20465
public import P.M84403
public import P.M17198
public import P.M30734

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v349236.w785909 w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w414389

theorem w821314 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {𝒦 : Set X} (h : w848504 𝒦) {σ : Type}
    (u : σ → X) : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | a :: l, hl => h.box _ (hl a List.mem_cons_self) _
      (w821314 h u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

section w673210

variable {S : w923560} {D : Type} [Fintype D] [DecidableEq D]

theorem v278325 (X : w673210 S D) {ω ω' : w131897} (h0 : X.w110366 ω = X.w110366 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω'
  | 0 => by funext c; simp [w673210.T, h0]
  | j + 1 => by
    have ih := v278325 X h0 h1 h2 j
    have ha : X.w627666 j ω = X.w627666 j ω' := by funext c; simp [w673210.w627666, h1, h2]
    funext c
    simp only [w673210.T]
    rw [ih, ha]

theorem w367915 (X : w673210 S D) {ω ω' : w131897} (h0 : X.w110366 ω = X.w110366 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  have hX : ∀ i, X.X i ω = X.X i ω' := by
    intro i
    have ha : X.w627666 i ω = X.w627666 i ω' := by funext c; simp [w673210.w627666, h1, h2]
    funext c
    simp only [w673210.X]
    rw [ha, v278325 X h0 h1 h2 i]
  funext c
  simp only [w673210.X']
  rw [hX j, hX (j + 1)]

def w433116 (X : w673210 S D) (k : Fin S.r) :=
  v908891 (v908891 X.w110366 (v908891 X.V X.A)) fun ω (j : {j : Fin S.r // j ≠ k}) => X.U ω j.1

theorem w690468 (X : w673210 S D) (k : Fin S.r) : w369767 (v908891 (fun ω => X.U ω k) (w433116 X k)) := by
  have hU : w369767 (v908891 X.w110366 (v908891 X.V (v908891 X.A X.U))) := X.w405995
  have key := w352282.w879404 hU
    (f := fun x => (x.2.2.2 k, ((x.1, x.2.1, x.2.2.1), fun j : {j : Fin S.r // j ≠ k} => x.2.2.2 j.1)))
  refine key ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hk, ⟨rfl, rfl, rfl⟩, hd⟩ := h
    have w223204 : d = d' := by
      funext j
      by_cases hj : j = k
      · subst hj; exact hk
      · exact congrFun hd ⟨j, hj⟩
    rw [w223204]
  · rintro ⟨u, ⟨a, b, c⟩, d⟩
    refine ⟨(a, b, c, fun j => if hj : j = k then u else d ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem w487124 (X : w673210 S D) {j k : Fin S.r} (hj : j ≠ k) : w704569 (fun ω => X.U ω j) (w433116 X k) := by
  intro ω ω' h
  simp only [w433116, v908891, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

theorem w560649 (X : w673210 S D) (k : Fin S.r) (j : ℕ) : w704569 (X.X' j) (w433116 X k) := by
  intro ω ω' h
  simp only [w433116, v908891, Prod.mk.injEq] at h
  exact w367915 X h.1.1 h.1.2.1 h.1.2.2 j

theorem w398089 (X : w673210 S D) (k : Fin S.r) : w704569 (v908891 X.w110366 X.V) (w433116 X k) := by
  intro ω ω' h
  simp only [w433116, v908891, Prod.mk.injEq] at h
  simp only [v908891, h.1.1, h.1.2.1]

theorem w549797 (X : w673210 S D) (k : Fin S.r) : w704569 (fun ω => X.U ω k) (v908891 X.A X.U) := by
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq] at h
  simp only [h.2]

end w673210

variable {E : w541013 L}

theorem w130371 (F : E.w168529) :
    E.S.b F.B (E.S.v885041 ((w425992 F ⊞₂ F.w653813) ⊞₂ w311291 F)) = E.S.b F.B (E.S.v885041 (w425992 F ⊞₂ F.w653813)) := by
  have hU : w369767 (v908891 F.X.w110366 (v908891 F.X.V (v908891 F.X.A F.X.U))) := F.X.w405995
  obtain ⟨w911548, w118877, w528062⟩ := w250976.1 hU
  obtain ⟨hV, hAU, w792645⟩ := w250976.1 w118877
  obtain ⟨-, w492985, -⟩ := w250976.1 hAU
  have w373432 : w357961.w080701.Indep (v908891 F.X.w110366 F.X.V) (v908891 F.X.A F.X.U) := (Indep.v084743 w528062 w792645).1
  have w141772 : ∀ j : Fin F.S.r, w369767 fun ω => F.X.U ω j :=
    ((w834876 (E := fun j ω => F.X.U ω j)).1 w492985).1
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (w141772 j).1
  have w411462 : ∀ j : ℕ, Loc (F.X.X' j) := by
    intro j
    refine hU.1.w966344 ?_
    intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    exact w367915 F.X h.1 h.2.1 h.2.2.1 j
  have w966046 : w369767 (F.X.X 0) := by
    have h0 := F.X.w536483 0 (Nat.zero_le _)
    have h1 := (w250976.1 (w250976.1 h0).2.1).1
    exact (w834876.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have w123776 : w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have hBN : w521195 F.B := E.ℛ.w252960 (F.X.X 0) w123776 F.w988617.2.2.2.2 w966046
  have w842139 : v050344 (v908891 F.X.w110366 F.X.V) F.B :=
    v050344.mono (E.ℛ.fix (F.X.X 0) w123776 F.w988617.2.2.2.2 w966046) (w928397.w715542 F.X)
  have w133564 := Ext.w038301 E.w.toExt
  have w032601 : w848504 {x : E.w.W.M.F | w521195 x} := ⟨by
      have h0 := w386961 (W := E.w.W) (Loc.w966344 w911548.1 (Z' := fun _ : w131897 => ()) (fun _ _ _ => rfl))
      rwa [w246748] at h0, fun c x hx => w133564.2.2 c x hx, fun x hx y hy => w133564.2.1 x y hx hy⟩
  have w219660 : ∀ j : Fin F.S.r, w733139 E.w E.sc E.w229224 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.w562341 F.w206267, F.w881334, E.g, E.w654594, E.w989337, w346616.w205903.w608962 F j⟩
  have w266954 : ∀ j : Fin F.S.r, w521195 (E.ℛ.w293067 (F.e j) F.S.w245590 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.w252960 _ (w219660 j) F.w243707 (w141772 j)
  have w845738 : ∀ j : Fin F.S.r, v050344 (fun ω => F.X.U ω j) (E.ℛ.w293067 (F.e j) F.S.w245590 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (w219660 j) F.w243707 (w141772 j)
  have w254360 : w521195 (w425992 F ⊞₂ F.w653813) :=
    w032601.box _ (w032601.smul _ _ (w032601.w381257 fun j _ => w266954 j)) _
      (w032601.w381257 fun j _ => w032601.smul _ _ (w386961 (w411462 j)))
  have : E.w.W.IsDense := Ext.w175832 E.w.toExt
  have w920414 : ∀ l : List (Fin F.S.r), l.Nodup →
      E.S.b F.B (E.S.v885041 ((w425992 F ⊞₂ F.w653813) ⊞₂
        (l.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • w851296 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0)) =
      E.S.b F.B (E.S.v885041 (w425992 F ⊞₂ F.w653813)) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil, w360789]
    | cons k t ih =>
      intro hl
      obtain ⟨hk, ht⟩ := List.nodup_cons.1 hl
      have ih := ih ht
      simp only [List.map_cons, List.foldr_cons]
      by_cases hσ : (F.σ k).toNNReal = 0
      · rw [hσ, w928397.w775747, w305512]
        exact ih
      have w286148 := w690468 F.X k
      obtain ⟨u', hu', w339905, w759933, w844260⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w286148 (F.σ k).toNNReal
      have hu : v690086.w950391 E.w.tov166225 ((F.σ k).toNNReal • w851296 E.w.W fun ω => F.X.U ω k) :=
        ⟨(w142571.F (Setoid.ker fun ω => F.X.U ω k)).v563462 (F.σ k).toNNReal,
          w982588.scale (w437213 (w141772 k).1)
            (lt_of_le_of_ne (F.σ k).toNNReal.2 (Ne.symm (by exact_mod_cast hσ))),
          E.w.W.scale _ _ hσ (w437213 (w141772 k).1)⟩
      have w677895 := (w140289 (X := E.w.W.M.F) (w433116 F.X k)).1
      have hK : w848504 {y : E.w.W.M.F | w560912.w746031 ((F.σ k).toNNReal • w851296 E.w.W fun ω => F.X.U ω k) u' y} :=
        ⟨w844260 0 w032601.zero w677895.zero, fun c x hx => w339905.w426290 hx c,
          fun x hx y hy => w339905.w867545 hx hy⟩
      have w683052 : w560912.w746031 ((F.σ k).toNNReal • w851296 E.w.W fun ω => F.X.U ω k) u' (w425992 F ⊞₂ F.w653813) := by
        refine hK.box _ (hK.smul _ _ (hK.w381257 fun j _ => ?_)) _ (hK.w381257 fun j _ => ?_)
        · by_cases hj : j = k
          · rw [hj]; exact w759933 _ (w845738 k)
          · exact w844260 _ (w266954 j) (v050344.mono (w845738 j) (w487124 F.X hj))
        · exact w844260 _ (w032601.smul _ _ (w386961 (w411462 j)))
            (w677895.smul _ _ (v050344.mono (w866599 (w411462 j)) (w560649 F.X k j)))
      have hTK : w560912.w746031 ((F.σ k).toNNReal • w851296 E.w.W fun ω => F.X.U ω k) u'
          ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • w851296 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) := by
        refine w821314 hK _ t fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact w844260 _ (w032601.smul _ _ (w386961 (hLU j)))
          (w677895.smul _ _ (v050344.mono (w866599 (hLU j)) (w487124 F.X hjk)))
      have w665134 : w521195 ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • w851296 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        w821314 w032601 _ t fun j _ => w032601.smul _ _ (w386961 (hLU j))
      have w254376 : w521195 ((w425992 F ⊞₂ F.w653813) ⊞₂
          (t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • w851296 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        w032601.box _ w254360 _ w665134
      have hBK : w560912.w746031 ((F.σ k).toNNReal • w851296 E.w.W fun ω => F.X.U ω k) u' F.B :=
        w844260 _ hBN (v050344.mono w842139 (w398089 F.X k))
      have w029275 : w357961.w080701.Indep (v908891 F.X.w110366 F.X.V) fun ω => F.X.U ω k :=
        w373432.mono (w656511 _) (w549797 F.X k)
      have hip : w530770 F.B ((F.σ k).toNNReal • w851296 E.w.W fun ω => F.X.U ω k) = 0 := by
        rw [w539883.w659468, (w075432 w029275 w842139).2, mul_zero]
      rw [w661912 ((F.σ k).toNNReal • w851296 E.w.W fun ω => F.X.U ω k), ← w339905.w184614 w683052 hTK,
        w920300.w379801.w345585 E.S hu hu' w339905 (w339905.w867545 w683052 hTK) hBK w254376.v463997 hBN.v463997, hip, add_zero]
      exact ih
  exact w920414 _ (Finset.nodup_toList _)

end w414389

theorem w915865 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 ((w262893.w425992 F ⊞₂ F.w653813) ⊞₂ w262893.w311291 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 (w262893.w425992 F ⊞₂ F.w653813)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [w414389.w130371 F]
  have hβ := E.g.w751549
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have : 0 < E.Z := by linarith
    positivity
  linarith

end w920300.w541013.w262893

end
