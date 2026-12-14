module

public import P.M20465
public import P.M87401
public import P.M80754
public import P.M58109
public import P.M84403
public import P.M17198
public import P.M98724
public import P.M30734
public import P.M74183
public import P.M52545

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w863731
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w098233

variable {E : w541013 L}

theorem w830413 (F : E.w168529) : w369767 fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j) := by
  have h := F.X.w536483 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → w778835 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → w778835 E.w.D F.S.w245590) ≃
      ((j : Fin F.S.r) → w778835 E.w.D (F.S.N j) × w778835 E.w.D F.S.w245590) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - v349236.w785909.w249855 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + v349236.w785909.w249855 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : w369767 (v908891 (fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    w063112.w523873 h e
  exact w369767.v206528 h2

theorem w352320 (F : E.w168529) : w369767 (F.X.X 0) := by
  have h := F.X.w536483 0 (Nat.zero_le _)
  have h1 := w369767.v206528 (w369767.snd h)
  exact (w834876.1 h1).1 ⟨0, by omega⟩

def w717512 (F : E.w168529) (k : Fin F.S.r) :=
  v908891 (fun ω (j : Fin F.S.r) => w873665 F j ω) fun ω (j : {j : Fin F.S.r // j ≠ k}) => F.X.U ω j.1

theorem w061541 (F : E.w168529) (k : Fin F.S.r) : w369767 (v908891 (fun ω => F.X.U ω k) (w717512 F k)) := by
  have hU := w830413 F
  have key := w352282.w879404 hU
    (f := fun x : ((j : Fin F.S.r) → w778835 E.w.D (F.S.N j) × w778835 E.w.D F.S.w245590) =>
      ((x k).2, ((fun j => (x j).1), fun j : {j : Fin F.S.r // j ≠ k} => (x j.1).2)))
  refine key ⟨?_, ?_⟩
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hk, h1, h2⟩ := hxy
    funext j
    refine Prod.ext (congrFun h1 j) ?_
    by_cases hj : j = k
    · subst hj; exact hk
    · exact congrFun h2 ⟨j, hj⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun j => (b j, if hj : j = k then a else c ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem w352334 (F : E.w168529) (k j : Fin F.S.r) : w704569 (w873665 F j) (w717512 F k) := by
  intro ω ω' h
  simp only [w717512, v908891, Prod.mk.injEq] at h
  exact congrFun h.1 j

theorem w631071 (F : E.w168529) {j k : Fin F.S.r} (hj : j ≠ k) :
    w704569 (fun ω => F.X.U ω j) (w717512 F k) := by
  intro ω ω' h
  simp only [w717512, v908891, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

abbrev w185648 (F : E.w168529) (j : Fin F.S.r) : E.w.W.M.F :=
  (E.A⁻¹ * (F.σ j).toNNReal) • w851296 E.w.W fun ω => F.X.U ω j

abbrev v859285 (F : E.w168529) : E.w.W.M.F :=
  E.w158919 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.w245590) (fun j ω => F.X.U ω j) ⊞₂ E.A⁻¹ • w536291 F

theorem w311304 (F : E.w168529) : E.A⁻¹ • w311291 F = w381257 Finset.univ (w185648 F) := by
  unfold w311291
  rw [w883580.w024786]
  congr 1
  funext j
  exact (mul_smul _ _ _).symm

theorem w722946 (E : w541013 L) : 0 < E.A := by
  unfold w541013.A
  exact Real.toNNReal_pos.2 (mul_pos E.g.w751549 (by linarith [E.w472339]))

theorem w340754 (F : E.w168529) (hr : F.S.r ≠ 0) :
    F.B.v463997 = 0 ∧ (v859285 F).v463997 = 0 ∧ (E.A⁻¹ • w311291 F).v463997 = 0 ∧
      w530770 (E.S.v040221 (v859285 F)) (E.S.v040221 (E.A⁻¹ • w311291 F)) = w530770 (v859285 F) (E.A⁻¹ • w311291 F) := by
  have hP := w830413 F
  have hZU : ∀ j : Fin F.S.r, w369767 fun ω => (w873665 F j ω, F.X.U ω j) := fun j => (w834876.1 hP).1 j
  have w189426 : ∀ j : Fin F.S.r, Loc (w873665 F j) := fun j => (w369767.v206528 (hZU j)).1
  have w141772 : ∀ j : Fin F.S.r, w369767 fun ω => F.X.U ω j := fun j => w369767.snd (hZU j)
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (w141772 j).1
  have w966046 := w352320 F
  have w123776 : w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have hBN : w521195 F.B := E.ℛ.w252960 (F.X.X 0) w123776 F.w988617.2.2.2.2 w966046
  have w133564 := Ext.w038301 E.w.toExt
  have w032601 : w848504 {x : E.w.W.M.F | w521195 x} := ⟨by
      have h0 := w386961 (W := E.w.W)
        (Loc.w966344 (hLU ⟨0, Nat.pos_of_ne_zero hr⟩) (Z' := fun _ : w131897 => ()) (fun _ _ _ => rfl))
      rwa [w246748] at h0, fun c x hx => w133564.2.2 c x hx, fun x hx y hy => w133564.2.1 x y hx hy⟩
  have w219660 : ∀ j : Fin F.S.r, w733139 E.w E.sc E.w229224 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.w562341 F.w206267, F.w881334, E.g, E.w654594, E.w989337, w346616.w205903.w608962 F j⟩
  have w266954 : ∀ j : Fin F.S.r, w521195 (E.ℛ.w293067 (F.e j) F.S.w245590 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.w252960 _ (w219660 j) F.w243707 (w141772 j)
  have w845738 : ∀ j : Fin F.S.r, v050344 (fun ω => F.X.U ω j) (E.ℛ.w293067 (F.e j) F.S.w245590 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (w219660 j) F.w243707 (w141772 j)
  have w254376 : w521195 (v859285 F) :=
    w032601.box _ (w032601.w381257 fun j _ => w266954 j) _
      (w032601.smul _ _ (w032601.w381257 fun j _ => w032601.smul _ _ (w386961 (w189426 j))))
  have w627839 : w521195 (E.A⁻¹ • w311291 F) :=
    w032601.smul _ _ (w032601.w381257 fun j _ => w032601.smul _ _ (w386961 (hLU j)))
  refine ⟨hBN.v463997, w254376.v463997, w627839.v463997, ?_⟩
  have hgr : ∀ i : Fin F.S.r, ∃ u' : E.w.W.M.F, v690086.w950391 E.w.tov166225 (w185648 F i) ∧ v690086.w950391 E.w.tov166225 u' ∧
      w560912.w880964 (w185648 F i) u' ∧ w560912.w746031 (w185648 F i) u' (v859285 F) ∧
      ∀ j ∈ Finset.univ, w560912.w746031 (w185648 F i) u' (w185648 F j) := by
    intro i
    obtain ⟨u', hu', w339905, w759933, w844260⟩ :=
      w920300.w379801.w763920 (h := E.w.tov166225) (w061541 F i) (E.A⁻¹ * (F.σ i).toNNReal)
    have w677895 := (w140289 (X := E.w.W.M.F) (w717512 F i)).1
    have hK : w848504 {y : E.w.W.M.F | w560912.w746031 (w185648 F i) u' y} :=
      ⟨w844260 0 w032601.zero w677895.zero, fun c x hx => w339905.w426290 hx c,
        fun x hx y hy => w339905.w867545 hx hy⟩
    refine ⟨u', v690086.w950391.smul (v690086.w690848 (hLU i)) _, hu', w339905, ?_, fun j _ => ?_⟩
    · refine hK.box _ (hK.w381257 fun j _ => ?_) _ (hK.smul _ _ (hK.w381257 fun j _ => ?_))
      · by_cases hj : j = i
        · subst hj; exact w759933 _ (w845738 j)
        · exact w844260 _ (w266954 j) (v050344.mono (w845738 j) (w631071 F hj))
      · exact w844260 _ (w032601.smul _ _ (w386961 (w189426 j)))
          (w677895.smul _ _ (v050344.mono (w866599 (w189426 j)) (w352334 F i j)))
    · by_cases hj : j = i
      · subst hj; exact w339905.w472739
      · exact w844260 _ (w032601.smul _ _ (w386961 (hLU j)))
          (w677895.smul _ _ (v050344.mono (w866599 (hLU j)) (w631071 F hj)))
  choose u' hu' using hgr
  rw [w311304 F]
  exact w920300.w379801.w021891.w562090 E.S Finset.univ (w185648 F) u' (v859285 F)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩) fun i _ => hu' i

end w098233

theorem w757201 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 (w262893.w425992 F ⊞₂ w262893.w536291 F)) + w530770 F.B (w262893.w311291 F) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.v885041 ((w262893.w425992 F ⊞₂ w262893.w536291 F) ⊞₂ w262893.w311291 F)) := by
  intro k
  obtain ⟨κ, c1, hN⟩ := w225382.w847700 (L := L)
  obtain ⟨k', c2, hR⟩ := w118307 (L := L) κ k
  refine ⟨0, max c1 c2, fun E hE F _ => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w032394 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have := E.g.w751549
    have : 0 < E.Z := by linarith
    positivity
  by_cases hr : F.S.r = 0
  · have h0 : w262893.w311291 F = 0 := by
      haveI : IsEmpty (Fin F.S.r) := by rw [hr]; infer_instance
      simp [w262893.w311291, w381257, Finset.univ_eq_empty]
    rw [h0, w360789, w087532]
    linarith
  obtain ⟨w523663, nu, w851052⟩ := hN E (hE.mono (le_max_left _ _)) F
  obtain ⟨w734432, mu, w383109, w799057⟩ := w098233.w340754 F hr
  have hA := w098233.w722946 E
  have w732227 : ∀ y : E.w.W.M.F, E.A • (E.A⁻¹ • y) = y := fun y => by
    rw [← mul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have ex : w262893.w425992 F ⊞₂ w262893.w536291 F = E.A • w098233.v859285 F := by
    unfold w262893.w425992
    rw [w098233.v859285, w658576, w732227]
  have w445233 : (w262893.w425992 F ⊞₂ w262893.w536291 F) ⊞₂ w262893.w311291 F =
      E.A • (w098233.v859285 F ⊞₂ E.A⁻¹ • w262893.w311291 F) := by
    rw [w658576, ← ex, w732227]
  have w252443 : w530770 F.B (w262893.w311291 F) = (E.A : ℝ) * w530770 F.B (E.A⁻¹ • w262893.w311291 F) := by
    rw [w539883.w659468, NNReal.coe_inv, ← mul_assoc,
      mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA.ne'), one_mul]
  have w010951 : w530770 (E.S.v040221 (w098233.v859285 F)) (E.S.v040221 (E.A⁻¹ • w262893.w311291 F)) -
      w530770 (w098233.v859285 F) (E.A⁻¹ • w262893.w311291 F) ≤ (E.Z ^ k')⁻¹ := by
    rw [w799057, sub_self]
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have h := hR E (hE.mono (le_max_right _ _)) F.B (w098233.v859285 F) (E.A⁻¹ • w262893.w311291 F) w734432 mu w383109 w523663 nu
    w851052 w010951
  rw [w445233, ex, w252443]
  exact h

end w920300.w541013.w262893.w863731

end
