module

public import P.M83083
public import P.M46242
public import P.M40657
public import P.M98724
public import P.M68071
public import P.M94378
public import P.M59184
public import P.M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w595988
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w965817 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.w017481 (E.S.v885041 F.w391006) ≤ E.S.b F.w017481 (E.S.v885041 (E.v911147 F.σ F.r F.X.w110366)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _
  haveI : E.w.W.IsDense := E.w.w175832
  have hU := F.X.w405995
  have w911548 : w369767 F.X.w110366 :=
    w357961.w080701.w063112.w812984 (E := F.X.w110366) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hR : w369767 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    w357961.w080701.w063112.w949131 (E := F.X.w110366) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hV : w369767 F.X.V :=
    w357961.w080701.w063112.w812984 (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω)) hR
  have hIR : w357961.w080701.Indep F.X.w110366 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    (w250976.mp hU).2.2
  have hI : w357961.w080701.Indep F.X.w110366 F.X.V :=
    hIR.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have w136694 : w369767 (v908891 F.X.V F.X.w110366) :=
    w250976.mpr ⟨hV, w911548, hI.symm⟩
  have w577631 : w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w687428.1, F.w687428.2.1, E.g, E.w654594, E.w989337, F.w687428.2.2.2.1⟩
  have w535899 : w521195 F.w017481 := E.ℛ.w252960 F.X.w110366 w577631 F.w687428.2.2.2.2 w911548
  have w506011 : v050344 F.X.w110366 F.w017481 := E.ℛ.fix F.X.w110366 w577631 F.w687428.2.2.2.2 w911548
  have hres : ∀ j : ℕ, w704569 (E.v163401 (j + 1) F.X.w110366) F.X.w110366 := by
    intro j o o' h
    exact congrArg (fun x : w778835 E.w.D F.S.Ω =>
      w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (E.w.w623945 1 (fun _ => x) o)) h
  have w811829 : ∀ j : ℕ, Loc (E.v163401 (j + 1) F.X.w110366) := fun j => w911548.1.w966344 (hres j)
  have w716621 : w521195 (E.v911147 F.σ F.r F.X.w110366) :=
    w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun j _ =>
      ((w883580.Field.v690086.w690848 (h := E.w.tov166225) (w811829 j)).smul _).w252960
  have w932109 : v050344 F.X.w110366 (E.v911147 F.σ F.r F.X.w110366) :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun j _ =>
      w357961.w080701.w181844.w979112 ((w866599 (w811829 j)).mono (hres j)) _
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  have hu : w883580.Field.v690086.w950391 E.w.tov166225 (t • w851296 E.w.W F.X.V) :=
    (w883580.Field.v690086.w690848 (h := E.w.tov166225) hV.1).smul t
  obtain ⟨u', hu', w339905, -, w844260⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w136694 t
  have key := E.S.w345585 hu hu' w339905 (w844260 _ w716621 w932109) (w844260 _ w535899 w506011) w716621.v463997 w535899.v463997
  have hip : w530770 F.w017481 (t • w851296 E.w.W F.X.V) = 0 := by
    rw [w659468, (w075432 hI w506011).2, mul_zero]
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
    exact mul_nonneg E.g.w751549.le (inv_nonneg.mpr (pow_pos w019127 k).le)
  show E.S.b F.w017481 (E.S.v885041 (E.v911147 F.σ F.r F.X.w110366 ⊞₂ t • w851296 E.w.W F.X.V)) ≤ _
  rw [key, hip]
  linarith

end w920300.w541013.w595988

end
