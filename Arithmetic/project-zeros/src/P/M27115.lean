module

public import P.M37836
public import P.M62123
public import P.M17198
public import P.M62551
public import P.M68071
public import P.M74183
public import P.M94857

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w202097
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

abbrev w513070 (F : E.w168529) : Fin F.S.r ⊕ Fin F.S.r → Type :=
  Sum.elim (fun j => w778835 E.w.D (F.S.N j)) (fun _ => w778835 E.w.D F.S.w245590)

instance w833132 (F : E.w168529) (α : Fin F.S.r ⊕ Fin F.S.r) : Fintype (w513070 F α) :=
  match α with
  | .inl j => inferInstanceAs (Fintype (w778835 E.w.D (F.S.N j)))
  | .inr _ => inferInstanceAs (Fintype (w778835 E.w.D F.S.w245590))

def w871437 (F : E.w168529) : ∀ α, w131897 → w513070 F α
  | .inl j => F.X.X' j
  | .inr i => fun ω => F.X.U ω i

theorem w479812 (F : E.w168529) : w369767 fun ω α => w871437 F α ω := by
  have h3 := F.X.w536483 F.S.r le_rfl
  obtain ⟨hA, w651203, w418712⟩ := w250976.1 h3
  obtain ⟨_, hU, _⟩ := w250976.1 w651203
  have w520289 : w357961.w080701.Indep (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U :=
    w357961.w080701.Indep.mono w418712 (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)
  have h2 : w369767 (v908891 (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U) := w250976.2 ⟨hA, hU, w520289⟩
  have h := w063112.w523873 h2 (Equiv.sumPiEquivProdPi (w513070 F)).symm
  convert h using 1
  funext ω α
  cases α <;> rfl

theorem flat (hH : v690086.w416668 L) : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    ∃ 𝒦 : Set E.w.W.M.F, w062227 𝒦 ∧ (∀ i < F.S.r, w603824 F i ∈ 𝒦) ∧ F.w653813 ∈ 𝒦 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hU := w479812 F
  obtain ⟨w072843, w418712⟩ := w834876.1 hU
  have hL := w418712.1
  have hm' : 1 ≤ F.m' := F.w562341.trans F.w206267
  have hT : ∀ i : ℕ, w733139 E.w E.sc E.w229224 E.B F.m' (F.e i) := fun i =>
    w302271.w990789 E ⟨hm', F.w881334, F.w713121, w346616.w205903.w608962 F i, F.w243707⟩
  let x : Fin F.S.r ⊕ Fin F.S.r → E.w.W.M.F :=
    Sum.elim (fun j => w851296 E.w.W (F.X.X' j)) (fun i => E.ℛ.w293067 (F.e i) F.S.w245590 (fun ω => F.X.U ω i))
  have hx : ∀ α, w521195 (x α) ∧ v050344 (w871437 F α) (x α) := by
    rintro (j | i)
    · exact ⟨w386961 (hL (Sum.inl j)), w866599 (hL (Sum.inl j))⟩
    · exact ⟨E.ℛ.w252960 (fun ω => F.X.U ω i) (hT i) F.w243707 (w072843 (Sum.inr i)),
        E.ℛ.fix (fun ω => F.X.U ω i) (hT i) F.w243707 (w072843 (Sum.inr i))⟩
  have : E.w.W.IsDense := Ext.w175832 E.w.toExt
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := E.w.W) w418712 hx
  refine ⟨𝒦, w209780, fun i hi => ?_, ?_⟩
  · unfold w603824
    rw [dif_pos hi]
    exact hmem (Sum.inr ⟨i, hi⟩)
  · unfold w541013.w168529.w653813
    exact w209780.w298875 fun j _ => w209780.smul _ _ (hmem (Sum.inl j))

end w920300.w541013.w262893.w202097

end
