module
public import P.M42866
public import P.M43692
public import P.M35002

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w147515
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w452439 (E : w541013 L) : (0 : ℝ) < E.A := by
  have hβ := E.g.w751549
  have w512847 : (0 : ℝ) < E.Z := by linarith [E.w472339]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ w512847).le]
  exact mul_pos hβ w512847

theorem w344286 (E : w541013 L) (F : E.w958371) : E.w323743 F.m F.c F.q := by
  have hr := F.r_le
  refine ⟨F.w562341, F.m_le_n, F.w032480, w777362.w528179.w958108 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold w541013.w409180
    split_ifs
    · exact zero_le_one
    · exact Real.toNNReal_le_one.2 ((div_le_one (w452439 E)).2 (F.w364546 k))
    · exact zero_le_one
  · intro τ j k
    unfold w541013.w409180
    split_ifs
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.w208730 (Nat.le_succ k)) (w452439 E).le)
      | (rename_i ha hb; exact absurd ⟨ha.1, ha.2.1, by omega⟩ hb)
  · intro τ j k hk
    unfold w541013.w409180
    split_ifs with h0 h1
    · rfl
    · exact absurd h1.2.2 (by omega)
    · rfl

theorem w922665 (E : w541013 L) (F : E.w958371) (w : Fin F.M → ℝ≥0) (j : Fin F.M) (hw : w j = 0) :
    v050344 (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω)) (F.w351293 w) := by
  obtain ⟨-, -, w123109, -⟩ := w180326 F
  have hc := w344286 E F
  have hT : w733139 E.w E.sc E.w229224 E.B F.m F.c := ⟨hc.1, hc.2.1, E.g, E.w654594, E.w989337, hc.2.2.2.1⟩
  refine w883580.Field.v690086.w993584.w088508.w185167 E.w Finset.univ fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [hw, w903466.v720974]
    exact v887503.w918122 _
  · refine w849039.w979112 ?_ (w i)
    refine (E.ℛ.fix (E.w947723 F.X (F.w220291 i)) hT F.adm (w123109 i)).mono ?_
    intro ω ω' h
    have h1 : F.X ω = F.X ω' := congrArg Prod.fst h
    have h3 : F.w220291 i ω = F.w220291 i ω' := congrFun (congrArg Prod.snd h) ⟨i, hij⟩
    exact congrArg₂ (fun (a : w778835 E.w.D F.q) (b : w778835 E.w.D F.q₁) j => a j + (((b j).val : ℕ) : ZMod F.q)) h1 h3

end w920300.w541013.w147515

end
