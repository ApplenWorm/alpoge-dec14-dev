module

public import P.M86898
public import P.M83818
public import P.M20626
public import P.M17198
public import P.M42036
public import P.M02951
public import P.M52545
public import P.M21725

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616.w732033
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w906725 (w : w883580.Field.v690086.w178017 L) {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : w.W.M.F) :=
  fun g _ => w834850 g

private theorem w887388 (w : w883580.Field.v690086.w178017 L) : w521195 (0 : w.W.M.F) :=
  w883580.Field.v690086.w858818.w019281 w

private theorem w027492 {w : w883580.Field.v690086.w178017 L} (x : w.W.M.F) : w530770 (0 : w.W.M.F) x = 0 := by
  simp [w530770, w225675, dist_comm]

theorem w033271 (hH : v690086.w416668 L) : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    |w530770 F.B (w392675 F 0) - w979548 F.m' (E.w740982 F.v) (F.e 0)| ≤ E.sc.e * E.sc.T ^ 2 := by
  classical
  refine ⟨2, fun E w034648 F => ?_⟩
  have w009678 : 2 ≤ E.w229224 := w034648.1
  have hc : 1 ≤ E.w229224 := le_trans (by norm_num) w009678
  have hm' : 1 ≤ F.m' := le_trans F.w562341 F.w206267
  have w408410 : w354910.w662836 E.g F.m' (E.w740982 F.v) := fun τ => by
    obtain ⟨h1, h2, h3⟩ := F.w988617.2.2.2.1 τ
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (le_trans F.w206267 hk)⟩, h2, h3⟩
  have w630299 : w733139 E.w E.sc E.w229224 E.B F.m' (E.w740982 F.v) :=
    ⟨hm', F.w881334, E.g, E.w654594, E.w989337, w408410⟩
  have hte : ∀ j, w733139 E.w E.sc E.w229224 E.B F.m' (F.e j) := fun j =>
    ⟨hm', F.w881334, E.g, E.w654594, E.w989337, w205903.w608962 F j⟩
  have w190203 : w668408 E.w E.sc F.m' (F.S.N 0) := F.adm 0 (Nat.zero_le _)
  have w966046 : w369767 (F.X.X 0) := by
    have h := F.X.w536483 0 (Nat.zero_le _)
    have h1 := ((w250976.1 h).2.1)
    have h2 := (w250976.1 h1).1
    exact (w834876 (E := fun (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)))).1 h2 |>.1 ⟨0, by omega⟩
  have key : w530770 F.B (w392675 F 0) = w530770 F.B (E.ℛ.w293067 (F.e 0) (F.S.N 0) (F.X.X 0)) := by
    rcases Nat.eq_zero_or_pos F.r with hr | hr
    · have hS : F.S.r = 0 := F.r_eq.trans hr
      have w257099 : w392675 F 0 = 0 := by
        have : IsEmpty (Fin F.S.r) := by rw [hS]; infer_instance
        simp [w392675, w541013.w158919, Finset.univ_eq_empty, w381257]
      have he : F.e 0 = 0 := w205903.w001811 F (by omega)
      rw [w257099, he, E.ℛ.zero]
    · rw [w205903.w675895 F (k := 0) (w219224 := 0) hr (Or.inl rfl)]
      set w946805 : ∀ α : Option (w205903.Spec 0 F.S.r ⊕ Unit), w131897 → w778835 E.w.D (F.S.N (w205903.v585129 0 F.S.r α)) :=
        fun α => w205903.w491099 F 0 (w205903.v585129 0 F.S.r α) with w636690
      have w513829 : w369767 (fun o α => w946805 α o) := by
        have h3 := w205903.w044136 F hr
        have hp := w250976.1 h3
        have hN := w205903.w996089 F hr
        have hind := hp.2.2.mono (Y' := fun ω (γ : w205903.Spec 0 F.S.r ⊕ Unit) => w205903.w434347 F 0 γ ω)
          (w063112.w656511 _) (by
          intro ω ω' h
          have h1 : w205903.T₀ F 0 ω = w205903.T₀ F 0 ω' := congrArg Prod.fst h
          have h2 : F.X.X (0 + 1) ω = F.X.X (0 + 1) ω' := congrArg Prod.snd h
          funext γ
          beta_reduce
          rcases γ with (i | i) | ⟨⟩
          · exact i.elim0
          · rw [w205903.w480525]
            exact congrFun (congrArg Prod.snd h1) i
          · rw [w205903.w198746]
            exact h2)
        have w286148 := w250976.2 ⟨hp.1, hN, hind⟩
        have h := w063112.w523873 w286148
          (Equiv.piOptionEquivProd (β := fun α => w778835 E.w.D (F.S.N (w205903.v585129 0 F.S.r α)))).symm
        convert h using 2 with ω
        funext α
        cases α with
        | none =>
          simp only [w636690, w205903.w491099, w205903.v585129]
          rfl
        | some γ => rfl
      have hU : ∀ α, w369767 (w946805 α) := fun α => ((w834876 (E := w946805)).1 w513829).1 α
      have hadm : ∀ α, w668408 E.w E.sc F.m' (F.S.N (w205903.v585129 0 F.S.r α)) := fun α =>
        F.adm _ (w205903.w606565 F hr α)
      set y : ∀ α : Option (w205903.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        E.ℛ.w293067 (F.e (w205903.v585129 0 F.S.r α)) (F.S.N (w205903.v585129 0 F.S.r α)) (w946805 α) with hy
      set y' : ∀ α : Option (w205903.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        if α = none then F.B else 0 with hy'
      have w759730 : w946805 none = F.X.X 0 := by simp [w636690, w205903.w491099, w205903.v585129]
      have hB : F.B = w381257 Finset.univ y' := by
        rw [w883580.w531503 Finset.univ y' (j := none) (Finset.mem_univ _)]
        · simp [hy']
        · intro i _ hi; simp [hy', hi]
      have w328037 : ∀ α, w521195 (y α) := fun α => E.ℛ.w252960 (w946805 α) (hte _) (hadm α) (hU α)
      have w726112 : ∀ α, v050344 (w946805 α) (y α) := fun α => E.ℛ.fix (w946805 α) (hte _) (hadm α) (hU α)
      have hBN : w521195 F.B := E.ℛ.w252960 (F.X.X 0) w630299 w190203 w966046
      have w842139 : v050344 (w946805 none) F.B := by rw [w759730]; exact E.ℛ.fix (F.X.X 0) w630299 w190203 w966046
      have w046870 : ∀ α, w521195 (y' α) := fun α => by
        by_cases h : α = none
        · simp only [hy', h, if_true]; exact hBN
        · simp only [hy', h, if_false]; exact w887388 E.w
      have w859704 : ∀ α, v050344 (w946805 α) (y' α) := fun α => by
        by_cases h : α = none
        · subst h; simp only [hy', if_true]; exact w842139
        · simp only [hy', h, if_false]; exact w906725 E.w _
      have hsum := w920300.v476373.w862793 w513829 y' y w046870 w328037 w859704 w726112
      have w171491 : (w381257 Finset.univ fun α : Option (w205903.Spec 0 F.S.r ⊕ Unit) =>
          E.ℛ.w293067 (F.e (w205903.v585129 0 F.S.r α)) (F.S.N (w205903.v585129 0 F.S.r α))
            (w205903.w491099 F 0 (w205903.v585129 0 F.S.r α))) = w381257 Finset.univ y := rfl
      rw [w171491]
      conv_lhs => rw [hB]
      rw [hsum, Fintype.sum_option]
      have w220781 : ∑ a : w205903.Spec 0 F.S.r ⊕ Unit, w530770 (y' (some a)) (y (some a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp only [hy', Option.some_ne_none, if_false]
        exact w027492 _
      rw [w220781, add_zero]
      simp only [hy', if_true, hy]
      rw [w759730]
      rfl
  rw [key]
  exact w920300.v476373.w169249 (R := E.ℛ) hc w009678 w630299 (hte 0) w190203 w966046

end w920300.w541013.w346616.w732033

end
