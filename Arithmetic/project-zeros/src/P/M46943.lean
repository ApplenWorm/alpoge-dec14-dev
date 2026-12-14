module

public import P.M87576
public import P.M03134
public import P.M42866
public import P.M62551
public import P.M44888
public import P.M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458.w625313
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w714312 {M : ℕ} (n746359 w523663 : ℕ) : Option (Fin M) → ℕ
  | none => n746359
  | some _ => w523663

instance w894017 {M n746359 w523663 : ℕ} [NeZero n746359] [NeZero w523663] :
    ∀ i : Option (Fin M), NeZero (w714312 (M := M) n746359 w523663 i)
  | none => ‹_›
  | some _ => ‹_›

def w289632 {D : Type} {M n746359 w523663 : ℕ} (U : w131897 → w778835 D n746359) (T : Fin M → w131897 → w778835 D w523663) :
    ∀ i : Option (Fin M), w131897 → w778835 D (w714312 n746359 w523663 i)
  | none => U
  | some k => T k

def w321380 (D : Type) (M n746359 w523663 : ℕ) :
    (w778835 D n746359 × (Fin M → w778835 D w523663)) ≃ ∀ i : Option (Fin M), w778835 D (w714312 n746359 w523663 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

def w659999 {M : ℕ} (a b : w354910 L) : Option (Fin M) → w354910 L
  | none => a
  | some _ => b

theorem w264494 (hH : v690086.w416668 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : w131897 → w778835 E.w.D F.q,
      w369767 (fun ω => (X₀ ω, fun k => F.w220291 k ω)) →
      v721114 E.w.toExt E.sc.T F.w660904 ∧ v721114 E.w.toExt E.sc.T (w244122 F) ∧
        dist (E.w306712 (E.ℛ.w293067 F.v116123 F.q X₀ ⊞₂ w244122 F)) v887503.o ≤ E.A * E.sc.T := by
  intro κ
  obtain ⟨c₁, h₁⟩ := w920300.w192360.w033484 (L := L) (κ + 1)
  obtain ⟨c₂, h₂⟩ := w920300.w541013.w641658 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM X₀ hU => ?_⟩
  classical
  haveI := F.hq
  haveI := F.hq₁
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨w604799, -⟩ := h₂ E (hE.mono (le_max_right _ _)) F
  have w971534 : E.w323743 F.m F.y F.q₁ := w604799 F.y (by simp) F.q₁ (by simp)
  have fs : E.w323743 F.m F.s F.q₁ := w604799 F.s (by simp) F.q₁ (by simp)
  have w001209 : E.w323743 F.m F.v116123 F.q := w604799 F.v116123 (by simp) F.q (by simp)
  let w689064 : ∀ i, w131897 → w778835 E.w.D (w714312 F.q F.q₁ i) := w289632 X₀ F.w220291
  have w513829 : w369767 fun ω i => w689064 i ω := by
    have h' := w523873 hU (w321380 E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := w834876.1 w513829
  have w610489 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have hp : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ w081952
  have w476979 : (F.M : ℝ) ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hM1 : (F.M : ℝ) + 1 ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have w889731 : (Fintype.card Empty : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_empty, Nat.cast_zero]; positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, w381257 Finset.univ u = 0 := fun u => by
    rw [Finset.univ_eq_empty]; exact w883580.w199003 u
  have w215328 : ∀ a : w354910 L, E.w323743 F.m a F.q₁ →
      v721114 E.w.toExt E.sc.T (w381257 Finset.univ fun k => E.ℛ.w293067 a F.q₁ (F.w220291 k)) := by
    intro a ha
    have ht := h₁ E w371426 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.w220291 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 0) (by rw [Fintype.card_fin]; exact w476979) w889731 (fun _ => ha)
      (fun k => hX'.1 (some k)) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simpa only [one_smul, h0, w360789] using ht.1
  have hfo : ∀ i, E.w323743 F.m (w659999 (M := F.M) F.v116123 F.s i) (w714312 F.q F.q₁ i) := by
    intro i
    rcases i with _ | _
    · exact w001209
    · exact fs
  have w000344 := h₁ E w371426 (ν := Option (Fin F.M)) (μ := Empty) F.m (w659999 F.v116123 F.s) (w714312 F.q F.q₁) w689064
    (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; exact hM1) w889731 hfo hX'.1
    (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have hx : ∀ i, w521195 (E.ℛ.w293067 (w659999 F.v116123 F.s i) (w714312 F.q F.q₁ i) (w689064 i)) ∧
      v050344 (w689064 i) (E.ℛ.w293067 (w659999 F.v116123 F.s i) (w714312 F.q F.q₁ i) (w689064 i)) := by
    intro i
    have hTm : w733139 E.w E.sc E.w229224 E.B F.m (w659999 F.v116123 F.s i) :=
      ⟨(hfo i).1, (hfo i).2.1, E.g, E.w654594, E.w989337, (hfo i).2.2.2.1⟩
    exact ⟨E.ℛ.w252960 (w689064 i) hTm (hfo i).2.2.2.2 (hX'.1 i), E.ℛ.fix (w689064 i) hTm (hfo i).2.2.2.2 (hX'.1 i)⟩
  haveI : E.w.W.IsDense := E.w.tov166225.w175832
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hX'.2 hx
  have huniv : (Finset.univ : Finset (Option (Fin F.M))) =
      insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; rcases i with _ | _ <;> simp
  have hsum : w381257 Finset.univ (fun i => E.ℛ.w293067 (w659999 F.v116123 F.s i) (w714312 F.q F.q₁ i) (w689064 i)) =
      E.ℛ.w293067 F.v116123 F.q X₀ ⊞₂ w244122 F := by
    rw [huniv, w665105 w209780 (by simp) (fun i _ => hmem i),
      w883580.w900014 w209780 _ _ (fun i _ => hmem i)]
    rfl
  have w578794 : v721114 E.w.toExt E.sc.T (E.ℛ.w293067 F.v116123 F.q X₀ ⊞₂ w244122 F) := by
    rw [← hsum]
    simpa only [one_smul, h0, w360789] using w000344.1
  refine ⟨w215328 F.y w971534, w215328 F.s fs, ?_⟩
  refine le_trans (le_of_eq (E.S.v485645.w128974 _)) ?_
  refine (w560912.w257955 E.S.v485645.w136977 _).trans ?_
  rw [w889675]
  exact mul_le_mul_of_nonneg_left w578794.2 (NNReal.coe_nonneg _)

end w920300.w541013.w415458.w625313

end
