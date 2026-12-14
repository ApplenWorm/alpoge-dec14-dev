module

public import P.M49084
public import P.M81318
public import P.M88676
public import P.M74183
public import P.M26091
public import P.M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w599604.w543356
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w513390 {E : w541013 L} (F : E.w168529) :
    w369767 fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => w873665 F j ω) := by
  have h := F.X.w536483 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → w778835 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → w778835 E.w.D F.S.w245590) ≃
      ((Fin F.S.r → w778835 E.w.D F.S.w245590) × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N j))) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => ((p.2.2, fun j => p.1 j - v349236.w785909.w249855 (F.S.N j) (p.2.2 j)), p.2.1)
      invFun := fun q => (fun j => q.1.2 j + v349236.w785909.w249855 (F.S.N j) (q.1.1 j), q.2, q.1.1)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨⟨a, b⟩, d⟩ := q
        simp }
  have h2 : w369767 (v908891 (fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => w873665 F j ω))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    w063112.w523873 h e
  exact w369767.v206528 h2

theorem w364285 {E : w541013 L} (F : E.w168529) (j : ℕ) : E.P ^ F.r ∣ F.S.N j := by
  rw [← F.w451127, ← F.r_eq]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _

theorem w779984 {E : w541013 L} (F : E.w168529) (j : Fin F.S.r) (ω : w131897) :
    E.v163401 F.r (F.X.X' j) ω = (fun c => (((w873665 F j ω c).val : ℕ) : ZMod (E.P ^ F.r))) +
      E.v163401 F.r (fun ω => F.X.U ω j) ω := by
  have d := w364285 F j
  funext c
  rw [Pi.add_apply, w134786.w662881, w134786.w662881, w134786.w387005 d,
    w134786.w387005 d]
  simp only [w873665, v349236.w785909.w249855, Pi.sub_apply, map_sub, map_natCast, sub_add_cancel]

theorem w059889 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    ∃ Ê : Fin F.S.r → w131897 → w778835 E.w.D (E.P ^ F.r),
      w369767 (fun ω => ((fun j => Ê j ω), fun j : Fin F.S.r => w873665 F j ω)) ∧
        ∀ j, v780494 (fun ω => Ê j ω ≠ E.v163401 F.r (F.X.X' j) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := w541013.w521092 (L := L)
  refine ⟨c, fun E hE F => ?_⟩
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.w654244
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.w899016 P hP
    linarith [(E.sc.w694196 P hP).2]
  have hq : ∀ _ : Fin F.S.r, E.P ^ F.r * E.Υ ^ 2 ≤ F.S.w245590 := by
    intro _
    have h1 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hY
    have h0 : (0 : ℝ) ≤ (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by positivity
    have h2 := F.w883062
    have h3 : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.w245590 := by
      push_cast
      nlinarith
    exact_mod_cast h3
  obtain ⟨Û, w434378, hpr⟩ := hc E hE (ι := Fin F.S.r) (Γ := (j : Fin F.S.r) → w778835 E.w.D (F.S.N j)) F.r
    (fun _ => F.S.w245590) (fun j ω => F.X.U ω j) (fun ω j => w873665 F j ω) (w513390 F) hq
  let κ : ((j : Fin F.S.r) → w778835 E.w.D (F.S.N j)) → Fin F.S.r → w778835 E.w.D (E.P ^ F.r) :=
    fun z j c => (((z j c).val : ℕ) : ZMod (E.P ^ F.r))
  refine ⟨fun j ω => Û j ω + κ (fun i => w873665 F i ω) j, ?_, fun j => ?_⟩
  · exact w369767.w153800 w434378 κ
  · refine (v724198.w344807 fun ω hω => ?_).trans ((hpr j).trans ?_)
    · intro h
      apply hω
      rw [w779984, ← h]
      exact add_comm _ _
    · linarith [E.sc.w282656]

end w920300.w541013.w262893.w599604.w543356

end
