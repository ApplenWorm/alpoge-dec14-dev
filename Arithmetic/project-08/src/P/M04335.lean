module
public import P.M35996
public import P.M11075
public import P.M05815
public import P.M13081
public import P.M12963
public import P.M57725
public import P.M17922
public import P.M81790
public import P.M68280
public import P.M40583
public import P.M54372
public import P.M40267
public import P.M38096
public import P.M64723
public import P.M10092

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

theorem w882487 (facts : w302933) (smooth : w394520) (w382262 : w389901)
    (trace : w187995) (G G' : ℕ → ℕ) (hG : w767388 G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    (w054166 G → w194875 (G' 0) ∧ w284652 G' ∧ w713787 G') ∧
      (w607234 G → w089154 G') ∧ (w174758 G → w145467 G') := by
  obtain ⟨-, -, -, w453135, -, -, -, hlift, -, -, -⟩ := w174552 G hG
  have hGG' : ∀ i ≤ 3, ∀ b, G^[99 ^ i] b ≤ G' b := fun i hi b =>
    (w453135 _ _ b b (Nat.pow_le_pow_right (by norm_num) hi) le_rfl).trans (hG' b)
  have lift : ∀ i, i + 1 ≤ 3 → Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(hlift i (i + 1) (by omega)).1, fun b => ((hlift i (i + 1) (by omega)).2 b).trans (hGG' (i + 1) hi b)⟩
  have lift₀ : Lift G G' := by have h := lift 0 (by norm_num); rwa [pow_zero, Function.iterate_one] at h
  have w135209 : Lift G^[99] G' := by have h := lift 1 (by norm_num); rwa [pow_one] at h
  have w887976 : Lift G^[99] G^[99 ^ 2] := by have h := hlift 1 2 (by norm_num); rwa [pow_one] at h
  have le₁ : ∀ b, G b ≤ G^[99] b := fun b => by
    have h := w453135 1 99 b b (by norm_num) le_rfl; rwa [Function.iterate_one] at h
  have w707247 : w171614 G^[99] := facts G G^[99] ⟨hG, fun b => le_rfl⟩
  have sum := w493569 w443781 w370733 w666035
  refine ⟨fun hF => ?_, fun hS => w030977 w370733 w666035 sum G^[99] G' w135209 w707247
    (w822867 hS le₁), fun hP => w997815 w189878 (w408373 smooth w382262 trace) G G'
    lift₀ hP⟩
  have weak := w906737 w370733 w666035 sum G^[99] G' w135209 w707247 (w479327 hF le₁)
  exact ⟨weak.1, weak.2, w811664 _ G' (lift 2 (by norm_num)) (w660338 G^[99] _ w887976
    (w206494 G G^[99] ⟨hG, fun b => le_rfl⟩) (w479327 hF le₁))⟩

private theorem w023544 {G G' : ℕ → ℕ} (hG : w767388 G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    Lift G^[99] G' ∧ ∀ b, G b ≤ G^[99] b := by
  obtain ⟨-, -, -, w453135, -, -, -, hlift, -, -, -⟩ := w174552 G hG
  have h := hlift 1 2 (by norm_num)
  rw [pow_one] at h
  refine ⟨⟨h.1, fun b => (h.2 b).trans ((w453135 _ _ b b (by norm_num) le_rfl).trans (hG' b))⟩, fun b => ?_⟩
  have h' := w453135 1 99 b b (by norm_num) le_rfl
  rwa [Function.iterate_one] at h'

theorem w289309 (facts : w302933) (G G' : ℕ → ℕ) (hG : w767388 G)
    (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) (hF : w054166 G) : w118381 G' :=
  w330105 w370733 w666035
    (w493569 w443781 w370733 w666035) G^[99] G' (w023544 hG hG').1
    (facts G G^[99] ⟨hG, fun b => le_rfl⟩) (w479327 hF (w023544 hG hG').2)

theorem w194246 (facts : w302933) (smooth : w394520) (w382262 : w389901)
    (trace : w187995) : w602133 := by
  intro G G' w513829
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, -⟩ := w174552 G w513829.1
  exact w882487 facts smooth w382262 trace G G' w513829.1 fun b =>
    (hle 3 (by norm_num) b).trans (by have h := w513829.2 b; rwa [Function.iterate_one] at h)

theorem w086730 (facts : w302933) (smooth : w394520) (w382262 : w389901)
    (trace : w187995) (G : ℕ → ℕ) (hG : w767388 G) (hc : Computable G) :
    ∃ G' : ℕ → ℕ, Computable G' ∧
      (w054166 G → w194875 (G' 0) ∧ w284652 G' ∧ w713787 G' ∧ w118381 G') ∧
        (w607234 G → w089154 G') ∧ (w174758 G → w145467 G') := by
  obtain ⟨h₁, h₂, h₃⟩ := w882487 facts smooth w382262 trace G G^[99 ^ 3] hG fun b => le_rfl
  refine ⟨G^[99 ^ 3], ?_, fun hF => ⟨(h₁ hF).1, (h₁ hF).2.1, (h₁ hF).2.2,
    w289309 facts G _ hG (fun _ => le_rfl) hF⟩, h₂, h₃⟩
  induction 99 ^ 3 with
  | zero => exact Computable.id
  | succ n ih => exact (hc.comp ih).of_eq fun b => (Function.iterate_succ_apply' G n b).symm

end w387988.Integral
