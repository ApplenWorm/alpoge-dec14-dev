module

public import P.M45825
public import P.M42479
public import P.M59972

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w566687

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem v993887 (E : w541013 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (w683382 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q)
    (w698149 : ι → w131897 → w778835 E.w.D q') (w568087 : ℕ) (hF : E.w820842 w568087 w683382 m q q' X w698149) :
    w369767 (fun o => ((fun b => w698149 b o), fun k => E.w377375 w683382 X w698149 k o)) ∧
    ∀ k : κ, w704569 (X k) (v908891 (w698149 (w683382 k)) (E.w377375 w683382 X w698149 k)) ∧
      v780494 (fun o => E.w.w623945 1 (X k) o ≠ E.w.w623945 1 (w698149 (w683382 k)) o + E.w.w623945 1 (E.w377375 w683382 X w698149 k) o) ≤
        E.sc.τ / 32 ∧
      ∀ r : ℕ, v780494 (fun o => E.v163401 r (X k) o ≠ E.v163401 r (w698149 (w683382 k)) o + E.v163401 r (E.w377375 w683382 X w698149 k) o) ≤
        E.sc.τ / 32 := by
  obtain ⟨-, -, hU, -, -, -, -, -, -, w877104, -, -⟩ := hF
  have hA : ∀ k o, E.w377375 w683382 X w698149 k o =
      X k o + w909024 (E.w.v072991 1) q (-w136914 (E.w.v072991 1) (w698149 (w683382 k) o)) := fun _ _ => rfl
  refine ⟨?_, fun k => ?_⟩
  ·
    let s : (ι → w778835 E.w.D q') → κ → w778835 E.w.D q :=
      fun w698452 k => w909024 (E.w.v072991 1) q (-w136914 (E.w.v072991 1) (w698452 (w683382 k)))
    let e : (κ → w778835 E.w.D q) × (ι → w778835 E.w.D q') ≃ (ι → w778835 E.w.D q') × (κ → w778835 E.w.D q) :=
      { toFun := fun p => (p.2, p.1 + s p.2)
        invFun := fun p => (p.2 - s p.1, p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact w063112.w523873 hU e
  · have w286148 : w369767 (v908891 (X k) (w698149 (w683382 k))) := by
      have h := w063112.w523873 hU
        ((Equiv.prodCongr (Equiv.piSplitAt k fun _ => w778835 E.w.D q)
          (Equiv.piSplitAt (w683382 k) fun _ => w778835 E.w.D q')).trans (Equiv.prodProdProdComm _ _ _ _))
      exact w063112.w812984 h
    have hB : ∀ c : w778835 E.w.D q', w154501 (E.w.v072991 1) ((fun c => -w136914 (E.w.v072991 1) c) c) ≤ q' := by
      intro c
      have h := w861661 (E.w.v072991 1) c
      have he : w154501 (E.w.v072991 1) (-w136914 (E.w.v072991 1) c) = w154501 (E.w.v072991 1) (w136914 (E.w.v072991 1) c) := by
        unfold w154501; simp
      simp only [he]
      omega
    obtain ⟨-, hpr⟩ := w920300.v476373.w083247 (X k) (w698149 (w683382 k)) w286148 (fun c => -w136914 (E.w.v072991 1) c) hB
    have w000881 : v780494 (fun o => E.w.w623945 1 (X k) o ≠ E.w.w623945 1 (w698149 (w683382 k)) o + E.w.w623945 1 (E.w377375 w683382 X w698149 k) o) =
        v780494 (fun o => E.w.w623945 1 (E.w.w425505 1 (X k) ((fun c => -w136914 (E.w.v072991 1) c) ∘ w698149 (w683382 k))) o ≠
          E.w.w623945 1 (X k) o + (fun c => -w136914 (E.w.v072991 1) c) (w698149 (w683382 k) o)) := by
      refine w063112.w262259 fun o => ?_
      change _ ≠ _ ↔ E.w.w623945 1 (E.w377375 w683382 X w698149 k) o ≠ _
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    have w190203 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have w700477 : (Fintype.card E.w.D : ℝ) * q' / q ≤ E.sc.τ / 32 := by
      rw [div_le_iff₀ w190203]; linarith
    have w171797 := w000881 ▸ hpr.trans w700477
    refine ⟨?_, w171797, fun r => ?_⟩
    · intro ω ω' h
      have h1 : w698149 (w683382 k) ω = w698149 (w683382 k) ω' := congrArg Prod.fst h
      have h2 : E.w377375 w683382 X w698149 k ω = E.w377375 w683382 X w698149 k ω' := congrArg Prod.snd h
      have key : ∀ o, X k o = E.w377375 w683382 X w698149 k o - w909024 (E.w.v072991 1) q (-w136914 (E.w.v072991 1) (w698149 (w683382 k) o)) :=
        fun o => by rw [hA, add_sub_cancel_right]
      rw [key ω, key ω', h2, h1]
    · refine le_trans (w357961.w080701.v724198.w344807 ?_) w171797
      intro o h h'
      apply h
      show w909024 (E.w.v072991 1) (E.P ^ r) (E.w.w623945 1 (X k) o) =
        w909024 (E.w.v072991 1) (E.P ^ r) (E.w.w623945 1 (w698149 (w683382 k)) o) +
          w909024 (E.w.v072991 1) (E.P ^ r) (E.w.w623945 1 (E.w377375 w683382 X w698149 k) o)
      rw [h', w575385]

end w920300.w566687

end
