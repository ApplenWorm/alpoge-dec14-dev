import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Matrix

namespace w724239

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {s : ℕ}

def w875672 (b : w267866 L t) (w : Fin s → Ω) : ℝ≥0 := Finset.univ.sup fun a => b.1 (w a)

theorem v719382 (a : Fin s → Ω) : (∑ i, a i • (Pi.single i 1 : Fin s → Ω)) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem w202349 (b : w267866 L t) :
    w430315 b.1 (w875672 b) (fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) := by
  intro a
  rw [v719382]
  rfl

theorem w720343 : Submodule.span Ω (Set.range fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) = ⊤ := by
  have h := (Pi.basisFun Ω (Fin s)).span_eq
  convert h using 3
  funext i
  exact (Pi.basisFun_apply Ω (Fin s) i).symm

theorem w827512 : w092911 (w875672 (L := L) (t := t) (s := s)) (⊤ : Submodule Ω (Fin s → Ω)) := by
  refine ⟨fun b => ⟨s, _, w720343, w202349 b⟩, v752461.v906890, s, _, w720343, ?_,
    ⟨1, one_ne_zero, fun b _ => w202349 b⟩⟩
  intro γ b b' hm a
  rw [v719382, v719382]
  exact Finset.sup_congr rfl fun j _ => hm (a j)

theorem w631613 (w544947 : w476863 L t) {v : Fin s → Ω} (h0 : v ≠ 0) (hs : v114827 fun b : w267866 L t => w553964 (w875672 b v)) : w525959 (w875672 (L := L) (t := t)) v ≤ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by simpa using Function.ne_iff.1 h0
  obtain ⟨hsa, w960052⟩ := w544947.product (v a) ha
  have hle : (fun b : w267866 L t => w553964 (w875672 b v)) ≤ fun b => w553964 (b.1 (v a)) := fun b =>
    w599189 (zero_lt_iff.2 ((map_ne_zero b.1).2 ha))
      (Finset.le_sup (f := fun a => b.1 (v a)) (Finset.mem_univ a))
  have := w544947.w327158.mono w544947.both hs hsa hle
  unfold w525959
  linarith

theorem w812521 (k : w032377) (hB : v696127 L t) {U : Submodule Ω (Fin s → Ω)} :
    w180682 (w875672 (L := L) (t := t)) U ≤ 0 := by
  have w544947 := k.w453110 hB
  have dl := k.w246212.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hU : w092911 w875672 U := dl.sub _ ⊤ U w827512 le_top
  by_cases hb : U = ⊥
  · subst hb
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω (Fin s → Ω)))) := by
      rw [finrank_bot]
      infer_instance
    have h1 : ∀ b : w267866 L t, w553964 (w907786 Ω (w875672 b) (v929462 (⊥ : Submodule Ω (Fin s → Ω)))) = 0 := fun b => by
      simp [w907786, w094607]
    unfold w180682
    simp only [h1]
    exact (w544947.w327158.v665726).le
  have : FiniteDimensional Ω U := inferInstance
  have hn : (0 : ℝ) < finrank Ω U := by
    have := (Submodule.finrank_eq_zero (S := U)).not.2 hb
    positivity
  have key : ∀ ε : ℝ, 0 < ε → w180682 (w875672 (L := L) (t := t)) U / finrank Ω U - ε ≤ 0 := fun ε hε => by
    obtain ⟨v, w573381, h0, hle⟩ := dl.small _ U ε hU hb hε
    exact hle.trans (w631613 w544947 h0 (dl.line _ U v hU w573381 h0).1)
  have hq : w180682 (w875672 (L := L) (t := t)) U / finrank Ω U ≤ 0 := by
    by_contra h
    push Not at h
    have := key _ (half_pos h)
    linarith
  have := (div_le_iff₀ hn).1 hq
  linarith

end w724239

open w724239 in
theorem w865705 : w690350 := by
  intro k w189319 L Ω _ _ _ t hB r ν hν s Ξ U hU
  have w544947 := k.w453110 hB
  have dl := k.w246212.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  obtain ⟨w165505, w983679, -⟩ := w189319 L Ω t hB r ν hν s Ξ
  set f := Ξ.mulVecLin with hf
  set w838454 : w267866 L t → (Fin r → Ω) → ℝ≥0 := fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)
    with w943540
  set U' := U.comap f with w636036
  have w492985 : U'.map f = U := Submodule.map_comap_eq_of_le (by simpa [Submodule.map_top] using hU)
  have w239550 : w092911 ν U' := dl.sub _ ⊤ U' hν le_top
  have w738448 : w092911 w838454 U' := dl.sub _ ⊤ U' w165505 le_top
  have h1 : w180682 (fun b => v687809 (ν b) f ⊤) U = w180682 (fun b => v687809 (ν b) f U') U := by
    refine w986376 fun b y hy => ?_
    unfold v687809
    congr 1
    ext x
    constructor
    · rintro ⟨v, -, w573381, rfl⟩
      exact ⟨v, show f v ∈ U from w573381 ▸ hy, w573381, rfl⟩
    · rintro ⟨v, -, w573381, rfl⟩
      exact ⟨v, trivial, w573381, rfl⟩
  have h2 := (dl.w720259 ν f U' w239550).2
  rw [w492985] at h2
  have h3 := dl.map_le w838454 w875672 f U' (fun _ => 1) w738448 (w492985 ▸ (k.w246212.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)).sub _ ⊤ U w827512 le_top)
    (fun _ => one_pos) (by simp only [w094607]; exact w702783)
    (fun b v _ => by
      rw [one_mul]
      exact le_sup_right (a := ν b v))
  have hm1 : v463997 (fun _ : w267866 L t => w553964 1) = 0 := by
    simp only [w094607]
    exact w544947.w327158.v665726
  rw [hm1, mul_zero, add_zero, w492985] at h3
  have h4 := w812521 (L := L) (t := t) k hB (U := U)
  have h5 : w180682 w838454 (U' ⊓ LinearMap.ker f) = w180682 ν (U' ⊓ LinearMap.ker f) := by
    refine w986376 fun b v w573381 => ?_
    have w961853 : Ξ *ᵥ v = 0 := by simpa [hf] using w573381.2
    simp [w943540, w961853]
  obtain ⟨w361782, hde⟩ := dl.drop_eq ν w838454 U' w239550 w738448
  have w911673 : (fun b => drop (ν b) (w838454 b) U') ≤ w630835 ν Ξ := fun b => by
    have := (k.w246212.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).w028512 (w838454 b) (ν b) ⊤ U' 1
      (w165505.1 b) (hν.1 b) le_top one_pos fun v _ => by
        rw [one_mul]
        exact le_sup_left
    rw [w094607, mul_zero, sub_zero] at this
    show drop (ν b) (w838454 b) U' ≤ drop (ν b) (w838454 b) ⊤
    unfold drop at this ⊢
    linarith
  have h7 := w544947.w327158.mono w544947.both w361782 w983679 w911673
  rw [h1, h2]
  linarith


end w439130.w893729.v024315
