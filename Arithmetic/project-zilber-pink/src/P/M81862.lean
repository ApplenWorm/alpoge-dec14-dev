module

public import P.M99299
public import P.M95702
public import P.M41177
public import P.M86677

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w904492

variable {K : Type} [Field K] {M : w322504.{0} K}

open Classical in
def w763850 (g : Matrix (Fin 2) (Fin 2) K) : OnePoint K :=
  if g 0 0 = 0 then OnePoint.infty else OnePoint.some (-(g 0 1) / g 0 0)

theorem w868501 (g : Matrix (Fin 2) (Fin 2) K) :
    g 0 0 * (v749107 (w763850 g)).1 + g 0 1 * (v749107 (w763850 g)).2 = 0 := by
  unfold w763850
  by_cases h : g 0 0 = 0
  · rw [if_pos h]
    simp [v749107, h]
  · rw [if_neg h]
    simp only [v749107, OnePoint.elim_some]
    field_simp
    ring

private theorem w420380 (s : OnePoint K) : v749107 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [v749107]
  | coe a => simp [v749107]

theorem w139152 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∃ a : K, w004295 (w763850 g) 0 = a • g 0 := by
  unfold w763850
  by_cases h : g 0 0 = 0
  · have w254759 : g 0 1 ≠ 0 := by
      intro h1
      apply hg
      rw [Matrix.det_fin_two, h, h1]
      ring
    refine ⟨(g 0 1)⁻¹, ?_⟩
    rw [if_pos h]
    ext j
    fin_cases j <;> simp [w004295, h, w254759]
  · refine ⟨(g 0 0)⁻¹, ?_⟩
    rw [if_neg h]
    ext j
    fin_cases j <;> simp [w004295, h] <;> field_simp

theorem w412434 {k : ℕ} (D : v999155 M k) : Function.Injective fun v => w763850 (D.g v) := by
  intro v w hvw
  by_contra w713276
  apply D.w560302 w713276
  have h1 := w868501 (D.g v)
  have h2 := w868501 (D.g w)
  simp only at hvw
  rw [← hvw] at h2
  have w167635 := w420380 (w763850 (D.g v))
  have e1 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (v749107 (w763850 (D.g v))).1 = 0 := by
    linear_combination D.g w 0 1 * h1 - D.g v 0 1 * h2
  have e2 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (v749107 (w763850 (D.g v))).2 = 0 := by
    linear_combination D.g v 0 0 * h2 - D.g w 0 0 * h1
  by_cases hp1 : (v749107 (w763850 (D.g v))).1 = 0
  · have hp2 : (v749107 (w763850 (D.g v))).2 ≠ 0 := fun h => w167635 (Prod.ext hp1 h)
    have := (mul_eq_zero.1 e2).resolve_right hp2
    linear_combination this
  · have := (mul_eq_zero.1 e1).resolve_right hp1
    linear_combination this

theorem w090837 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.v748064 (w004295 (w763850 g)) z = c.v748064 g z := by
  obtain ⟨a, ha⟩ := w139152 hg
  have hg' : (w004295 (w763850 g)).det ≠ 0 := by
    rw [w554659]
    exact one_ne_zero
  have w424931 : ∀ t, (c.step t).v748064 (w004295 (w763850 g)) z = (c.step t).v748064 g z := fun t =>
    w657597.w649538 hg (c.step t) hg' ha z
  simp only [w569116.v748064, w424931]

theorem v833934 (Λ : w143928 K) (s : OnePoint K) : Λ.v485831 0 s = s := by
  induction s using OnePoint.rec <;> rfl

theorem w160887 {c c' : w569116 M} (h : c.step = c'.step) : c = c' := by
  cases c
  cases c'
  simp only at h
  subst h
  rfl

end w883580
