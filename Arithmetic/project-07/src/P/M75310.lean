module

public import P.M59167

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w125863

open Polynomial w621536 w526214 w954733 w584400 w525921 Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)

theorem w656315 {α : Type} (s : Finset α) (G : α → Fin (𝓑.m + 1) → P.L[X]) :
    v248192 𝓑 Y.y (fun l => ∑ p ∈ s, G p l) = ∑ p ∈ s, v248192 𝓑 Y.y (G p) := by
  simp only [v248192, map_sum, sum_mul]
  exact sum_comm

theorem w211839 (p : 𝓑.v185394 ⊕ ι) : Y.v901826 p ≠ 0 := by
  rw [w615306]; exact w765690 Y (X_sub_C_ne_zero _)

def w236494 (p : 𝓑.v185394 ⊕ ι) : P.L := P.x p 𝓑.t

def v668546 (r : 𝓑.v185394 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (p : 𝓑.v185394 ⊕ ι) : P.L := r p * P.x p (𝓑.dual l)

theorem w332375 (r : 𝓑.v185394 ⊕ ι →₀ P.L) :
    aeval (Y.y 𝓑.t) (w168596 r.support (w236494 (P := P))) * (r.sum fun p c => c • Y.kernel p) =
      v248192 𝓑 Y.y (fun l => v736259 r.support (w236494 (P := P)) (v668546 r l)) := by
  simp only [v736259, w656315, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have e1 : (fun l => C (v668546 r l p) * w469924 r.support (w236494 (P := P)) p) =
      fun l => w469924 r.support (w236494 (P := P)) p * (C (r p) * C (P.x p (𝓑.dual l))) := by
    funext l; rw [v668546, map_mul]; ring
  rw [e1, w182032, w999788, ← w117513 _ _ hp, map_mul, w937771, w236494, ← w615306]
  change _ = _ * (_ * w310061 Y p)
  rw [Algebra.smul_def]
  field_simp [w211839 Y p]

theorem w880877 (r : 𝓑.v185394 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (j : Fin (𝓑.d l - 1)) :
    (r.sum fun p c => c • v821038 P p) ⟨l, j⟩ = v902823 r.support (w236494 (P := P)) (v668546 r l) j := by
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v902823, v668546, w236494, v821038, v354052.s,
    map_mul, map_pow]
  exact sum_congr rfl fun p _ => by ring

theorem w369380 (r : 𝓑.v185394 ⊕ ι →₀ P.L) : (r.sum fun p c => c • v821038 P p) = 0 ↔
    ∀ l j, j + 1 < 𝓑.d l → v902823 r.support (w236494 (P := P)) (v668546 r l) j = 0 := by
  constructor
  · intro h l j hj
    have := congrFun h ⟨l, ⟨j, by omega⟩⟩
    rwa [w880877] at this
  · intro h
    funext ⟨l, j⟩
    rw [w880877]
    exact h l j (by have := j.2; omega)

theorem w996533 (r : 𝓑.v185394 ⊕ ι →₀ P.L) : w168596 r.support (w236494 (P := P)) ≠ 0 :=
  (w315445 _ _).ne_zero

theorem w136152 (r : 𝓑.v185394 ⊕ ι →₀ P.L) :
    (r.sum fun p c => c • Y.kernel p) ∈ w260266 Y ↔ (r.sum fun p c => c • v821038 P p) = 0 := by
  rw [w369380]
  set w369169 := w168596 r.support (w236494 (P := P))
  have w795580 : w369169.natDegree = r.support.card := w203761 _ _
  constructor
  · rintro ⟨Q, hQ, c, hc, w403273⟩ l j hj
    refine w751422 _ _ _ _ ?_ j hj
    have e : v248192 𝓑 Y.y (fun l => w369169 * c l) =
        v248192 𝓑 Y.y (fun l => Q * v736259 r.support (w236494 (P := P)) (v668546 r l)) := by
      rw [w182032, w182032, ← w332375, ← w403273]; ring
    have hl := congrFun (w462493 Y e) l
    have hf := (hc l).v731108 w369169
    rw [hl] at hf
    exact w077896.v079592 hQ (hf.mono le_rfl (by omega))
  · intro h
    refine ⟨w369169, w996533 r, _, fun l => ?_, w332375 Y r⟩
    rw [w795580]
    exact w717148 _ _ _ _ (h l)

theorem w077087 (r : 𝓑.v185394 ⊕ ι →₀ P.L) {h : Y.E} (hB : h ∈ w708171 Y)
    (hinf : (r.sum fun p c => c • Y.kernel p) + h ∈ w260266 Y) : ∃ c, algebraMap P.L Y.E c = h := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨Q, hQ, c, hc, w403273⟩ := hinf
  set w369169 := w168596 r.support (w236494 (P := P))
  set F := fun l => v736259 r.support (w236494 (P := P)) (v668546 r l)
  have w795580 : w369169.natDegree = r.support.card := w203761 _ _
  have e : v248192 𝓑 Y.y (fun l => w369169 * c l) = v248192 𝓑 Y.y (fun l => Q * (F l + w369169 * b l)) := by
    have e2 : (fun l => Q * (F l + w369169 * b l)) = (fun l => Q * F l) + fun l => Q * (w369169 * b l) := by
      funext l; simp [mul_add]
    rw [e2, w952185, w182032, w182032, w182032, w182032, ← w332375,
      ← w403273, show w168596 r.support (w236494 (P := P)) = w369169 from rfl]
    ring
  have w604799 : ∀ l, w077896 (F l + w369169 * b l) (𝓑.d l) r.support.card := by
    intro l
    have hl := congrFun (w462493 Y e) l
    have hf := (hc l).v731108 w369169
    rw [hl] at hf
    exact w077896.v079592 hQ (hf.mono le_rfl (by omega))
  have hb : ∀ l, b l ≠ 0 → 𝓑.d l = 0 ∧ (b l).natDegree = 0 := by
    intro l hbl
    have hPb : (w369169 * b l).natDegree = r.support.card + (b l).natDegree := by
      rw [natDegree_mul (w996533 r) hbl, w795580]
    have hsum : (F l + w369169 * b l).natDegree = r.support.card + (b l).natDegree ∧ F l + w369169 * b l ≠ 0 := by
      rcases w140600 r.support (w236494 (P := P)) (v668546 r l) with h0 | h0
      · change F l = 0 at h0
        rw [h0, zero_add]
        exact ⟨hPb, mul_ne_zero (w996533 r) hbl⟩
      · have hlt : (F l).natDegree < (w369169 * b l).natDegree := by rw [hPb]; change (F l).natDegree + 1 ≤ _ at h0; omega
        refine ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt,    hPb], fun h1 => ?_⟩
        have := natDegree_add_eq_right_of_natDegree_lt hlt
        rw [h1, natDegree_zero, hPb] at this
        have hpos : 0 < (F l).natDegree + 1 := by omega
        omega
    rcases w604799 l with h1 | h1
    · exact absurd h1 hsum.2
    · rw [hsum.1] at h1; omega
  have w055743 : ∀ l, l ≠ 0 → b l = 0 := fun l hl => by
    by_contra h'
    exact (𝓑.d_pos l hl).ne' (hb l h').1
  refine ⟨(b 0).coeff 0, (w352870 𝓑 Y.y _).symm.trans ?_⟩
  congr 1
  funext l
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl]
    rcases eq_or_ne (b 0) 0 with h0 | h0
    · rw [h0]; simp
    · exact (eq_C_of_natDegree_eq_zero (hb 0 h0).2).symm
  · rw [if_neg hl, w055743 l hl]

end w125863
end w387988.w897473
