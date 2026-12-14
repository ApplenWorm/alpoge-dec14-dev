module
public import P.M49581
public import P.M47497
import P.M18360

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492
namespace w942256
open v747052 v747052.Sub
variable {K : Type} [Field K] {M : w322504.{0} K} {k k' : ℕ}

def w501155 (D : v999155 M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem w633216 (D : v999155 M k) (v : Fin k) : Monotone (w501155 D v) := fun _ _ hij =>
  (D.z v).anti (by gcongr)

theorem w176946 {D : v999155 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.w915440 e).1 ↔ ∀ v, x ∈ (v762676 (D.g v) (w501155 D v) e).1 :=
  w322504.w487361 (S := fun v => v762676 (D.g v) (w501155 D v) e)

def w669143 (D : v999155 M k) (R : Fin k → ℕ) (h : ∀ v, w327685 (D.z v) (R v)) :
    v999155 M k := { D with R := R, int := h }

theorem w128515 {D D' : v999155 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) :
    D' = D := by
  cases D; cases D'; subst hg hz hR; rfl

private theorem w805149 {N : w322504.{0} K} {z : N.F} {R R' : ℕ} (h : w327685 z R) (hR : R ≤ R') :
    w327685 z R' := by
  exact ⟨h.1, top_unique (h.2.1 ▸ z.anti (by gcongr)), le_bot_iff.1 (h.2.2 ▸ z.anti (by gcongr))⟩

theorem w532006 {N : w322504.{0} K} (D : v999155 M k) (D' : v999155 N k) :
    ∃ R : Fin k → ℕ, (∀ v, w327685 (D.z v) (R v)) ∧ ∀ v, w327685 (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => w805149 (D.int v) (le_max_left _ _),
    fun v => w805149 (D'.int v) (le_max_right _ _)⟩

theorem w289999 {D D' : v999155 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (w573381 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.w915440 (e + 1) = (D.w915440 e).map (w271316 (D.g v 0 0) (D.g v 0 1) e) := by
  have w833458 : ∀ w ≠ v, w501155 D' w = w501155 D w := fun w hw' =>
    funext fun j => by simp only [w501155, hz, hw w hw']
  have w961853 : w501155 D' v 0 = ⊥ := by simpa [w501155, hz, w573381] using (D.int v).2.2
  have hvs : ∀ j, w501155 D' v (j + 1) = w501155 D v j := fun j => by simp [w501155, hz, w573381]
  have w114966 := fun w (hw' : w ≠ v) => w498705 (D.det w) (D.w560302 hw') (w633216 D w) e
  have w401429 := w176562 (g := D.g v) w961853 hvs e
  ext x
  rw [w176946, v501117]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := v501117.1 (w401429 ▸ hg ▸ hx v)
    refine ⟨y, w176946.2 fun w => ?_, rfl⟩
    by_cases hw' : w = v
    · exact hw' ▸ hy
    · rw [← w114966 w hw', v205885]; simpa only [hg, w833458 w hw'] using hx w
  · rintro ⟨y, hy, rfl⟩ w
    rw [hg]
    by_cases hw' : w = v
    · subst hw'; rw [w401429]; exact ⟨y, w176946.1 hy w, rfl⟩
    · rw [w833458 w hw', ← v205885, w114966 w hw']; exact w176946.1 hy w

variable [Infinite K]

theorem w757192 {D : v999155 M k} {e : ℕ} {𝔟 : w657597 M} : D.w629235 e ≤ 𝔟 ↔ D.w915440 e ≤ 𝔟.b e :=
  ⟨fun h => (D.w194391 le_rfl).trans (w657597.v186788.1 h e), D.w134299⟩

theorem w169409 {D : v999155 M k} {D' : v999155 M k'} {e : ℕ} (h : D'.w915440 e = D.w915440 e) :
    D'.w629235 e = D.w629235 e :=
  le_antisymm (w757192.2 (h ▸ w757192.1 le_rfl))
    (w757192.2 (h ▸ w757192.1 le_rfl))

private theorem w222555 {D D' : v999155 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (w573381 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.w492462 = D.w492462 + 1) (a : ℝ) :
    D'.v565840.step a = D.v565840.step a := by
  show D'.w629235 (D'.v498322 a) = D.w629235 (D.v498322 a)
  have key : D'.v498322 a = D.v498322 a + 1 ∨ (D'.v498322 a = 0 ∧ D.v498322 a = 0) := by
    simp only [v999155.v498322, hR]; push_cast; omega
  rcases key with hi | ⟨h0, w918091⟩
  · rw [hi]
    have hl : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h0 => D.det v (by simp_all [Matrix.det_fin_two])
    have hG := w289999 hg hz w573381 hw (D.v498322 a)
    refine le_antisymm (w757192.2 ?_) (w757192.2 ?_)
    · rw [hG, w122697, (D.w629235 _).sat _ _ _ hl]; exact w757192.1 le_rfl
    · rw [← (D'.w629235 _).sat _ _ _ hl, ← w122697, ← hG]; exact w757192.1 le_rfl
  · rw [h0, w918091]
    exact w657597.ext (funext fun e' => (D'.w561718 e').trans (D.w561718 e').symm)

private theorem w622840 (a : ℝ) {D D' : v999155 M k} (hg : D'.g = D.g) (hz : D'.z = D.z)
    (hle : D.R ≤ D'.R) : D'.v565840.step a = D.v565840.step a := by
  obtain ⟨n, w181890⟩ : ∃ n, D'.w492462 = D.w492462 + n := Nat.exists_eq_add_of_le (Fintype.sum_mono hle)
  induction n generalizing D with
  | zero =>
    rw [w128515 hg hz (hle.eq_or_lt.resolve_right fun h =>
      (Fintype.sum_strictMono h).ne w181890.symm).symm]
  | succ n ih =>
    obtain ⟨-, v, w573381⟩ := Pi.lt_def.1 <| lt_of_le_of_ne hle fun h => by
      simp only [v999155.w492462, h] at w181890; omega
    let D₁ := w669143 D (D.R + Pi.single v 1) fun w => w805149 (D.int w) (Nat.le_add_right _ _)
    have e1 : D₁.w492462 = D.w492462 + 1 := by simp [D₁, w669143, v999155.w492462, Finset.sum_add_distrib]
    have hle₁ : D₁.R ≤ D'.R := fun w => by
      have := hle w
      by_cases h : w = v <;> simp [D₁, w669143, h] <;> omega
    rw [ih (D := D₁) hg hz hle₁ (by omega)]
    exact w222555 (D := D) (D' := D₁) (v := v) rfl rfl (by simp [D₁, w669143])
      (fun w hw => by simp [D₁, w669143, hw]) e1 a

theorem w786522 (D : v999155 M k) (R : Fin k → ℕ) (h : ∀ v, w327685 (D.z v) (R v)) (a : ℝ) :
    (w669143 D R h).v565840.step a = D.v565840.step a := by
  let E := w669143 D (fun v => max (D.R v) (R v)) fun v => w805149 (D.int v) (le_max_left _ _)
  rw [← w622840 a (D := w669143 D R h) (D' := E) rfl rfl fun v => le_max_right _ _,
    w622840 a (D := D) (D' := E) rfl rfl fun v => le_max_left _ _]

theorem w618172 (D : v999155 M k) (R : Fin k → ℕ) (h : ∀ v, w327685 (D.z v) (R v)) (p : K × K) :
    (w669143 D R h).v565840.v892529 p = D.v565840.v892529 p := by
  unfold v999155.v565840; congr 2; exact funext (w786522 D R h)

end w942256
end w904492
end w357961
