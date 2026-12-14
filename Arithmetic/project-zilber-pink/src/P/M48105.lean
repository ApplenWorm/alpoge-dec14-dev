module

public import P.M04735
public import P.M12300
public import P.M68071
import P.M23016
import P.M50030
import P.M88747
import P.M62551
import P.M70893
import P.M17602

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

theorem w938860 {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : w058570 K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → w559729 W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : w131897 → Γ₁} {R : w131897 → Γ} {Z₀ : w131897 → Θ} (hT : Loc T) (hR : w369767 R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, v050344 Z₀ (z v)) (w658307 : w704569 T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    w225675 (w926984 p (insert w N) (Function.update z w (t • w851296 W T ⊞₂ t • w851296 W R)) s) ^ 2 =
      w225675 (w926984 p (insert w N) (Function.update z w (t • w851296 W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, w885552, w777230⟩ := w369767.w503276 hR hi.symm
  have w339905 : w560912.w880964 (B.top W) (B.v480196 W) := by
    show B.top W ⊞₂ B.v480196 W = 0
    rw [w661912]
    exact w352282.v431133 B
  have hnN : w521195 (B.top W) ∧ B.w662836 (B.top W) := ⟨(w036615.w252960 (W := W) B).1, (w036615.w208856 (W := W) B).1⟩
  have w886763 : w521195 (B.v480196 W) ∧ B.w662836 (B.v480196 W) := ⟨(w036615.w252960 (W := W) B).2, (w036615.w208856 (W := W) B).2⟩
  have hnR : B.top W = w851296 W R := w885552.top
  have hoff : ∀ y : W.M.F, v050344 Z₀ y →
      w560912.w746031 (B.top W) (B.v480196 W) y ∧ w530770 (B.top W) y = 0 ∧ w530770 (B.v480196 W) y = 0 :=
    fun y hy => w838467 w339905 hnN w886763 (v050344.v187697 hy w777230)
  have w043477 : v050344 Z₀ (t • w851296 W T) := (w140289 Z₀).1.smul t _ ((w866599 (W := W) hT).mono w658307)
  have w586973 : ∀ v ∈ insert w N, v050344 Z₀ (Function.update z w (t • w851296 W T) v) := by
    intro v w573381
    rcases eq_or_ne v w with rfl | h
    · simpa using w043477
    · rw [Function.update_of_ne h]
      exact hfix v ((Finset.mem_insert.1 w573381).resolve_left h)
  have hk : ∀ v ∈ insert w N, w560912.w746031 (B.top W) (B.v480196 W) (Function.update z w (t • w851296 W T) v) :=
    fun v w573381 => (hoff _ (w586973 v w573381)).1
  have w028350 := w406516 (p := p) (N := insert w N) (z := Function.update z w (t • w851296 W T)) (s := s) w339905 hk
    (fun v => if v = w then t else 0)
  have hsum : ∑ v ∈ insert w N, (if v = w then t else 0) = t := by
    rw [Finset.sum_insert hw,
      Finset.sum_eq_zero (fun v w573381 => ite_eq_right_iff.2 (fun h : v = w => absurd (h ▸ w573381) hw))]
    simp
  have w963259 : w926984 p (insert w N) (Function.update z w (t • w851296 W T ⊞₂ t • w851296 W R)) s =
      w926984 p (insert w N) (fun v => Function.update z w (t • w851296 W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply w771558
    intro v _
    rcases eq_or_ne v w with rfl | h
    · simp [hnR]
    · simp [h]
  have hip : w530770 (w926984 p (insert w N) (Function.update z w (t • w851296 W T)) s) (B.top W) = 0 := by
    have hK := w275538 (p := p) (N := insert w N) (z := Function.update z w (t • w851296 W T)) (s := s) w339905 hk
    have h1 := (w339905.w584887 _).1 hK
    have hpos := w269580 (p := p) (N := insert w N) (z := Function.update z w (t • w851296 W T)) (s := s) (B.top W)
    have w842435 := w269580 (p := p) (N := insert w N) (z := Function.update z w (t • w851296 W T)) (s := s) (B.v480196 W)
    have e1 : ∑ v ∈ insert w N, w530770 (Function.update z w (t • w851296 W T) v) (B.top W) = 0 :=
      Finset.sum_eq_zero fun v w573381 => by rw [w044525]; exact (hoff _ (w586973 v w573381)).2.1
    have e2 : ∑ v ∈ insert w N, w530770 (Function.update z w (t • w851296 W T) v) (B.v480196 W) = 0 :=
      Finset.sum_eq_zero fun v w573381 => by rw [w044525]; exact (hoff _ (w586973 v w573381)).2.2
    linarith
  rw [w963259, w028350, hsum, w909958, w889675, w659468, hip, mul_pow, hnR, w761826 hR.1]
  ring

end w883580
