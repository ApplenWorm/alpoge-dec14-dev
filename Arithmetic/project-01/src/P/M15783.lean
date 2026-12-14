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

theorem w633216 (D : v999155 M k) (v : Fin k) : Monotone (w501155 D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem w176946 {D : v999155 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.w915440 e).1 ↔ ∀ v, x ∈ (v762676 (D.g v) (w501155 D v) e).1 := w322504.w487361

def w669143 (D : v999155 M k) (R : Fin k → ℕ) (h : ∀ v, w327685 (D.z v) (R v)) : v999155 M k := { D with R := R, int := h }

theorem w128515 {D D' : v999155 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem w532006 {N : w322504.{0} K} (D : v999155 M k) (D' : v999155 N k) :
    ∃ R : Fin k → ℕ, (∀ v, w327685 (D.z v) (R v)) ∧ ∀ v, w327685 (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem w289999 {D D' : v999155 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (w573381 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.w915440 (e + 1) = (D.w915440 e).map (w271316 (D.g v 0 0) (D.g v 0 1) e) := by
  have node : v762676 (D'.g v) (w501155 D' v) (e + 1) =
      (v762676 (D.g v) (w501155 D v) e).map (w271316 (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine w176562 ?_ (fun j => ?_) e
    · simpa [w501155, hz, w573381] using (D.int v).2.2
    · simp [w501155, hz, w573381]
  have other : ∀ w ≠ v, (v762676 (D'.g w) (w501155 D' w) (e + 1)).v663963 (w271316 (D.g v 0 0) (D.g v 0 1) e) =
      v762676 (D.g w) (w501155 D w) e := fun w h => by
    have : w501155 D' w = w501155 D w := funext fun j => by rw [w501155, w501155, hz, hw w h]
    rw [hg, this, w498705 (D.det w) (D.w560302 h) (w633216 D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (w176946.1 hx v)
    refine ⟨y, w176946.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (w176946.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine w176946.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, w176946.1 hy w, rfl⟩, (other w h).ge (w176946.1 hy w)]

variable [Infinite K]

theorem w757192 {D : v999155 M k} {e : ℕ} {𝔟 : w657597 M} : D.w629235 e ≤ 𝔟 ↔ D.w915440 e ≤ 𝔟.b e :=
  ⟨fun h => (D.w194391 le_rfl).trans (h e), D.w134299⟩

theorem w169409 {D : v999155 M k} {D' : v999155 M k'} {e : ℕ} (h : D'.w915440 e = D.w915440 e) : D'.w629235 e = D.w629235 e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [w757192, w757192, h]

private theorem w222555 {D D' : v999155 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (w573381 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.w492462 = D.w492462 + 1) (a : ℝ) :
    D'.v565840.step a = D.v565840.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.w629235 (D'.v498322 a) = D.w629235 (D.v498322 a)
  obtain h | ⟨h, h'⟩ : D'.v498322 a = D.v498322 a + 1 ∨ D'.v498322 a = 0 ∧ D.v498322 a = 0 := by
    simp only [v999155.v498322, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, w757192, w757192, w289999 hg hz w573381 hw, w122697, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact w169409 (Sub.w791961 _ _)

private theorem w622840 {D' : v999155 M k} (a : ℝ) (n : ℕ) : ∀ D : v999155 M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.w492462 = D.w492462 + n → D'.v565840.step a = D.v565840.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [w128515 hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, w573381⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := w669143 D _ fun w => (D.int w).mono (up w)
    have sum : D₁.w492462 = D.w492462 + 1 := by simp [D₁, w669143, v999155.w492462, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (w222555 (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, w669143]) (fun w h => by simp [D₁, w669143, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, w669143] using w573381
    · simpa [D₁, w669143, h] using le w

theorem w786522 (D : v999155 M k) (R : Fin k → ℕ) (h : ∀ v, w327685 (D.z v) (R v)) (a : ℝ) :
    (w669143 D R h).v565840.step a = D.v565840.step a := by
  have up : ∀ {D D' : v999155 M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.v565840.step a = D.v565840.step a :=
    fun hg hz le => w622840 a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, w327685 (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := w669143 D _ int) (D := w669143 D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem w618172 (D : v999155 M k) (R : Fin k → ℕ) (h : ∀ v, w327685 (D.z v) (R v)) (p : K × K) :
    (w669143 D R h).v565840.v892529 p = D.v565840.v892529 p :=
  w560912.ext (funext fun a => congrArg (w657597.v892529 · p) (w786522 D R h a))

end w942256
end w904492
end w357961
