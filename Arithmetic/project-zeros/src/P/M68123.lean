module

public import P.M34014
public import P.M76533
public import P.M27881
public import P.M65867
public import P.M22305
public import P.M93186
public import P.M33960
public import P.M28661
public import P.M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w506080 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    w102906 ((1 : Matrix σ σ (v608917 p)) α) = w018176 (v663444 (w585325 σ α) : w617383 p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold w102906 w018176
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, v663444, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem w271377 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (v663444 (w585325 σ α) : w617383 p m) 0 = 0 := by
  simp [w585325]

private theorem w045233 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    w820074 (v663444 (w585325 σ α) : w617383 p m) :=
  w616397 (l := w585325 σ α) (by simp)

private theorem w518605 {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : v364617 p (w868153 U) lam) {m : ℕ} (g : w354531) {a : w617383 p m} (ha : w820074 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.w966821 (w868153 U) lam (Function.Embedding.refl ℕ) (v642264 a i) =
      S.G (w868153 U) (m + 1) i (w205776 g (w357546 (Function.Embedding.refl ℕ) a)) := by
  rw [S.w530185 (w616680 a i), S.w930692 ok.pf ha hi, (S.w907751 ok.pf hi).eqv g _ (w308142 ha)]

theorem w008703 : w839685 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold w575309 w911996.v248192
  rw [w080701.w093033]
  refine w080701.w660159 fun α _ => ?_
  rw [w080701.w093033]
  refine w080701.w660159 fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, w506080 m, R.Λ.int _ _ (w271377 m α) (w045233 m α) hj,
    R.val _ (.inl (w616680 _ _)), w518605 S ok _ (w045233 m α) hj, hC p m E hE α]

end w920300.w296662.w565755
