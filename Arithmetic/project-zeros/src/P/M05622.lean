module

public import P.M88912
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M28661
public import P.M27058
public import P.M93186
public import P.M96269
public import P.M00706
public import P.M90368
public import P.M13756

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w512938

theorem w113535 {K : Type} [Field K] {M : w322504.{0} K} (N : w816164 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.w746031 (u α)) : N.w746031 (w080701.w381257 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.w746031 (u α)) → N.w746031 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.w224517.w426290 N.w224517.w472739 0
    | cons a l ih =>
      intro hl
      exact N.w224517.w867545 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem w886587 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    w735106 (Finsupp.single a 1) (v642264 (v663444 c : w617383 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => v642264 (v663444 c : w617383 p m) i ⊓ w796965 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Dg : v873289 W} [W.IsDense] (S : w911996 Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : v364617 p (w868153 U) lam)
include ok

private theorem w518605 {m : ℕ} (ι : ℕ ↪ ℕ) (g : w080701.w328301) {a : w617383 p m} (ha : w820074 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.w966821 (w868153 U) lam ι (v642264 a i) = S.G (w868153 U) (m + 1) i (w205776 g (w357546 ι a)) := by
  rw [S.w530185 (w616680 a i), S.w930692 ok.pf ha hi, (S.w907751 ok.pf hi).eqv g _ (w308142 ha)]

end w512938

open w512938 in
theorem w039581 : w512938 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ w994600 a
  refine w113535 _ _ _ fun k _ => w113535 _ _ _ fun j _ => (w054315 R h g (w585325 A l)).w224517.w426290 ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (w868153 U) (m + 1) ((j : ℕ) + 1) (Z k) = w322504.w842033 _ ((R.hφ.comp (W.w610832 h)) Unit)
      (R.X.act.w392085 g (R.X.ζ (v642264 (v663444 (w585325 A k)) ((j : ℕ) + 1)))) := by
    rw [← w994600 k, ← w518605 S ok _ h (w601781 g _) hj, ← R.val _ (.inl (w616680 _ _)),
      R.X.w163620 g _ (.inl (w616680 _ _)), w295315]
    rfl
  rw [e]
  refine (w080701.w391645 _ _).2 ((w080701.w391645 _ _).2 ?_)
  exact R.X.w834862 (.inl (w616680 _ _)) (w886587 _ _ _)

end w920300.w296662.w565755
