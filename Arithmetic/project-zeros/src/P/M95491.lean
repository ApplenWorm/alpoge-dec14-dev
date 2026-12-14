module
public import P.M33825
import P.M94857

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D)
  {γ : ℝ → ℝ≥0} {ι : ℕ ↪ ℕ} (hγ : w727035 p γ) {N N' : w943200 p m}

private theorem w090965 (g : w234091 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => w357546 ι (w080701.v099498 g k.1) ω)
      (w357546 ι (w080701.v099498 g l)) :=
  w369767.v255836 (E := w357546 ι (w080701.v099498 g l)) ((w536483 (ι := ι) g d).comp
    (w546029 (Equiv.piSplitAt l fun _ => ZMod (p ^ (m + 1))))) |>.symm

private theorem w680537 {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d}
    (hl : j l ≤ m) (k : Fin d) : Function.update j l (j l + 1) k ≤ m + 1 := by
  by_cases hk : k = l <;> simp [hk, hj, hl]

namespace w911996
include hγ

private theorem w426559 {g : w234091 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    (l : Fin d) :
    S.w595411 γ ι g j = (w381257 (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (w357546 ι (w080701.v099498 g k))) ⊞₂
      S.G γ (m + 1) (j l) (w357546 ι (w080701.v099498 g l)) ∧
    w521195 (w381257 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (w357546 ι (w080701.v099498 g k))) := by
  obtain ⟨ℒ, flat, mem, hL, -⟩ := S.w500293 (n := m + 1)
    (E := fun k : Fin d => w357546 ι (w080701.v099498 g k)) (w536483 (ι := ι) g d)
  have hm : ∀ k, S.G γ (m + 1) (j k) (w357546 ι (w080701.v099498 g k)) ∈ ℒ :=
    fun k => mem k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (hL _ (flat.w298875 fun k _ => hm k)).1⟩
  conv_lhs => rw [w595411, ← Finset.insert_erase (Finset.mem_univ l)]
  rw [w665105 flat (Finset.notMem_erase l _) fun k _ => hm k, w661912]

private theorem w454070 {g : w234091 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    {l : Fin d} (hl : j l ≤ m) :
    w831599 (w475897 ι (v930599 g j)) (S.w595411 γ ι g (Function.update j l (j l + 1))) = S.w595411 γ ι g j := by
  have w405995 : ∀ k, w369767 (w357546 ι (w080701.v099498 g k)) := fun k => w308142 (ι := ι) (w601781 g k)
  let Z₁ := fun ω (k : {k : Fin d // k ≠ l}) => v040221 p (j k) (w357546 ι (w080701.v099498 g k.1) ω)
  let Z := v040221 p (j l) ∘ w357546 ι (w080701.v099498 g l)
  have ind : Indep Z₁ (w357546 ι (w080701.v099498 g l)) :=
    (w090965 (ι := ι) g l).mono (fun _ _ e => funext fun k => by
      simp only [Z₁]; rw [show w357546 ι (w080701.v099498 g k.1) _ = _ from congrFun e k]) fun _ _ e => e
  have fix : v050344 Z₁ (w381257 (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (w357546 ι (w080701.v099498 g k))) :=
    (w140289 Z₁).1.w381257 fun k hk =>
      (S.w301108 hγ (hj k) (w405995 k)).mono fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  have key := w680648 ind (Z := Z) (fun _ _ e => congrArg (v040221 p (j l)) e)
    (S.w426559 hγ hj l).2 fix ((S.w301108 (j := j l + 1) hγ (by omega) (w405995 l)).mono
      fun _ _ e => congrArg (v040221 p (j l + 1)) e)
  obtain ⟨v, v'⟩ := w383882 (ι := ι) (g := g) hj
  have toT : w704569 (fun ω k => v040221 p (j k) (w357546 ι (w080701.v099498 g k) ω)) (v908891 Z₁ Z) :=
    fun _ _ e => funext fun k => by
      rcases eq_or_ne k l with rfl | hk
      exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨k, hk⟩]
  rw [w542026 (fun _ _ e => v _ _ (toT _ _ e))
      (fun _ _ e => Prod.ext (funext fun k => congrFun (v' _ _ e) k.1) (congrFun (v' _ _ e) l)),
    (S.w426559 hγ (w680537 hj hl) l).1, (S.w426559 hγ hj l).1, Function.update_self,
    w660159 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], key,
    S.w370903 hγ (by omega) (w405995 l)]

private theorem w452538 (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : v050344 (w475897 ι N) u) :
    w530770 (S.w975828 γ ι N') u ≤ w530770 (S.w975828 γ ι N) u := by
  refine w617117 h le (P := fun M => w530770 (S.w975828 γ ι M) u ≤ w530770 (S.w975828 γ ι N) u) le_rfl ?_
  intro g d j l hj hl hN ih
  have up := (w304560 (w140289 (w475897 ι (v930599 g j))).1 (w140289 _).2
    (S.w595411 γ ι g (Function.update j l (j l + 1)))).2.2.1 u (hu.mono (w293240 (ι := ι) hN))
  rw [S.w561859 hγ (w680537 hj hl)]
  rw [S.w561859 hγ hj] at ih
  exact (up.trans_eq (congrArg (w530770 · u) (S.w454070 hγ hj hl))).trans ih

private theorem w787502 (h : N'.FG) (le : N ≤ N') :
    w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') = w025060 p γ γ * w339841 N ⊥ := by
  obtain ⟨-, fix, hn⟩ := S.w342499 (ι := ι) hγ (w938530 h le)
  refine le_antisymm ?_ (S.w359527 hγ h le)
  rw [w044525, ← hn, ← w206583]
  exact S.w452538 hγ h le fix

theorem w597391 (h : N'.FG) (le : N ≤ N') : w831599 (w475897 ι N) (S.w975828 γ ι N') = S.w975828 γ ι N := by
  obtain ⟨-, fix, hn⟩ := S.w342499 (ι := ι) hγ (w938530 h le)
  obtain ⟨mem, self, -, -, w305471⟩ :=
    w304560 (w140289 (w475897 ι N)).1 (w140289 _).2 (S.w975828 γ ι N')
  rw [w831599]
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  have a := w305471 _ fix
  rw [v758105] at a ⊢
  linarith [S.w452538 hγ h le mem, self, hn, S.w787502 (ι := ι) hγ h le,
    w044525 (S.w975828 γ ι N) (S.w975828 γ ι N')]

private theorem w136106 (h : N.FG) (h' : N'.FG) :
    w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') ≤ w025060 p γ γ * w339841 (N ⊓ N') ⊥ := by
  have up := (w304560 (w140289 (w475897 ι N)).1 (w140289 _).2 (S.w975828 γ ι N')).2.2.1 _
    (S.w342499 (ι := ι) hγ h).2.1
  rw [← w831599, w067924 (w718929 (ι := ι) h h') (w293240 (ι := ι) inf_le_left)
    (S.w342499 (ι := ι) hγ h').2.1, S.w597391 hγ h' inf_le_right,
    S.w787502 hγ h inf_le_left] at up
  rwa [w044525]

private theorem w160919 (h : N.FG) (h' : N'.FG) :
    w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') = w025060 p γ γ * w339841 (N ⊓ N') ⊥ ∧
    S.w975828 γ ι N ⊞₂ S.w975828 γ ι N' = S.w975828 γ ι (N ⊔ N') ⊞₂ S.w975828 γ ι (N ⊓ N') := by
  have hs := h.sup h'
  have hi : N ⊓ N' ≤ N := inf_le_left
  have mod : w025060 p γ γ * w339841 (N ⊔ N') ⊥ + w025060 p γ γ * w339841 (N ⊓ N') ⊥ =
      w025060 p γ γ * w339841 N ⊥ + w025060 p γ γ * w339841 N' ⊥ := by
    rw [← mul_add, ← mul_add, w125596 h h']
  have n {M : w943200 p m} (hM : M.FG) := (S.w342499 (ι := ι) hγ hM).2.2
  have e {M M' : w943200 p m} (hM : M'.FG) (le : M ≤ M') := S.w787502 (ι := ι) hγ hM le
  set x := S.w975828 γ ι N
  set y := S.w975828 γ ι N'
  set s := S.w975828 γ ι (N ⊔ N')
  set i := S.w975828 γ ι (N ⊓ N')
  have le := S.w136106 (ι := ι) hγ h h'
  refine ⟨le.antisymm ?_, dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩ <;>
  linarith [n h, n h', n hs, n (w938530 h hi), e hs le_sup_left,
    e hs le_sup_right, e h hi, e h' (inf_le_right : N ⊓ N' ≤ N'), e hs (hi.trans le_sup_left),
    w909958 x y, w909958 s i, w828581 (x ⊞₂ y) s i, w828581 s x y, w828581 i x y,
    w044525 (x ⊞₂ y) s, w044525 (x ⊞₂ y) i, w044525 x s, w044525 y s, w044525 i s,
    v758105 (x ⊞₂ y) (s ⊞₂ i), sq_nonneg (dist (x ⊞₂ y) (s ⊞₂ i))]

theorem w251089 (h : N.FG) (h' : N'.FG) :
    w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') = w025060 p γ γ * w339841 (N ⊓ N') ⊥ :=
  (S.w160919 hγ h h').1

theorem w807707 (h : N.FG) (h' : N'.FG) :
    S.w975828 γ ι N ⊞₂ S.w975828 γ ι N' = S.w975828 γ ι (N ⊔ N') ⊞₂ S.w975828 γ ι (N ⊓ N') :=
  (S.w160919 hγ h h').2

end w911996
end w357961.w560388
