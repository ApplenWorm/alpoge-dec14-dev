module
public import P.M33825
import P.M94857

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : w727035 p γ) {N N' : w943200 p m}

private theorem w090965 (g : w234091 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => w357546 ι (w080701.v099498 g k.1) ω) (w357546 ι (w080701.v099498 g l)) :=
  (w250976.1 (w063112.w523873 (w536483 (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace w911996
include hγ

private theorem w426559 {g : w234091 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.w595411 γ ι g j = (w381257 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (w357546 ι (w080701.v099498 g k))) ⊞₂
      S.G γ (m + 1) (j l) (w357546 ι (w080701.v099498 g l)) ∧
    w521195 (w381257 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (w357546 ι (w080701.v099498 g k))) := by
  obtain ⟨ℒ, flat, sub, w252960, -⟩ := S.w500293 (E := fun k : Fin d => w357546 ι (w080701.v099498 g k)) (w536483 g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (w357546 ι (w080701.v099498 g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (w252960 _ (flat.w298875 fun k _ => mem k)).1⟩
  rw [w661912, ← w665105 flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), w595411]

private theorem w454070 {g : w234091 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    w831599 (w475897 ι (v930599 g j)) (S.w595411 γ ι g (Function.update j l (j l + 1))) = S.w595411 γ ι g j := by
  have w405995 : ∀ k : Fin d, w369767 (w357546 ι (w080701.v099498 g k)) := fun k => w308142 (w601781 g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, w252960⟩ := S.w426559 (ι := ι) (g := g) hγ hj l
  let Z₁ : w131897 → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => v040221 p (j k.1) (w357546 ι (w080701.v099498 g k.1) ω)
  obtain ⟨fn, w858927⟩ := w383882 (ι := ι) (g := g) hj
  have toPair : w704569 (w475897 ι (v930599 g j)) (v908891 Z₁ (v040221 p (j l) ∘ w357546 ι (w080701.v099498 g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have w198492 : w704569 (v908891 Z₁ (v040221 p (j l) ∘ w357546 ι (w080701.v099498 g l))) (w475897 ι (v930599 g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (w858927 ω ω' e) k.1) (congrFun (w858927 ω ω' e) l)
  have ind : Indep Z₁ (w357546 ι (w080701.v099498 g l)) :=
    (w090965 g l).mono (fun _ _ e => funext fun k => congrArg (v040221 p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : v050344 Z₁ (w381257 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (w357546 ι (w080701.v099498 g k))) :=
    (w140289 Z₁).1.w381257 fun k hk => (S.w301108 hγ (hj k) (w405995 k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.w426559 hγ hj' l).1, Function.update_self,
    w660159 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], w542026 toPair w198492,
    w680648 (Z := v040221 p (j l) ∘ w357546 ι (w080701.v099498 g l)) ind (fun _ _ e => congrArg (v040221 p (j l)) e) w252960 fix
      ((S.w907751 hγ hl').eqv.v062926 (w405995 l)),
    S.w370903 hγ hl' (w405995 l), split]

private theorem w452538 (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : v050344 (w475897 ι N) u) :
    w530770 (S.w975828 γ ι N') u ≤ w530770 (S.w975828 γ ι N) u := by
  refine w617117 h le (P := fun B => w530770 (S.w975828 γ ι B) u ≤ w530770 (S.w975828 γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.w561859 hγ hj, S.w561859 hγ hj', ← S.w454070 hγ hj hl]
  exact (w304560 (w140289 _).1 (w140289 _).2 _).2.2.1 u (hu.mono (w293240 hN))

private theorem w787502 (h : N'.FG) (le : N ≤ N') :
    w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') = w025060 p γ γ * w339841 N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.w342499 (ι := ι) hγ (w938530 h le)
  refine le_antisymm ?_ (S.w359527 hγ h le)
  rw [w044525, ← norm, ← w206583]
  exact S.w452538 hγ h le fix

theorem w597391 (h : N'.FG) (le : N ≤ N') : w831599 (w475897 ι N) (S.w975828 γ ι N') = S.w975828 γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.w342499 (ι := ι) hγ (w938530 h le)
  obtain ⟨mem, self, -, -, w305471⟩ := w304560 (w140289 (w475897 ι N)).1 (w140289 _).2 (S.w975828 γ ι N')
  have close := w305471 _ fix
  have up := S.w452538 hγ h le mem
  have dist_eq := v758105 (S.w975828 γ ι N) (w831599 (w475897 ι N) (S.w975828 γ ι N'))
  rw [w044525, S.w787502 hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [w831599] at dist_eq ⊢
  linarith

private theorem w136106 (h : N.FG) (h' : N'.FG) :
    w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') ≤ w025060 p γ γ * w339841 (N ⊓ N') ⊥ := by
  have pr : w831599 (w475897 ι N) (S.w975828 γ ι N') = S.w975828 γ ι (N ⊓ N') := by
    rw [w067924 (w718929 h h') (w293240 inf_le_left) (S.w342499 hγ h').2.1, S.w597391 hγ h' inf_le_right]
  rw [← S.w787502 (ι := ι) hγ h inf_le_left, ← pr, w044525]
  exact (w304560 (w140289 _).1 (w140289 _).2 _).2.2.1 _ (S.w342499 hγ h).2.1

private theorem w160919 (h : N.FG) (h' : N'.FG) :
    w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') = w025060 p γ γ * w339841 (N ⊓ N') ⊥ ∧
    S.w975828 γ ι N ⊞₂ S.w975828 γ ι N' = S.w975828 γ ι (N ⊔ N') ⊞₂ S.w975828 γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (w025060 p γ γ * ·) (w125596 h h')
  have left := w909958 (S.w975828 γ ι N) (S.w975828 γ ι N')
  have right := w909958 (S.w975828 γ ι (N ⊔ N')) (S.w975828 γ ι (N ⊓ N'))
  rw [(S.w342499 hγ h).2.2, (S.w342499 hγ h').2.2] at left
  rw [(S.w342499 hγ hs).2.2, (S.w342499 hγ (w938530 h inf_le_left)).2.2, w044525,
    S.w787502 hγ hs inf_le_sup] at right
  have prod := w828581 (S.w975828 γ ι (N ⊔ N') ⊞₂ S.w975828 γ ι (N ⊓ N')) (S.w975828 γ ι N) (S.w975828 γ ι N')
  have w364916 := w828581 (S.w975828 γ ι N) (S.w975828 γ ι (N ⊔ N')) (S.w975828 γ ι (N ⊓ N'))
  have w679786 := w828581 (S.w975828 γ ι N') (S.w975828 γ ι (N ⊔ N')) (S.w975828 γ ι (N ⊓ N'))
  rw [S.w787502 hγ hs le_sup_left, w044525, S.w787502 hγ h inf_le_left, w044525] at w364916
  rw [S.w787502 hγ hs le_sup_right, w044525, S.w787502 hγ h' inf_le_right, w044525] at w679786
  have le := S.w136106 (ι := ι) hγ h h'
  have dist_eq := v758105 (S.w975828 γ ι (N ⊔ N') ⊞₂ S.w975828 γ ι (N ⊓ N')) (S.w975828 γ ι N ⊞₂ S.w975828 γ ι N')
  have nonneg := sq_nonneg (dist (S.w975828 γ ι (N ⊔ N') ⊞₂ S.w975828 γ ι (N ⊓ N')) (S.w975828 γ ι N ⊞₂ S.w975828 γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem w251089 (h : N.FG) (h' : N'.FG) : w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') = w025060 p γ γ * w339841 (N ⊓ N') ⊥ :=
  (S.w160919 hγ h h').1
theorem w807707 (h : N.FG) (h' : N'.FG) :
    S.w975828 γ ι N ⊞₂ S.w975828 γ ι N' = S.w975828 γ ι (N ⊔ N') ⊞₂ S.w975828 γ ι (N ⊓ N') :=
  (S.w160919 hγ h h').2

end w911996
end w357961.w560388
