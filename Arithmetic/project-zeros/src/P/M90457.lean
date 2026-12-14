module

public import P.M28268
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M62551
public import P.M94873
public import P.M10674
public import P.M91256
public import P.M95214
public import P.M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

namespace w380269

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem w703333 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.w083519 n E) x) (hx' : Cone (S.w083519 n E) x') (hy : Cone (S.w083519 n E') y)
    (hy' : Cone (S.w083519 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := w250976.1 hE
  have sub := (S.w152097 h₁).2
  have sub' := (S.w152097 h₂).2
  exact (w986775 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem w806064 (hγ : w727035 p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : w695525.w681938 κ (S.v532100 γ n a) (S.v532100 γ n b)) (s' : w695525.w681938 κ (S.v532100 γ n a') (S.v532100 γ n b')) :
    w695525.w681938 κ (S.v532100 γ n (a + a')) (S.v532100 γ n (b + b')) := fun E E' hE => by
  have w745764 := w695525.w089268 hE κ
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hE
  have h₃ := (w250976.1 w745764).1
  have m := fun {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) => S.w138903 hγ hE
  rw [S.w952652 hγ h₃, S.w952652 hγ h₁, S.w952652 hγ h₂, w703333 S w745764 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    w703333 S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem w073764 (hγ : w727035 p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, w499190 a (k + i) ≤ w499190 b k) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ i * χ) (S.v532100 γ n a) (S.v532100 γ n b) := by
  have single : ∀ (j : Fin n) t E, w369767 E →
      S.v532100 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.w091168 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine w695525.w576666 (ι := Unit) i
    (P := fun A B => w695525.w681938 ((p : ZMod (p ^ n)) ^ i * χ) (S.v532100 γ n fun k => A ((), k))
      (S.v532100 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => w806064 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.w039570 γ _).trans (S.w039570 γ _).symm)
  · have gen := (S.w826114 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.w006941 hγ hE]
    exact (S.w039570 γ E).trans (w903466.v171606 t).symm
  · exact ((S.w826114 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem w453756 (hγ : w727035 p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.v248192 γ n E a = (S.v532100 γ n (fun j => a (α, j)) (E α) ⊞₂ S.v532100 γ n (fun j => a (β, j)) (E β)) ⊞₂
      w381257 ((Finset.univ.erase α).erase β) fun δ => S.v532100 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.w500293 hE
  flat.w540025 (u := fun δ => S.v532100 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.w138903 hγ ((w834876.1 hE).1 δ) _)

end w380269

theorem w714345 : w380269 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := w018765 (p := p) hU.measurableSet hI
  have w215508 : w369767 fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using w695525.w571633 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [w380269.w453756 S hγ w215508 e, w380269.w453756 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, w380269.w073764 S hγ i χ hl _ _ (w695525.w644385 hE e)]
  refine congrArg _ (w660159 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end w920300.w296662.w565755
