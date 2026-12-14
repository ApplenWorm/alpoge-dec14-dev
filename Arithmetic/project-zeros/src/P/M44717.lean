module

public import P.M18644
public import P.M90789
public import P.M24116
public import P.M82133
public import P.M74183
public import P.M28661

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w008961

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w507908 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (w846005 r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [w846005]
  · intro i j hij
    simp only [w846005]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij), Nat.cast_zero, zero_mul]

def w839386 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) :=
  (Matrix.toLinearEquiv' (w846005 r s)
    (Matrix.invertibleOfIsUnitDet _ (by rw [w507908]; exact isUnit_one))).toEquiv

theorem w669813 {R : Type*} [CommRing R] (r : ℕ) (s : R) (Z : Fin (r + 1) → R) :
    w839386 r s Z = w786356 s Z := rfl

theorem w954222 {n r : ℕ} {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (s : ZMod (p ^ n)) :
    w369767 fun ω => w786356 s (Z ω) :=
  w063112.w523873 w512847 (w839386 r s)

theorem w906807 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {F : w131897 → σ → ZMod (p ^ n)}
    (hF : w369767 F) (α : σ) : w369767 fun ω => F ω α :=
  ((w834876 (E := fun α ω => F ω α)).1 hF).1 α

def w837197 {n r : ℕ} {𝔅 : Type} (Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)) (t : ℤ) :
    w131897 → 𝔅 × Fin (r + 1) → ZMod (p ^ n) :=
  fun ω q => w786356 (t : ZMod (p ^ n)) (Z ω q.1) q.2

theorem w382186 {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (t : ℤ) : w369767 (w837197 Z t) :=
  w063112.w523873 w512847 ((Equiv.piCongrRight fun _ => w839386 r (t : ZMod (p ^ n))).trans (Equiv.curry _ _ _).symm)

theorem w108675 (S : w911996 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (T : 𝔅 → w228079 r) (hT : ∀ β, w192414 n (T β))
    (t : ℤ) : ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ β, w085783 S n (T β) (fun ω => Z ω β) t ∈ ℒ) ∧
      ∀ x ∈ ℒ, w406324 x := by
  have hF := w382186 w512847 t
  obtain ⟨ℒ, w900957, hmem, hN, -⟩ := S.w500293 (n := n) (E := fun q ω => w837197 Z t ω q) hF
  refine ⟨ℒ, w900957, fun β => ?_, fun x hx => (hN x hx).2.w982659 hF.1⟩
  unfold w085783 w883580.Cone.v896483
  exact w883580.Cone.w231364.w298875 w900957 fun i _ => hmem (β, i) _ (w883580.Cone.w616143 S (hT β i))

theorem w364066 (S : w911996 D) {n r : ℕ} (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (w512847 : w369767 Z)
    (w : v617641) : w497057 S n (0 : w228079 r) Z w = 0 := by
  cases w with
  | none =>
    simp only [w497057, w541456, w883580.Cone.v896483]
    exact w728385 fun i _ => w883580.Cone.w549911 S (w906807 w512847 i)
  | some v =>
    simp only [w497057, w085783, w883580.Cone.v896483]
    exact w728385 fun i _ => w883580.Cone.w549911 S (w906807 (w954222 w512847 _) i)

theorem w850385 (S : w911996 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (T : 𝔅 → w228079 r) (hT : ∀ β, w192414 n (T β))
    (s : Finset 𝔅) (t : ℤ) : w406324 (w381257 s fun β => w085783 S n (T β) (fun ω => Z ω β) t) := by
  obtain ⟨ℒ, w900957, hmem, w243587⟩ := w108675 S w512847 T hT t
  exact w243587 _ (w883580.Cone.w231364.w298875 w900957 fun β _ => hmem β)

theorem w861424 (S : w911996 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (T : 𝔅 → w228079 r) (hT : ∀ β, w192414 n (T β))
    (β : 𝔅) (t : ℤ) :
    w381257 Finset.univ (fun β' => w085783 S n (T β') (fun ω => Z ω β') t) =
      w085783 S n (T β) (fun ω => Z ω β) t ⊞₂ w381257 (Finset.univ.erase β) fun β' => w085783 S n (T β') (fun ω => Z ω β') t := by
  obtain ⟨ℒ, w900957, hmem, -⟩ := w108675 S w512847 T hT t
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
  exact w883580.Cone.w231364.w232322 w900957 (Finset.notMem_erase β _) fun i _ => hmem i

end w920300.v493898.w008961
