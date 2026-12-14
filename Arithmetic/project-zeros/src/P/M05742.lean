module
public import P.M50049
public import P.M62594
public import P.M10922
import P.M82133
import P.M52599
import P.M74183
import P.M28661
import P.M36795
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w137077 w241631

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

theorem w734561 {a : w228079 r} (ha : w192414 n a) (w741467 : w518834 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular OrderDual.toDual)
    (w000959 : ∀ i, IsUnit (T i i)) {F : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hF : w369767 F) :
    w883580.Cone.v896483 S n a (fun ω => T *ᵥ F ω) = w883580.Cone.v896483 S n a F := by
  have key : ∀ d : ℕ, w883580.Cone.v896483 S n a (fun ω => w024499 T (r + 1 - d) *ᵥ F ω) =
      w883580.Cone.v896483 S n a F := by
    intro d
    induction d with
    | zero =>
      congr 1
      funext ω
      ext i
      rw [w687399, if_neg (by have := i.isLt; omega)]
    | succ d ih =>
      by_cases hd : r + 1 ≤ d
      · rwa [show r + 1 - (d + 1) = r + 1 - d by omega]
      set m : Fin (r + 1) := ⟨r - d, by omega⟩ with hm
      have w495259 : (m : ℕ) = r - d := rfl
      have hY : w369767 fun ω => w024499 T (r + 1 - d) *ᵥ F ω := w714461 hF (w529497 hT w000959 _)
      set Y : w131897 → Fin (r + 1) → ZMod (p ^ n) := fun ω => w024499 T (r + 1 - d) *ᵥ F ω with w850221
      have w574596 : ∀ ω j, Y ω j = if r + 1 - d ≤ (j : ℕ) then (T *ᵥ F ω) j else F ω j :=
        fun ω j => w687399 T _ (F ω) j
      set c : Fin (r + 1) → ZMod (p ^ n) := fun j => if (j : ℕ) < m then T m j else 0 with hc
      have w672386 : c m = 0 := show (if (m : ℕ) < m then T m m else 0) = 0 from if_neg (lt_irrefl _)
      have w500537 : ∀ γ, c γ ≠ 0 → ∀ k, ∀ μ ∈ v383305 p, a m k μ ≤ a γ k μ := by
        intro γ hγ k μ hμ
        have w418518 : (γ : ℕ) < m := by
          by_contra h
          exact hγ (show (if (γ : ℕ) < m then T m γ else 0) = 0 from if_neg h)
        exact w259843 w741467 (Fin.le_def.2 w418518.le) k μ hμ
      have step := w477548 S ha m (w000959 m).unit c w672386 w500537 Finset.univ Y hY
      rw [← ih, ← step]
      congr 1
      funext ω
      ext i
      by_cases hi : i = m
      · rw [hi, Function.update_self, w687399, if_pos (by omega), IsUnit.unit_spec,
          w574596 ω m, if_neg (by omega)]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          w672386, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have w173450 : (j : ℕ) ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        rw [w574596 ω j]
        simp only [hc]
        rcases Nat.lt_or_gt_of_ne w173450 with h | h
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg (by omega), zero_mul, hT (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 h)), zero_mul]
      · have hiv : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi, w687399, w574596]
        split_ifs <;> first | rfl | omega
  have h0 : w024499 T (r + 1 - (r + 1)) = T := by
    ext i j
    simp [w024499]
  simpa only [h0] using key (r + 1)

theorem w732523 {a : w228079 r} (ha : w192414 n a) (hra : w768741 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular id)
    (w000959 : ∀ i, IsUnit (T i i)) {F : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hF : w369767 F) :
    w883580.Cone.v896483 S n a (fun ω => T *ᵥ F ω) = w883580.Cone.v896483 S n a F := by
  have w736504 : w369767 fun ω => T *ᵥ F ω := w714461 hF (w843911 hT w000959)
  have hT' : (T.submatrix Fin.rev Fin.rev).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : Fin.rev j < Fin.rev i :=
      Fin.rev_lt_iff.2 (by rw [Fin.rev_rev]; exact OrderDual.toDual_lt_toDual.1 hij)
    exact hT this
  have h := w734561 S (a := a ∘ Fin.rev) (fun i => ha _) (w676158 hra) hT' (fun i => w000959 _)
    (w416134 hF)
  rw [w380045 S ha w736504, w380045 S ha hF, ← h]
  congr 1
  funext ω
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Equiv.sum_comp Fin.revPerm fun j => T (Fin.rev i) j * F ω j).symm

variable {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

private theorem w440889 {y a : w228079 r} (hy : w192414 n y) (ha : w192414 n a) (hfy : w518834 p y)
    (w741467 : w518834 p a) (w512847 : w369767 Z) {u v : v617641} (huv : v617641.v500975 p u ≠ v617641.v500975 p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      w497057 S n y Z v = w883580.Cone.v896483 S n y (fun ω => C *ᵥ Z ω) ∧
      w497057 S n a Z u = w883580.Cone.v896483 S n (a ∘ Fin.rev) (fun ω => C *ᵥ Z ω) := by
  rcases v with _ | v <;> rcases u with _ | u
  · exact absurd rfl huv
  · obtain ⟨T₂, h1, w944431, w978585⟩ := w582621 r (u : ZMod (p ^ n))
    have w388665 := w954222 w512847 (u : ZMod (p ^ n))
    refine ⟨(w846005 r (u : ZMod (p ^ n))).submatrix Fin.rev id,
      w500127 _ (by rw [w507908]; exact isUnit_one), ?_, ?_⟩
    · show w883580.Cone.v896483 S n (y ∘ Fin.rev) Z = _
      have e1 : w883580.Cone.v896483 S n (y ∘ Fin.rev) Z =
          w883580.Cone.v896483 S n (y ∘ Fin.rev) (fun ω => w786356 (u : ZMod (p ^ n)) (Z ω)) := by
        conv_lhs => rw [show Z = fun ω => T₂ *ᵥ w786356 (u : ZMod (p ^ n)) (Z ω) from
          funext fun ω => by simp only [w786356, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
        exact w732523 S (a := y ∘ Fin.rev) (fun i => hy _) (w180297 hfy) w944431 w978585 w388665
      have w315725 : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun i => by simp
      rw [e1, w380045 S (a := y ∘ Fin.rev) (fun i => hy _) w388665, w315725]
      rfl
    · show w883580.Cone.v896483 S n a (fun ω => w786356 (u : ZMod (p ^ n)) (Z ω)) = _
      rw [w380045 S ha w388665]
      rfl
  · obtain ⟨T₂, h1, w944431, w978585⟩ := w582621 r (v : ZMod (p ^ n))
    refine ⟨w846005 r (v : ZMod (p ^ n)), by rw [w507908]; exact isUnit_one, rfl, ?_⟩
    show w883580.Cone.v896483 S n (a ∘ Fin.rev) Z = _
    conv_lhs => rw [show Z = fun ω => T₂ *ᵥ (w846005 r (v : ZMod (p ^ n)) *ᵥ Z ω) from
      funext fun ω => by rw [Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
    exact w732523 S (a := a ∘ Fin.rev) (fun i => ha _) (w180297 w741467) w944431 w978585 (w954222 w512847 _)
  · have w713276 : ((u : ℤ) : ZMod p) ≠ (v : ZMod p) := fun h => huv (by simp only [v617641.v500975, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, w857782, w356436, w944431, w978585⟩ :=
      w040101 r (u : ZMod (p ^ n)) (v : ZMod (p ^ n)) (w264684 w713276)
    have w858106 : w369767 fun ω => C *ᵥ Z ω := w714461 w512847 hC
    refine ⟨C, hC, ?_, ?_⟩
    · show w883580.Cone.v896483 S n y (fun ω => w786356 (v : ZMod (p ^ n)) (Z ω)) = _
      simp only [w786356, h1, ← Matrix.mulVec_mulVec]
      exact w734561 S hy hfy w857782 w356436 w858106
    · show w883580.Cone.v896483 S n a (fun ω => w786356 (u : ZMod (p ^ n)) (Z ω)) = _
      rw [w380045 S ha (w954222 w512847 _)]
      have e : (fun ω => w786356 (u : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
        funext ω
        rw [Matrix.mulVec_mulVec, ← h2]
        rfl
      rw [e]
      exact w732523 S (a := a ∘ Fin.rev) (fun i => ha _) (w180297 w741467) w944431 w978585 w858106

theorem w183483 {a : w228079 r} (ha : w192414 n a) (hia : w948984 p a) (w512847 : w369767 Z) {v v' : ℤ}
    (w573381 : (v : ZMod p) = v') : w085783 S n a Z v = w085783 S n a Z v' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 w573381
  have hQ := w745841 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ∀ G : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 G →
        w883580.Cone.v896483 S n a (fun ω => w387771 M *ᵥ G ω) = w883580.Cone.v896483 S n a G)
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j,
      fun G _ => by simp only [w824511, Matrix.one_mulVec]⟩
    (fun M i y hM => w994537 S ha hia M i y hM) (k : ZMod (p ^ n))
  have h := hQ.2.2 _ (w954222 w512847 (v : ZMod (p ^ n)))
  rw [w210234] at h
  have hx : (p : ZMod (p ^ n)) * k + v = v' := by
    have : (v' : ℤ) = p * k + v := by linarith
    rw [this]
    push_cast
    ring
  unfold w085783
  rw [← h]
  congr 1
  funext ω
  simp only [w786356, Matrix.mulVec_mulVec, w700195, hx]

theorem w974247 {a : w228079 r} (ha : w192414 n a) (hc : ∀ i, a i = a 0) (w512847 : w369767 Z) (v : v617641) :
    w497057 S n a Z v = w883580.Cone.v896483 S n a Z := by
  cases v with
  | none =>
    show w883580.Cone.v896483 S n (a ∘ Fin.rev) Z = _
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [hc (Fin.rev i), hc i]
  | some v =>
    show w883580.Cone.v896483 S n a (fun ω => w846005 r (v : ZMod (p ^ n)) *ᵥ Z ω) = _
    exact w732523 S ha (fun i j μ _ => by rw [hc i.castSucc, hc i.succ]) (w747695 r _).1
      (fun i => by rw [(w747695 r _).2 i]; exact isUnit_one) w512847

theorem w995349 {y a : w228079 r} (hy : w192414 n y) (ha : w192414 n a) (hfy : w518834 p y)
    (w741467 : w518834 p a) (w512847 : w369767 Z) {u v : v617641} (huv : v617641.v500975 p u ≠ v617641.v500975 p v) :
    w530770 (w497057 S n y Z v) (w497057 S n a Z u) = w362081 p n y a := by
  obtain ⟨C, hC, h1, h2⟩ := w440889 S hy ha hfy w741467 w512847 huv
  rw [h1, h2]
  exact w883580.Cone.w241033 S (B := a ∘ Fin.rev) hy (fun i => ha _) (w714461 w512847 hC)

theorem w696372 {y a : w228079 r} (hy : w192414 n y) (ha : w192414 n a) (hfy : w518834 p y)
    (w741467 : w518834 p a) (w512847 : w369767 Z) {u v : v617641} (huv : v617641.v500975 p u ≠ v617641.v500975 p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      w497057 S n y Z v ⊞₂ w497057 S n a Z u = w883580.Cone.v896483 S n (y + a ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
  obtain ⟨C, hC, h1, h2⟩ := w440889 S hy ha hfy w741467 w512847 huv
  refine ⟨C, hC, ?_⟩
  rw [h1, h2]
  exact (w883580.Cone.w422331 S (B := a ∘ Fin.rev) hy (fun i => ha _) (w714461 w512847 hC)).symm

theorem w294078 {y : w228079 r} (hy : w192414 n y) (w932241 : w768741 p y) (w512847 : w369767 Z) (s : ℤ) :
    w085783 S n y Z s = w085783 S n y Z 0 := by
  unfold w085783
  have h0 : (fun ω => w786356 ((0 : ℤ) : ZMod (p ^ n)) (Z ω)) = Z := by
    funext ω
    simp [w786356, w582252]
  rw [h0]
  exact w732523 S hy w932241 (w747695 r _).1 (fun i => by rw [(w747695 r _).2 i]; exact isUnit_one) w512847

theorem w157749 {y a : w228079 r} (hy : w192414 n y) (ha : w192414 n a) (w512847 : w369767 Z) (v : v617641) :
    w530770 (w497057 S n y Z v) (w497057 S n a Z v) = w183652 p n y a := by
  cases v with
  | none =>
    show w530770 (w883580.Cone.v896483 S n (y ∘ Fin.rev) Z) (w883580.Cone.v896483 S n (a ∘ Fin.rev) Z) = _
    rw [w883580.Cone.w241033 S (A := y ∘ Fin.rev) (B := a ∘ Fin.rev) (fun i => hy _) (fun i => ha _) w512847]
    exact Equiv.sum_comp Fin.revPerm fun i => w883580.Cone.v376252 p n (y i) (a i)
  | some v => exact w883580.Cone.w241033 S hy ha (w954222 w512847 _)

theorem w758648 {a b : w228079 r} (ha : w192414 n a) (hb : w192414 n b) (w512847 : w369767 Z) (v : v617641) :
    w497057 S n (a + b) Z v = w497057 S n a Z v ⊞₂ w497057 S n b Z v := by
  cases v with
  | none => exact w883580.Cone.w422331 S (A := a ∘ Fin.rev) (B := b ∘ Fin.rev) (fun i => ha _) (fun i => hb _) w512847
  | some v => exact w883580.Cone.w422331 S ha hb (w954222 w512847 _)

theorem w802653 {a : w228079 r} (ha : w192414 n a) (t : ℝ≥0) (w512847 : w369767 Z) (v : v617641) :
    w497057 S n (t • a) Z v = t • w497057 S n a Z v := by
  cases v with
  | none => exact w883580.Cone.w273869 S (A := a ∘ Fin.rev) (fun i => ha _) t w512847
  | some v => exact w883580.Cone.w273869 S ha t (w954222 w512847 _)

theorem w119199 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (v : v617641) : v050344 Z (w497057 S n a Z v) := by
  cases v with
  | none => exact w883580.Cone.w320221 S (A := a ∘ Fin.rev) (fun i => ha _) w512847
  | some v =>
    exact (w883580.Cone.w320221 S ha (w954222 w512847 (v : ZMod (p ^ n)))).mono
      (w894829.w733382 (w786356 (v : ZMod (p ^ n))) Z)

theorem w328026 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (v : v617641) : w521195 (w497057 S n a Z v) := by
  cases v with
  | none => exact (w883580.Cone.w339247 S (A := a ∘ Fin.rev) fun i => ha _).w252960 Z w512847
  | some v => exact (w883580.Cone.w339247 S ha).w252960 _ (w954222 w512847 _)

theorem w166807 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (v : v617641) {u : W.M.F} (hu : w406324 u) :
    0 ≤ w530770 (w497057 S n a Z v) u := by
  cases v with
  | none => exact w142350 S (A := a ∘ Fin.rev) (fun i => ha _) w512847 hu
  | some v => exact w142350 S ha (w954222 w512847 _) hu

theorem w780333 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (v : v617641) (B : w036615) :
    -w790473 p n a ≤ w530770 (w497057 S n a Z v) (B.v480196 W) := by
  cases v with
  | none =>
    have h := w883580.Cone.w135128 S (A := a ∘ Fin.rev) (fun i => ha _) w512847 B
    have hm : ∑ α, w883580.Cone.v296260 p n ((a ∘ Fin.rev) α) = w790473 p n a :=
      Equiv.sum_comp Fin.revPerm fun i => w883580.Cone.v296260 p n (a i)
    rw [hm] at h
    exact h
  | some v => exact w883580.Cone.w135128 S ha (w954222 w512847 _) B

theorem w510701 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) {g : w328301} {v : ℤ}
    (hg : w205776 g Z = fun ω => w786356 (v : ZMod (p ^ n)) (Z ω)) (s : ℤ) :
    g • w085783 S n a Z s = w085783 S n a Z (s + v) := by
  unfold w085783
  rw [(w883580.Cone.w339247 S ha).eqv g _ (w954222 w512847 _)]
  congr 1
  funext ω
  show w786356 (s : ZMod (p ^ n)) (w205776 g Z ω) = _
  simp only [hg, w786356, Matrix.mulVec_mulVec, w700195, Int.cast_add]

end w920300.w047857
