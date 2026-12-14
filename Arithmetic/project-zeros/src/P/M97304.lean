module

public import P.M00513
public import P.M23067
public import P.M76808
public import P.M10674
public import P.M28661
public import P.M74183
public import P.M70893
public import P.M68071
public import P.M14974
public import P.M94734
public import P.M71103
public import P.M65838
public import P.M77547
public import P.M91936

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

namespace w403110

section Vars

variable {Γ₁ Γ₂ : Type}

theorem w610550 {Z : w131897 → Γ₁} {Z' : w131897 → Γ₂} (h : Loc Z) (h' : w704569 Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => h' x y (hI hxy)⟩

theorem w617126 {Z : w131897 → Γ₁} {Z' : w131897 → Γ₂} (h : Loc Z) (h' : Loc Z') : Loc (v908891 Z Z') := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, w513829⟩ := h'
  refine ⟨I ∪ J, fun x y hxy => ?_⟩
  have h1 : Z x = Z y := hI fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inl hi)
  have h2 : Z' x = Z' y := w513829 fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inr hi)
  show (Z x, Z' x) = (Z y, Z' y)
  rw [h1, h2]

theorem w068157 {P P' : w131897 → Prop} (h : ∀ o, P o → P' o) : v780494 P ≤ v780494 P' :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

end Vars

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def w667821 (v : v617641) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) where
  toFun p := (p.1, w177996 p.2 (w927692 v (lift p.1)))
  invFun p := (p.1, w177996 p.2 (-w927692 v (lift p.1)))
  left_inv p := Prod.ext rfl (funext fun α => by simp [w177996])
  right_inv p := Prod.ext rfl (funext fun α => by simp [w177996])

theorem w986243 (v : v617641) {X : w131897 → ∀ α, ZMod (q' α)} {U : w131897 → ∀ α, ZMod (q α)} (h : w369767 (v908891 X U)) :
    w369767 (v908891 X fun o => w177996 (U o) (w927692 v (lift (X o)))) :=
  w063112.w523873 h (w667821 v)

theorem w584309 (v : v617641) {X : w131897 → ∀ α, ZMod (q' α)} {A : w131897 → ∀ α, ZMod (q α)}
    (h : w369767 (v908891 X A)) : w369767 (v908891 X fun o => w177996 (A o) (-w927692 v (lift (X o)))) :=
  w063112.w523873 h (w667821 v).symm

def w962336 (ρ₀ : ℝ≥0) (U : w131897 → ∀ α, ZMod (q α)) : w.A.M.F :=
  w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (U o)) ⊞₂
    ρ₀ • w851296 w.A.tow058570 U

theorem w622914 (ρ₀ : ℝ≥0) {U : w131897 → ∀ α, ZMod (q α)} (hU : Loc U) : v050344 U (w962336 (w := w) ρ₀ U) := by
  refine w849039.w005887 ?_ (w849039.w979112 (w866599 hU) ρ₀)
  exact w848504.w381257 (w140289 U).1 fun i _ =>
    v050344.mono (w866599 (w610550 hU fun _ _ h => congrArg (w242337 i) h)) fun _ _ h => congrArg (w242337 i) h

theorem w733413 (ρ₀ : ℝ≥0) {U : w131897 → ∀ α, ZMod (q α)} (hU : Loc U) : (w962336 (w := w) ρ₀ U).v463997 = 0 := by
  unfold w962336
  rw [w560912.w115079, w560912.w064075, v477383.w521421 _ hU, mul_zero, add_zero, w883580.w586851]
  exact Finset.sum_eq_zero fun i _ =>
    v477383.w521421 _ (w610550 hU fun _ _ h => congrArg (w242337 i) h)

theorem w015721 {T : Type} (π : (∀ α, ZMod (q α)) → T) {U U' : w131897 → ∀ α, ZMod (q α)} (hU : Loc U)
    (hU' : Loc U') {τ S : ℝ} (hτ : 0 ≤ τ) (h : v780494 (fun o => U o ≠ U' o) ≤ τ)
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (w851296 w.A.tow058570 fun o => π (U o)) (w851296 w.A.tow058570 fun o => π (U' o)) ≤ 2 * w001460 τ S := by
  classical
  have hl : ∀ {V : w131897 → ∀ α, ZMod (q α)}, Loc V → Loc fun o => π (V o) := fun hV =>
    w610550 hV fun _ _ h => congrArg π h
  have hp : ∀ {V V' : w131897 → ∀ α, ZMod (q α)}, v780494 (fun o => V o ≠ V' o) ≤ τ →
      v780494 (fun o => π (V o) ≠ id (π (V' o))) ≤ τ := fun hV =>
    (w068157 fun o ho he => ho (by rw [he]; rfl)).trans hV
  have h' : v780494 (fun o => U' o ≠ U o) ≤ τ :=
    (w068157 fun o ho he => ho he.symm).trans h
  have hc : Real.log ((Finset.univ.image π).card : ℝ) ≤ S := by
    have h1 : ((Finset.univ.image π).card : ℝ) ≤ ∏ α, (q α : ℝ) := by
      have := Finset.card_image_le (s := Finset.univ) (f := π)
      rw [Finset.card_univ, Fintype.card_pi] at this
      simp only [ZMod.card] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) < (Finset.univ.image π).card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image π)
    exact (Real.log_le_log h0 h1).trans hS
  exact w883580.w460648 w.A.tow058570 (hl hU) (hl hU') id id (Finset.univ.image π)
    (Finset.univ.image π) (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _))
    (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _)) hτ (hp h) (hp h') hc hc

theorem w712763 (ρ₀ : ℝ≥0) {U U' : w131897 → ∀ α, ZMod (q α)} (hU : Loc U) (hU' : Loc U') {τ S : ℝ}
    (hτ : 0 ≤ τ) (h : v780494 (fun o => U o ≠ U' o) ≤ τ) (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (w962336 (w := w) ρ₀ U) (w962336 ρ₀ U') ≤ 2 * ((r : ℝ) + ρ₀) * w001460 τ S := by
  have w908846 : ∀ i : ℕ, dist (w851296 w.A.tow058570 fun o => w242337 i (U o))
      (w851296 w.A.tow058570 fun o => w242337 i (U' o)) ≤ 2 * w001460 τ S := fun i =>
    w015721 (w242337 i) hU hU' hτ h hS
  have w491845 : dist (w851296 w.A.tow058570 U) (w851296 w.A.tow058570 U') ≤ 2 * w001460 τ S :=
    w015721 id hU hU' hτ h hS
  unfold w962336
  calc _ ≤ dist (w381257 (Finset.range r) fun i => w851296 w.A.tow058570 fun o => w242337 i (U o))
          (w381257 (Finset.range r) fun i => w851296 w.A.tow058570 fun o => w242337 i (U' o)) +
        dist (ρ₀ • w851296 w.A.tow058570 U) (ρ₀ • w851296 w.A.tow058570 U') := w903466.w933315 _ _ _ _
    _ ≤ ∑ i ∈ Finset.range r, dist (w851296 w.A.tow058570 fun o => w242337 i (U o))
          (w851296 w.A.tow058570 fun o => w242337 i (U' o)) +
        ρ₀ * dist (w851296 w.A.tow058570 U) (w851296 w.A.tow058570 U') :=
      add_le_add (w121177 _ _ _) (le_of_eq (w903466.v039638 _ _ _))
    _ ≤ ∑ _i ∈ Finset.range r, 2 * w001460 τ S + ρ₀ * (2 * w001460 τ S) :=
      add_le_add (Finset.sum_le_sum fun i _ => w908846 i) (mul_le_mul_of_nonneg_left w491845 ρ₀.2)
    _ = 2 * ((r : ℝ) + ρ₀) * w001460 τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem w782193 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α))) {X : w131897 → ∀ α, ZMod (q' α)}
    {U : w131897 → ∀ α, ZMod (q α)} (h : w369767 (v908891 X U)) :
    (v493246 q' v ρ₀ Y).Y X = w831599 X (Y.Y (fun o => w177996 (U o) (w927692 v (lift (X o)))) ⊞₂ w962336 ρ₀ U) :=
  v477383.w870069 (w822288 v ρ₀ Y) X U h

theorem w450889 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α))) {X : w131897 → ∀ α, ZMod (q' α)}
    {A : w131897 → ∀ α, ZMod (q α)} (h : w369767 (v908891 X A)) :
    (v493246 q' v ρ₀ Y).Y X =
      w831599 X (Y.Y A ⊞₂ w962336 ρ₀ fun o => w177996 (A o) (-w927692 v (lift (X o)))) := by
  rw [w782193 v ρ₀ Y (w584309 v h)]
  have hb : (fun o => w177996 (w177996 (A o) (-w927692 v (lift (X o)))) (w927692 v (lift (X o)))) = A :=
    funext fun o => funext fun α => by simp [w177996]
  rw [hb]

end w403110

open w403110

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w074270 (v : v617641) (ρ₀ : ℝ≥0) {Y Y' : w889322 w (∀ α, ZMod (q α))} {e : ℝ} (h : w623087 Y Y' e) :
    w623087 (v493246 q' v ρ₀ Y) (v493246 q' v ρ₀ Y') e := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := w264918 (∀ α, ZMod (q α)) hX.1
  have w651203 : w369767 (v908891 X U) := w250976.mpr ⟨hX, hU, hUX.symm⟩
  have hA := w063112.w949131 (w986243 v w651203)
  rw [w782193 v ρ₀ Y w651203, w782193 v ρ₀ Y' w651203]
  exact (w849039.w207485 _ _ _).trans ((w849039.w478103 _ _ _).trans (h _ hA))

theorem w201624 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    v974137 (v493246 q' v ρ₀ Y) S (2 * (r + ρ₀)) 0 := by
  intro X X' hX hX' τ w551961 _ hτ
  obtain ⟨A, hA, w611673⟩ := w264918 (∀ α, ZMod (q α)) (w617126 hX.1 hX'.1)
  have w493827 : w369767 (v908891 X A) := w250976.mpr
    ⟨hX, hA, (w611673.mono (w063112.w656511 A) (w063112.w918754 X X')).symm⟩
  have w280466 : w369767 (v908891 X' A) := w250976.mpr
    ⟨hX', hA, (w611673.mono (w063112.w656511 A) (w063112.w240671 X X')).symm⟩
  have w990265 : ∀ Z : w131897 → ∀ α, ZMod (q' α),
      w704569 (fun o => w177996 (A o) (-w927692 v (lift (Z o)))) (v908891 A Z) := fun Z ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [h1, h2]
  have hloc : ∀ Z : w131897 → ∀ α, ZMod (q' α), Loc Z → Loc fun o => w177996 (A o) (-w927692 v (lift (Z o))) :=
    fun Z w512847 => w610550 (w617126 hA.1 w512847) (w990265 Z)
  have hfix : ∀ Z : w131897 → ∀ α, ZMod (q' α), Loc Z →
      v050344 (v908891 A Z) (Y.Y A ⊞₂ w962336 ρ₀ fun o => w177996 (A o) (-w927692 v (lift (Z o)))) := fun Z w512847 =>
    w849039.w005887 (v050344.mono (Y.fix A hA) (w063112.w918754 A Z))
      (v050344.mono (w622914 ρ₀ (hloc Z w512847)) (w990265 Z))
  rw [w450889 v ρ₀ Y w493827, w450889 v ρ₀ Y w280466,
    ← w849039.w507686 w611673 (w063112.w918754 X X') (hfix X hX.1),
    ← w849039.w507686 w611673 (w063112.w240671 X X') (hfix X' hX'.1)]
  have w531659 : v780494 (fun o => w177996 (A o) (-w927692 v (lift (X o))) ≠ w177996 (A o) (-w927692 v (lift (X' o))))
      ≤ τ := (w068157 fun o ho he => ho (by rw [he])).trans hτ
  have hd := w712763 (w := w) ρ₀ (hloc X hX.1) (hloc X' hX'.1) w551961 w531659 hS
  calc _ ≤ _ := w849039.w207485 _ _ _
    _ ≤ _ := w849039.w834225 _ _ _
    _ ≤ 2 * ((r : ℝ) + ρ₀) * w001460 τ S := hd
    _ = 0 + 2 * ((r : ℝ) + ρ₀) * w001460 τ S := (zero_add _).symm

theorem w080899 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (v : v617641) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : w889322 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2 ≤ S₁)
    (hD : D + (r + 2) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : v542217 Y R D o) :
    v542217 (v493246 q' v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2)
      (D + (r + 2) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 3) * δ) := by
  have h0 : 0 ≤ S₁ ^ 6 * Real.log S :=
    mul_nonneg (pow_nonneg (by linarith [hr.w890057]) 6) (Real.log_nonneg (by linarith [hr.w414919]))
  have hpre := w740131.w468996 (q' := q') hr v ρ₀ hρ hσ w249129 hH (by linarith) (by linarith) h
  refine w975957 (w091555 hr (by linarith) (by linarith) hpre) ?_ ?_ ?_
  · linarith [hr.w922889]
  · linarith
  · linarith

theorem w251047 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α))) :
    w117493 (v493246 q' v ρ₀ Y) ≤ w117493 Y := by
  obtain ⟨X, -, -, hX, -⟩ := w945056 (∀ α, ZMod (q' α)) ∅
  obtain ⟨U, hU, hUX⟩ := w264918 (∀ α, ZMod (q α)) hX.1
  have w651203 : w369767 (v908891 X U) := w250976.mpr ⟨hX, hU, hUX.symm⟩
  have hA := w063112.w949131 (w986243 v w651203)
  rw [v477383.w865476 _ X hX, v477383.w865476 Y _ hA, w782193 v ρ₀ Y w651203]
  have hQ : w831599 X (w962336 (w := w) ρ₀ U) = 0 := by
    rw [w821894 hUX.symm (w622914 ρ₀ hU.1)]
    have hm := v155653.w188791 (A := w.A) (w962336 ρ₀ U)
    rw [w733413 ρ₀ hU.1, abs_zero] at hm
    exact w903466.w196176.mp (le_antisymm hm (w903466.w603083 _))
  calc w225675 (w831599 X (Y.Y _ ⊞₂ w962336 ρ₀ U)) = dist (w831599 X (Y.Y _ ⊞₂ w962336 ρ₀ U)) (w831599 X (w962336 ρ₀ U)) := by
        rw [hQ]; rfl
    _ ≤ dist (Y.Y _ ⊞₂ w962336 ρ₀ U) (w962336 ρ₀ U) := w849039.w207485 _ _ _
    _ = w225675 (Y.Y _) := by rw [w903466.w661912, dist_comm, w903466.w809199]

end w920300.v173046
