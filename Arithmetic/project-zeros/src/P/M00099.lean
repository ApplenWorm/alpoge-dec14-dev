module

public import P.M13618
public import P.M55972
public import P.M41967
public import P.M50049
public import P.M62551
public import P.M80661
public import P.M14974
public import P.M44795
public import P.M26091
public import P.M64211
public import P.M52545
public import P.M95603
public import P.M22129
public import P.M16394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w138643

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983
open w357961.w560388 Matrix v767560

variable {w : w883580.w178017}

section Gen
variable {K : Type} [Field K] {W : w058570 K} {ι : Type}

theorem w347644 (S : Set W.M.F) (h0 : (0 : W.M.F) ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, x ⊞₂ y ∈ S)
    (s : Finset ι) (u : ι → W.M.F) (hu : ∀ i ∈ s, u i ∈ S) : w381257 s u ∈ S := by
  unfold w381257
  have : ∀ l : List ι, (∀ i ∈ l, u i ∈ S) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ S := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      exact hb _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact this _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w698226 (g : w328301) (s : Finset ι) (u : ι → W.M.F) : g • w381257 s u = w381257 s fun i => g • u i := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp [w834850]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w497732, ih]

theorem w765001 (s : Finset ι) (u u' : ι → W.M.F) :
    dist (w381257 s u) (w381257 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold w381257
  have : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map u').foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)
  exact (this _).trans (le_of_eq (Finset.sum_map_toList s fun i => dist (u i) (u' i)))

end Gen


section Table
variable (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {r : ℕ}

theorem w954222 {Z : w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (w512847 : w369767 Z) (u : ℤ) :
    w369767 fun o => w786356 (u : ZMod ((P : ℕ) ^ n)) (Z o) := by
  refine w512847.comp (w904530 (w846005 r (u : ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom fun y => ⟨w846005 r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y, ?_⟩)
  show w846005 r (u : ZMod ((P : ℕ) ^ n)) *ᵥ (w846005 r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, w700195, add_neg_cancel, w582252, Matrix.one_mulVec]

theorem w260725 {a : w228079 r} (ha : w192414 n a) (v : v617641) :
    Eqv fun Z : w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n) => w497057 (w.sys P h7) n a Z v := by
  intro g Z w512847
  cases v with
  | none => exact (w883580.Cone.w339247 (w.sys P h7) fun i => ha (Fin.rev i)).eqv g Z w512847
  | some u => exact (w883580.Cone.w339247 (w.sys P h7) ha).eqv g _ (w954222 P n w512847 u)

theorem w373999 {a : w228079 r} (ha : w192414 n a) {ϱ : ℝ≥0} (w041845 : ∀ i, ∀ μ ∈ v383305 (P : ℕ), a i 0 μ ≤ ϱ)
    (v : v617641) {Z₁ Z₂ : w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : w369767 Z₁) (h₂ : w369767 Z₂) :
    dist (w497057 (w.sys P h7) n a Z₁ v) (w497057 (w.sys P h7) n a Z₂ v) ≤ 4 * ϱ * √(H fun o => Z₁ o - Z₂ o) := by
  cases v with
  | none =>
    exact w883580.Cone.w979182 (w.sys P h7) (fun i => ha (Fin.rev i)) (fun i μ hμ => w041845 (Fin.rev i) μ hμ) h₁ h₂
  | some u =>
    refine (w883580.Cone.w979182 (w.sys P h7) ha w041845 (w954222 P n h₁ u) (w954222 P n h₂ u)).trans ?_
    gcongr
    refine w899499 ((h₁.1.v908891 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
    simp only [w786356, ← Matrix.mulVec_sub]
    exact congrArg _ h

end Table

section w771790
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)

theorem w101682 {E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (φ : Φ) :
    w369767 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  classical
  refine hE.comp (w904530 (AddMonoidHom.pi fun l : Fin (r + 1) =>
    Pi.evalAddMonoidHom (fun _ : Φ × Fin (r + 1) => ZMod ((P : ℕ) ^ n)) (φ, l)) fun y =>
      ⟨fun α => if α.1 = φ then y α.2 else 0, ?_⟩)
  funext l
  show (if (φ, l).1 = φ then y (φ, l).2 else 0) = y l
  simp

theorem w864002 (h7 : 7 ≤ (P : ℕ)) (a : Φ → w228079 r) (ha : ∀ φ, w192414 n (a φ)) (v : v617641)
    {E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (g : w328301) :
    g • w334957 (w := w) P n a E v = w334957 (w := w) P n a (w205776 g E) v := by
  unfold w334957
  simp only [h7, ↓reduceDIte]
  rw [w698226]
  refine w660159 fun φ _ => ?_
  exact w260725 P h7 n (ha φ) v g _ (w101682 P n hE φ)

theorem w487622 (h7 : 7 ≤ (P : ℕ)) (a : Φ → w228079 r) (ha : ∀ φ, w192414 n (a φ)) {ϱ : ℝ≥0}
    (w041845 : ∀ φ i, ∀ μ ∈ v383305 (P : ℕ), a φ i 0 μ ≤ ϱ) (v : v617641)
    {E₁ E₂ : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : w369767 E₁) (h₂ : w369767 E₂) :
    dist (w334957 (w := w) P n a E₁ v) (w334957 (w := w) P n a E₂ v) ≤
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
  unfold w334957
  simp only [h7, ↓reduceDIte]
  refine (w765001 _ _ _).trans ?_
  have hsum : ∑ _φ : Φ, (4 * (ϱ : ℝ) * √(H fun o => E₁ o - E₂ o)) =
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun φ _ => ?_
  refine (w373999 P h7 n (ha φ) (w041845 φ) v (w101682 P n h₁ φ) (w101682 P n h₂ φ)).trans ?_
  gcongr
  refine w899499 ((h₁.1.v908891 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
  funext l
  have := congrFun h (φ, l)
  simpa using this

end w771790

section w623087
variable {K : Type} [Field K] {W : w058570 K}

theorem w865409 {Γ : Type} (Z : w131897 → Γ) {η : ℝ} {u : W.M.F}
    (h : ∀ g : w328301, w205776 g Z = Z → dist (g • u) u ≤ η) : ∃ q : W.M.F, v050344 Z q ∧ dist q u ≤ η := by
  let G : Subgroup w328301 := w006465 (Setoid.ker Z)
  have : IsIsometricSMul G W.M.F := ⟨fun c => isometry_smul W.M.F (c : w328301)⟩
  have hK : w248633 (Set.univ : Set W.M.F) :=
    ⟨isClosed_univ, fun _ _ _ _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩
  obtain ⟨q, -, hq, w396826⟩ := w545414 (G := G) hK u η (fun _ => Set.mem_univ _)
    (fun c => h c.1 (w361524.2 c.2))
  exact ⟨q, fun c hc => hq ⟨c, w361524.1 hc⟩, w396826⟩

end w623087


section w429172

theorem w003893 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {A : w131897 → ∀ α, ZMod (q α)} (hA : w369767 A) : w380137 fun α o => A o α := by
  have hU : w369767 fun o α => (fun α o => A o α) α o := hA
  refine ⟨fun α => (w644756 hU α).1, fun c => ?_⟩
  have h1 : v780494 (fun ω => ∀ α, A ω α = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hA.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, v780494 (fun ω => A ω α = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(w644756 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem w092505 {A : w131897 → ∀ α, ZMod (Q α)} (hA : w369767 A) (i : ℕ) :
    w369767 fun o => w242337 i (A o) := by
  classical
  refine hA.comp (w904530 (AddMonoidHom.pi fun p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} =>
    Pi.evalAddMonoidHom (fun α => ZMod (Q α)) (p.1, p.2.1)) fun y =>
      ⟨fun α => if h : (α.2 : ℕ) ≤ i then y (α.1, ⟨α.2, h⟩) else 0, ?_⟩)
  funext p
  show (if h : (p.2.1 : ℕ) ≤ i then y (p.1, ⟨p.2.1, h⟩) else 0) = y p
  simp only [p.2.2, ↓reduceDIte]

theorem w667449 (P : Nat.Primes) (ρ₀ : ℝ≥0) {A : w131897 → ∀ α, ZMod (Q α)} (hA : w369767 A) :
    w521195 (w922794 (w := w) P ρ₀ A) ∧ v050344 A (w922794 (w := w) P ρ₀ A) := by
  classical
  set W := (w.core P).W'
  have hL : ∀ α, Loc fun o => A o α := fun α => hA.1.comp fun x => x α
  obtain ⟨𝒦, w209780, hmem, hN⟩ := w525773 (W := W) (w003893 hA) (x := fun α => w851296 W fun o => A o α)
    fun α => ⟨w386961 (hL α), w866599 (hL α)⟩
  have w908846 : ∀ i, w851296 W (fun o => w242337 i (A o)) ∈ 𝒦 := fun i => by
    have hU := w092505 hA i
    have w467514 : ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, Loc fun o => w242337 i (A o) p :=
      fun p => hU.1.comp fun x => x p
    have hm := w883580.w231015 W (w003893 hU) w467514
    rw [show (w851296 W fun o => w242337 i (A o)) = w851296 W (fun ω j => w242337 i (A ω) j) from rfl, ← hm]
    exact w347644 𝒦 w209780.zero w209780.box _ _ fun p _ => w209780.smul _ _ (hmem (p.1, p.2.1))
  have w264725 : w851296 W A ∈ 𝒦 := by
    have hm := w883580.w231015 W (w003893 hA) hL
    rw [show w851296 W A = w851296 W (fun ω j => A ω j) from rfl, ← hm]
    exact w347644 𝒦 w209780.zero w209780.box _ _ fun p _ => w209780.smul _ _ (hmem p)
  have w141082 : w922794 (w := w) P ρ₀ A ∈ 𝒦 :=
    w209780.box _ (w347644 𝒦 w209780.zero w209780.box _ _ fun i _ => w908846 i) _ (w209780.smul _ _ w264725)
  refine ⟨hN _ w141082, ?_⟩
  have hS0 : v050344 A (0 : W.M.F) := fun g _ => w834850 g
  have w773264 : ∀ x : W.M.F, v050344 A x → ∀ y : W.M.F, v050344 A y → v050344 A (x ⊞₂ y) := fun x hx y hy g hg => by
    rw [w497732, hx g hg, hy g hg]
  have w961691 : ∀ (c : ℝ≥0) (x : W.M.F), v050344 A x → v050344 A (c • x) := fun c x hx g hg => by
    rw [smul_comm, hx g hg]
  refine w773264 _ (w347644 {y | v050344 A y} hS0 w773264 _ _ fun i _ => ?_) _ (w961691 _ _ (w866599 hA.1))
  exact (w866599 (hA.1.comp fun x => w242337 i x)).mono fun o o' h => by simp only [Function.comp, h]

end w429172


section w631239
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q' : Φ × Fin (r + 1) → ℕ}

theorem w201666 {sc : w816080} (w890153 : w648824.w841544 sc) (P : Nat.Primes) (w572634 : P ∈ sc.ω.S)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ α, ZMod (Q' α)) (hX : Loc X)
    (E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : w369767 E)
    (w669738 : ∀ α, v780494 (fun o => E o α ≠ w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T)
    (g : w328301) (hg : w205776 g X = X) :
    √(H fun o => E o - w205776 g E o) ≤ 2 * sc.e := by
  classical
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN
  set R : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o α => (((X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    with hR
  have w073579 : w205776 g R = R := by
    show (fun o α => (((w205776 g X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))) = R
    rw [hg]
  have hLE : Loc E := hE.1
  have w646408 : Loc R := hX.comp fun x α => (((x α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  set π₁ := v780494 fun o => E o ≠ R o with hπ₁
  have w748254 : π₁ ≤ N * (sc.τ / sc.T) := by
    calc π₁ ≤ v780494 (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ R o α) :=
          w883580.w768344.w353075 fun o h => by
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), v780494 (fun o => E o α ≠ R o α) :=
          w883580.w370327 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.τ / sc.T := Finset.sum_le_sum fun α _ => w669738 α
      _ = N * (sc.τ / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hπ₂ : v780494 (fun o => w205776 g E o ≠ R o) = π₁ := by
    have hloc : Loc fun o => E o ≠ R o := (hLE.v908891 w646408).comp fun x => x.1 ≠ x.2
    rw [hπ₁, ← w428642 g hloc]
    congr 1
    funext o
    show (w205776 g E o ≠ R o) = (w205776 g E o ≠ w205776 g R o)
    rw [w073579]
  set D := fun o => E o - w205776 g E o with hD
  have w114902 : Loc D := (hLE.v908891 (hE.w205776 g).1).comp fun x => x.1 - x.2
  set π := v780494 fun o => D o ≠ 0 with hπ
  have w529472 : π ≤ 2 * (N * (sc.τ / sc.T)) := by
    calc π ≤ v780494 (fun o => E o ≠ R o ∨ w205776 g E o ≠ R o) :=
          w883580.w768344.w353075 fun o h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by simp only [hD, hc.1, hc.2, sub_self])
      _ ≤ π₁ + v780494 (fun o => w205776 g E o ≠ R o) := w883580.w768344.w735269 _ _
      _ ≤ 2 * (N * (sc.τ / sc.T)) := by rw [hπ₂]; linarith
  have hF := w304879 w114902 0
  set L := Real.log (Fintype.card (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n))) with hL
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w551961 := sc.w282656
  have hu := w920300.w648824.w261272.w341620 w890153
  have hc3 := w920300.w648824.w261272.w542251 (sc := sc)
  set u := sc.T ^ (1 / 1000 : ℝ) with w428303
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
  have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have w011886 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have w025899 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) w768970
  have w981415 : (sc.n : ℝ) * Real.log sc.Y ≤ u := w890153.2.1
  have w683593 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul_of_nonneg_left w025899 (Nat.cast_nonneg _)) w981415
  have w102878 : L = N * (sc.n * Real.log ((P : ℕ) : ℝ)) := by
    rw [hL, Fintype.card_fun, ZMod.card, ← hN]
    push_cast
    rw [Real.log_pow, Real.log_pow]
  have w262360 : 0 ≤ L := by rw [w102878]; positivity
  have w161208 : L ≤ u * u := by
    rw [w102878]
    exact mul_le_mul hnm w683593 (by positivity) hu0
  have w452736 : 0 ≤ π := w063112.w814336 _
  have w735590 : 0 < sc.T := by linarith
  have w544724 : π ≤ 2 * u * sc.τ / sc.T := by
    have : 2 * (N * (sc.τ / sc.T)) ≤ 2 * (u * (sc.τ / sc.T)) := by gcongr
    calc π ≤ 2 * (u * (sc.τ / sc.T)) := w529472.trans this
      _ = 2 * u * sc.τ / sc.T := by ring
  have w908112 : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := hc3
  have w951511 : sc.τ ≤ sc.e ^ 4 := by
    have : sc.τ ≤ sc.τ * sc.T ^ 3 := le_mul_of_one_le_right w551961.le (one_le_pow₀ (by linarith))
    linarith
  have w070823 : u ≤ sc.T := by linarith
  have w237831 : π ≤ sc.τ := by
    refine w544724.trans ?_
    rw [div_le_iff₀ w735590]
    nlinarith
  have w193989 : π * L ≤ sc.e ^ 4 := by
    have h1 : π * L ≤ (2 * u * sc.τ / sc.T) * (u * u) := mul_le_mul w544724 w161208 w262360 (by positivity)
    have h2 : (2 * u * sc.τ / sc.T) * (u * u) ≤ sc.τ * sc.T ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ w735590]
      have hu3 : u * u * u ≤ sc.T * sc.T * sc.T := by
        have := mul_le_mul w070823 w070823 hu0 (by linarith)
        exact mul_le_mul this w070823 hu0 (by positivity)
      have w944431 : 2 * sc.T ^ 3 ≤ sc.T ^ 4 := by nlinarith [pow_pos w735590 3]
      nlinarith [mul_le_mul_of_nonneg_left hu3 w551961.le]
    linarith
  have w827350 := w920300.w648824.w261272.w363831 (sc := sc) w452736 (w237831.trans w951511) w193989
  have hH : H D ≤ (2 * sc.e) ^ 2 := hF.trans w827350
  calc √(H D) ≤ √((2 * sc.e) ^ 2) := Real.sqrt_le_sqrt hH
    _ = 2 * sc.e := Real.sqrt_sq (by linarith [sc.w126749])

end w631239


end w920300.w138643
