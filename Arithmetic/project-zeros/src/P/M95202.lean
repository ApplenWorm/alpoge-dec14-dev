module

public import P.M22682
public import P.M00099
public import P.M47972
public import P.M44202
public import P.M58996
public import P.M01645
public import P.M24116

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Pair

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

private theorem w331715 (ρ₀ : ℝ≥0) :
    (∑ i ∈ Finset.range r, ∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0)) + ρ₀ • 1 =
      wt ρ₀ := by
  classical
  funext α
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, wt]
  congr 1
  have hk : ∀ i, (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
      (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0) α) =
      if (α.2 : ℕ) ≤ i then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [Finset.sum_eq_single (α.1, ⟨α.2, h⟩)]
      · simp
      · rintro ⟨a, b⟩ _ w713276
        rw [Pi.single_apply, ite_eq_right_iff]
        rintro rfl
        exact absurd rfl w713276
      · simp
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact absurd k.2.2 h
  simp only [hk]
  rw [Finset.sum_boole]
  have : (Finset.range r).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem w955252 {K : Type} [Field K] (W : w058570 K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (ρ₀ : ℝ≥0)
    (A : w131897 → ∀ α, ZMod (Q α)) (hA : w369767 A) :
    w381257 (Finset.range r) (fun i => w851296 W fun o => w242337 i (A o)) ⊞₂ ρ₀ • w851296 W A =
      w392675 W (fun α o => A o α) (wt ρ₀) := by
  classical
  have hI : w380137 (fun α o => A o α) := w920300.w138643.w003893 hA
  have hL : ∀ α, Loc (fun o => A o α) := fun α => hA.1.comp fun x => x α
  have w908846 : (fun i => w851296 W fun o => w242337 i (A o)) = fun i =>
      w392675 W (fun α o => A o α) (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) 1) := by
    funext i
    exact w582714 W hK hI hL (fun k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (k.1, k.2.1))
      (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [Subtype.ext h2])
  have w264725 : w851296 W A = w392675 W (fun α o => A o α) 1 := (w231015 W hI hL).symm
  rw [w908846, w685882 W hK hI hL, w264725, ← w568908, ← w794198 W hK hI hL, w331715]

private theorem w491507 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0) : w849085 n (c • a) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h3 m μ) (by positivity)
  · rw [Pi.smul_apply, h4 m hm, _root_.smul_zero]

private theorem w036414 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {m : ℕ} [NeZero m]
    {E : w131897 → Φ × Fin (r + 1) → ZMod m} {A : w131897 → ∀ α, ZMod (Q α)} (h : w369767 (v908891 E A))
    (x y : Φ × Fin (r + 1) → W.M.F) (hx : ∀ α, w521195 (x α) ∧ v050344 (fun o => E o α) (x α))
    (hy : ∀ α, w521195 (y α) ∧ v050344 (fun o => A o α) (y α)) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ α, y α ∈ 𝒦 := by
  classical
  let Γ : (Φ × Fin (r + 1)) ⊕ (Φ × Fin (r + 1)) → Type := Sum.elim (fun _ => ZMod m) fun α => ZMod (Q α)
  let _ : ∀ s, Fintype (Γ s) := fun s => Sum.rec (motive := fun s => Fintype (Γ s))
    (fun _ => (inferInstance : Fintype (ZMod m))) (fun α => (inferInstance : Fintype (ZMod (Q α)))) s
  let Z : ∀ s, w131897 → Γ s := fun s => Sum.rec (motive := fun s => w131897 → Γ s) (fun α o => E o α) (fun α o => A o α) s
  let e : (Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α)) ≃ ∀ s, Γ s := (Equiv.sumPiEquivProdPi Γ).symm
  have hU : w369767 fun o s => Z s o := by
    have h' := w063112.w523873 h e
    convert h' using 1
    funext o s
    cases s <;> rfl
  have hI : w380137 Z := ((w834876 (E := Z)).1 hU).2
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := W) hI
    (x := fun s => Sum.rec (motive := fun _ => W.M.F) x y s)
    (fun s => Sum.rec (motive := fun s => w521195 (Sum.rec (motive := fun _ => W.M.F) x y s) ∧
      v050344 (Z s) (Sum.rec (motive := fun _ => W.M.F) x y s)) hx hy s)
  exact ⟨𝒦, w209780, fun α => hmem (Sum.inl α), fun α => hmem (Sum.inr α)⟩

theorem w814566 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, w849085 n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (F : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (A : w131897 → ∀ α, ZMod (Q α))
    (hI : w380137 (fun α => v908891 (fun o => F o α) (fun o => A o α)))
    (hU : ∀ α, w369767 (v908891 (fun o => F o α) (fun o => A o α)))
    (κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ n)) :
    w381257 Finset.univ (fun α => w255659 (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂
        w392675 (w.core P).W' (fun α o => A o α) (wt ρ₀) =
      w381257 Finset.univ (fun α => w255659 (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α) ⊞₂
        w392675 (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  set W := (w.core P).W'
  have hV : w369767 fun o α => (F o α, A o α) :=
    (w834876 (E := fun α => v908891 (fun o => F o α) (fun o => A o α))).2 ⟨hU, hI⟩
  let w855738 : (∀ α, ZMod ((P : ℕ) ^ n) × ZMod (Q α)) ≃ (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun v => (fun α => (v α).1, fun α => (v α).2), invFun := fun q α => (q.1 α, q.2 α),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have w786050 : w369767 (v908891 F A) := w063112.w523873 hV w855738
  let w302158 : (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (∀ α, ZMod (Q α)) ≃
      (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun q => (fun α => q.1 α + κ α (q.2 α), q.2),
      invFun := fun q => (fun α => q.1 α - κ α (q.2 α), q.2),
      left_inv := fun q => by ext <;> simp, right_inv := fun q => by ext <;> simp }
  have w129952 : w369767 (v908891 (fun o α => F o α + κ α (A o α)) A) := w063112.w523873 w786050 w302158
  have w721131 : ∀ {E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, w369767 (v908891 E A) → ∀ α, w369767 fun o => E o α :=
    fun hE α => ((w834876 (E := fun α o => _)).1 (w250976.1 hE).1).1 α
  have hL : ∀ α, Loc fun o => A o α := fun α => (w250976.1 (hU α)).2.1.1
  have w484628 : ∀ α, w521195 (w851296 W fun o => A o α) ∧ v050344 (fun o => A o α) (w851296 W fun o => A o α) :=
    fun α => ⟨w386961 (hL α), w866599 (hL α)⟩
  have w167635 : ∀ {E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, w369767 (v908891 E A) → ∀ α,
      w521195 (w255659 S n (wt ρ₀ α • g α) fun o => E o α) ∧
        v050344 (fun o => E o α) (w255659 S n (wt ρ₀ α • g α) fun o => E o α) :=
    fun hE α => (S.w152097 (w721131 hE α)).2 _ (Cone.w616143 S (w491507 (hst α) _))
  obtain ⟨K₁, hK₁, hu₁, hp₁⟩ := w036414 w129952 _ _ (w167635 w129952) w484628
  obtain ⟨K₂, hK₂, hu₂, hp₂⟩ := w036414 w786050 _ _ (w167635 w786050) w484628
  have w220495 : ∀ α, (w255659 S n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂ wt ρ₀ α • w851296 W (fun o => A o α) =
      (w255659 S n (wt ρ₀ α • g α) fun o => F o α) ⊞₂ wt ρ₀ α • w851296 W (fun o => A o α) := fun α =>
    Cone.w465249 S (κ α) (w491507 (hst α) _)
      (fun μ _ => by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hg α 0 μ) (by positivity))
      (w250976.1 (hU α)).1 (w250976.1 (hU α)).2.2
  unfold w883580.w392675
  rw [w201865 hK₁ _ hu₁ fun α => hK₁.smul _ _ (hp₁ α), w201865 hK₂ _ hu₂ fun α => hK₂.smul _ _ (hp₂ α)]
  exact congrArg _ (funext w220495)

private theorem w620398 {X : Type} [MetricSpace X] [w903466 X] {y y' : X}
    (h₁ : w530770 y y = w530770 y y') (h₂ : w530770 y' y = w530770 y' y') : y = y' := by
  have key : ∀ a b : X, w530770 a b = (w225675 a ^ 2 + w225675 b ^ 2 - dist a b ^ 2) / 2 := fun _ _ => rfl
  rw [key, key, dist_self] at h₁ h₂
  rw [dist_comm y' y] at h₂
  have hd : dist y y' ^ 2 = 0 := by nlinarith [sq_nonneg (dist y y')]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

private def w182713 (m : ℕ) (u : ℤ) : (Φ × Fin (r + 1) → ZMod m) →+ (Φ × Fin (r + 1) → ZMod m) where
  toFun := w211206 (some u)
  map_zero' := by
    funext p
    simp only [w211206, w786356, Pi.zero_apply]
    exact congrFun (Matrix.mulVec_zero _) p.2
  map_add' x y := by
    funext p
    simp only [w211206, w786356, Pi.add_apply]
    exact congrFun (Matrix.mulVec_add _ (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

private theorem w317899 {m : ℕ} [NeZero m] (u : ℤ) {E₁ : w131897 → Φ × Fin (r + 1) → ZMod m} (w371426 : w369767 E₁) :
    w369767 fun o => w211206 (some u) (E₁ o) := by
  refine w371426.comp (w904530 (w182713 m u) fun y => ⟨w211206 (some (-u)) y, ?_⟩)
  funext p
  show (Matrix.mulVec (w846005 r (u : ZMod m)) (Matrix.mulVec (w846005 r ((-u : ℤ) : ZMod m)) fun l => y (p.1, l))) p.2 = y p
  rw [Matrix.mulVec_mulVec, w700195, Int.cast_neg, add_neg_cancel, w582252, Matrix.one_mulVec]

theorem w250763 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (v : v617641) (ρ₀ : ℝ≥0)
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hst : ∀ α, w849085 n (g α))
    (E₁ : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (w371426 : w369767 E₁) (A : w131897 → ∀ α, ZMod (Q α))
    (hA : w369767 A) :
    w334957 (w := w) P n (w210353 ρ₀ g) E₁ v ⊞₂ w922794 (w := w) P ρ₀ A =
      w381257 Finset.univ (fun α => w255659 (w.sys P h) n (wt ρ₀ α • g α) fun o => w211206 v (E₁ o) α) ⊞₂
        w392675 (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  have hK : ∃ a : w637941 P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 P))
    exact ⟨a, fun e => ha (by simp [e]), fun e => ha (by simp [e])⟩
  unfold w922794
  rw [w955252 (w.core P).W' hK ρ₀ A hA]
  congr 1
  unfold w334957
  simp only [h, ↓reduceDIte]
  have w706880 : ∀ α, w849085 n (wt ρ₀ α • g α) := fun α => w491507 (hst α) _
  cases v with
  | none =>
    obtain ⟨ℒ, w900957, hmem, -⟩ := S.w500293 (E := fun α o => E₁ o α) w371426
    have w167635 : ∀ α (a : ℕ → ℝ → ℝ≥0), w849085 n a → w255659 S n a (fun o => E₁ o α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.w616143 S ha)
    have w660186 : ∀ φ, w497057 S n (w210353 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none ∈ ℒ := fun φ =>
      w883580.w298875 w900957 _ fun j => w167635 (φ, j) _ (w706880 (φ, Fin.rev j))
    have w012825 : ∀ α, (w255659 S n (wt ρ₀ α • g α) fun o => w211206 none (E₁ o) α) ∈ ℒ :=
      fun α => w167635 (α.1, Fin.rev α.2) _ (w706880 α)
    have hip : ∀ z ∈ ℒ, w530770 z (w381257 Finset.univ fun φ => w497057 S n (w210353 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none) =
        w530770 z (w381257 Finset.univ fun α => w255659 S n (wt ρ₀ α • g α) fun o => w211206 none (E₁ o) α) := by
      intro z hz
      rw [w883580.w862793 w900957 hz _ w660186, w883580.w862793 w900957 hz _ w012825, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show w497057 S n (w210353 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none =
          w381257 Finset.univ (fun j => w255659 S n (wt ρ₀ (φ, Fin.rev j) • g (φ, Fin.rev j)) fun o => E₁ o (φ, j)) from rfl,
        w883580.w862793 w900957 hz _ fun j => w167635 (φ, j) _ (w706880 (φ, Fin.rev j))]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [w211206, wt]
    exact w620398 (hip _ (w883580.w298875 w900957 _ w660186)) (hip _ (w883580.w298875 w900957 _ w012825))
  | some u =>
    have hG := w317899 u w371426
    obtain ⟨ℒ, w900957, hmem, -⟩ := S.w500293 (E := fun α o => w211206 (some u) (E₁ o) α) hG
    have w167635 : ∀ α (a : ℕ → ℝ → ℝ≥0), w849085 n a → w255659 S n a (fun o => w211206 (some u) (E₁ o) α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.w616143 S ha)
    have w660186 : ∀ φ, w497057 S n (w210353 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) ∈ ℒ := fun φ =>
      w883580.w298875 w900957 _ fun i => w167635 (φ, i) _ (w706880 (φ, i))
    have w012825 : ∀ α, (w255659 S n (wt ρ₀ α • g α) fun o => w211206 (some u) (E₁ o) α) ∈ ℒ :=
      fun α => w167635 α _ (w706880 α)
    have hip : ∀ z ∈ ℒ, w530770 z (w381257 Finset.univ fun φ => w497057 S n (w210353 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u)) =
        w530770 z (w381257 Finset.univ fun α => w255659 S n (wt ρ₀ α • g α) fun o => w211206 (some u) (E₁ o) α) := by
      intro z hz
      rw [w883580.w862793 w900957 hz _ w660186, w883580.w862793 w900957 hz _ w012825, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show w497057 S n (w210353 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) =
          w381257 Finset.univ (fun i => w255659 S n (wt ρ₀ (φ, i) • g (φ, i)) fun o => w211206 (some u) (E₁ o) (φ, i)) from rfl]
      exact w883580.w862793 w900957 hz _ fun i => w167635 (φ, i) _ (w706880 (φ, i))
    exact w620398 (hip _ (w883580.w298875 w900957 _ w660186)) (hip _ (w883580.w298875 w900957 _ w012825))

end w920300.Pair
