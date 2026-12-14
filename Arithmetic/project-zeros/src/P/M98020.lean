module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M82399
import P.M67785
import P.M10674
import P.M70864
import P.M48550
import P.M47067
import P.M52545
import P.M74183
import P.M17797
import P.M68071

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w296331

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter w920300.v193216 w920300.w047857

open Classical

variable {w : w883580.w178017}

def w373528 {G : Type} {κ r : ℕ} (𝓔 : Finset (w536022 κ r → ℤ)) (N : ℕ) (γ : G → w799124 𝓔 N) : w049437 G κ r → ℤ :=
  fun α => w877402 𝓔 N (γ α.1.1) (α.1.2, α.2)

theorem w112297 {κ r : ℕ} (𝓔 : Finset (w536022 κ r → ℤ)) (N : ℕ) [NeZero N] (b : ℕ)
    (hinj : Function.Injective (w877402 𝓔 N)) (hb : ∀ x α, |w877402 𝓔 N x α| ≤ (b : ℤ)) :
    Fintype.card (w799124 𝓔 N) ≤ (2 * b + 1) ^ Fintype.card (w536022 κ r) := by
  have hsub : Finset.univ.image (w877402 𝓔 N) ⊆
      Fintype.piFinset fun _ : w536022 κ r => Finset.Icc (-(b : ℤ)) b := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Fintype.mem_piFinset.2 fun α => Finset.mem_Icc.2 (abs_le.1 (hb x α))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Finset.card_univ] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem w200872 {Γ Δ : Type} {X : w131897 → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

theorem w534370 {Γ Δ : Type} {X : w131897 → Γ} (hX : Loc X) (f : Γ → Δ) :
    v050344 X (w851296 w.A.tow058570 (f ∘ X)) := by
  intro g hg
  refine w866599 (w200872 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

theorem w992203 {Γ Δ : Type} [Fintype Γ] {X : w131897 → Γ} (hX : Loc X) (f : Γ → Δ) :
    w851296 w.A.tow058570 (f ∘ X) ∈ w816920 w.A X := by
  refine ⟨w534370 hX f, ?_⟩
  have e : w851296 w.A.tow058570 (f ∘ X) = w851296 w.A.tow058570 (Set.rangeFactorization f ∘ X) :=
    w715882 (fun _ _ h => congrArg Subtype.val h) (fun _ _ h => Subtype.ext h)
  rw [e]
  exact w521421 _ (w200872 hX _)

theorem w642262 {Γ ι : Type} (Z : w131897 → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ w816920 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ w816920 w.A Z := by
  induction l with
  | nil => exact (w471628 w.A Z).zero
  | cons i l ih => exact (w471628 w.A Z).box _ (hu i) _ ih

theorem w193613 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, w131897 → Γ k} (w512847 : w380137 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ w816920 w.A (Z k)) :
    w381257 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => w381257 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, w903466.w360789]
  | cons i l ih =>
    show w381257 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      w381257 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => w381257 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((w734171 w.A w512847 (fun k => hu k i)
      fun k => w642262 (Z k) l (u k) fun j => hu k j).2).symm

theorem w817512 {G : Type} [Fintype G] [DecidableEq G] {κ r : ℕ} (𝓔 : Finset (w536022 κ r → ℤ)) (N : ℕ)
    [NeZero N] (hinj : Function.Injective (w877402 𝓔 N)) (v : v617641) (ρ : ℝ≥0) :
    w623087 (v173046.w573252 (w := w) r v ρ (w373528 (G := G) 𝓔 N))
      (w889322.v361912 fun _ : G => v477383.w062687 ρ id (v211162 (w := w) r v (w877402 𝓔 N))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨w393345, hI⟩ := (w834876 (E := fun g o => X o g)).1 hX
  have hL : ∀ g, Loc (fun o => X o g) := fun g => (w393345 g).1
  have w908846 : ∀ i, w851296 w.A.tow058570 (fun o => w694338 v i (w373528 (G := G) 𝓔 N (X o))) =
      w381257 Finset.univ fun g => w851296 w.A.tow058570 fun o => w694338 v i (w877402 𝓔 N (X o g)) := by
    intro i
    refine Eq.trans ?_
      (w950493 w.A (w908958 hI fun _ x => w694338 v i (w877402 𝓔 N x)) fun g => w200872 (hL g) _).symm
    refine w715882 ?_ ?_
    · intro o o' e
      funext p
      exact congrFun (congrFun e p.1.1) (p.1.2, p.2)
    · intro o o' e
      funext g p
      exact congrFun e ((g, p.1), p.2)
  have w193870 : w851296 w.A.tow058570 (fun o => w373528 (G := G) 𝓔 N (X o)) =
      w381257 Finset.univ fun g => w851296 w.A.tow058570 fun o => id (X o g) := by
    have e : w851296 w.A.tow058570 (fun o => w373528 (G := G) 𝓔 N (X o)) = w851296 w.A.tow058570 X := by
      refine w715882 ?_ ?_
      · intro o o' e
        exact congrArg (w373528 (G := G) 𝓔 N) e
      · intro o o' e
        funext g
        apply hinj
        funext p
        exact congrFun e ((g, p.1), p.2)
    rw [e]
    exact (w950493 w.A hI hL).symm
  have hmem : ∀ g i, (w851296 w.A.tow058570 fun o => w694338 v i (w877402 𝓔 N (X o g))) ∈
      w816920 w.A (fun o => X o g) := fun g i => w992203 (hL g) (fun x => w694338 v i (w877402 𝓔 N x))
  have hA : ∀ g, (w381257 (Finset.range r) fun i => w851296 w.A.tow058570 fun o => w694338 v i (w877402 𝓔 N (X o g))) ∈
      w816920 w.A (fun o => X o g) := fun g => w642262 _ _ _ fun i => hmem g i
  have hB : ∀ g, (ρ • w851296 w.A.tow058570 fun o => id (X o g)) ∈ w816920 w.A (fun o => X o g) :=
    fun g => (w471628 w.A _).smul ρ _ (w992203 (hL g) id)
  have e1 : (w381257 (Finset.range r) fun i => w851296 w.A.tow058570 fun o => w694338 v i (w373528 (G := G) 𝓔 N (X o))) =
      w381257 Finset.univ fun g => w381257 (Finset.range r) fun i =>
        w851296 w.A.tow058570 fun o => w694338 v i (w877402 𝓔 N (X o g)) := by
    rw [show (fun i => w851296 w.A.tow058570 fun o => w694338 v i (w373528 (G := G) 𝓔 N (X o))) =
      fun i => w381257 Finset.univ fun g => w851296 w.A.tow058570 fun o => w694338 v i (w877402 𝓔 N (X o g)) from funext w908846]
    exact (w193613 hI (Finset.range r).toList
      (fun g i => w851296 w.A.tow058570 fun o => w694338 v i (w877402 𝓔 N (X o g))) hmem).symm
  have e2 : ρ • w851296 w.A.tow058570 (fun o => w373528 (G := G) 𝓔 N (X o)) =
      w381257 Finset.univ fun g => ρ • w851296 w.A.tow058570 fun o => id (X o g) := by
    rw [w193870, w883580.w024786]
  show (w381257 (Finset.range r) fun i => w851296 w.A.tow058570 fun o => w694338 v i (w373528 (G := G) 𝓔 N (X o))) ⊞₂
      ρ • w851296 w.A.tow058570 (fun o => w373528 (G := G) 𝓔 N (X o)) =
    w381257 Finset.univ fun g => (w381257 (Finset.range r) fun i =>
      w851296 w.A.tow058570 fun o => w694338 v i (w877402 𝓔 N (X o g))) ⊞₂ ρ • w851296 w.A.tow058570 fun o => id (X o g)
  rw [e1, e2]
  exact (w734171 w.A hI hA hB).2

theorem w421138 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) {G : Type} [Fintype G] [DecidableEq G]
    {κ r : ℕ} (𝓔 : Finset (w536022 κ r → ℤ)) (N : ℕ) [NeZero N] (B Θ : ℝ) (hinj : Function.Injective (w877402 𝓔 N))
    (hB : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ B) {q q' : ℕ} [NeZero q] [NeZero q'] (hq' : B * sc.T ^ 4 ≤ q')
    (w402867 : (q' : ℝ) ≤ q) (w142431 : Real.log q ≤ Θ) (hΘ : 100 ≤ Θ) (ρ₀ : ℕ) (hρ : (ρ₀ : ℝ) ≤ Θ) (hr : (r : ℝ) + ρ₀ ≤ sc.T)
    (hM : (Fintype.card (w049437 G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (Y : w889322 w (Box fun _ : w049437 G κ r => q)) :
    Le (w690536 (G := G) 𝓔 N) (v173046.v493246 (fun _ : w049437 G κ r => q') v (ρ₀ : ℝ≥0) Y)
      (w889322.v361912 fun _ : G => v477383.w062687 (ρ₀ : ℝ≥0) id (v211162 (w := w) r v (w877402 𝓔 N))) (w648824.v670591 sc 5) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) w890153.1
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have w693152 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have w463283 : (Fintype.card (w049437 G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w286934 : ∀ (γ : G → w799124 𝓔 N) (α : w049437 G κ r), (|w373528 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ q' := by
    intro γ α
    have h1 : |((w373528 𝓔 N γ α : ℤ) : ℝ)| ≤ B := hB _ _
    calc (|w373528 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ B * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using h1) (by positivity)
      _ ≤ q' := hq'
  have w539763 : Real.log q' ≤ Θ := (Real.log_le_log (by linarith) w402867).trans w142431
  have w985840 : Real.log (∏ _α : w049437 G κ r, (q : ℝ)) + Real.log (∏ _α : w049437 G κ r, (q' : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left w142431 (Nat.cast_nonneg (Fintype.card (w049437 G κ r)) : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left w539763 (Nat.cast_nonneg (Fintype.card (w049437 G κ r)) : (0 : ℝ) ≤ _)
    nlinarith
  obtain ⟨b, hb, hbq⟩ : ∃ b : ℕ, (∀ x α, |w877402 𝓔 N x α| ≤ (b : ℤ)) ∧ (b : ℝ) ≤ q := by
    refine ⟨⌊B⌋.toNat, fun x α => ?_, ?_⟩
    · have h1 : |((w877402 𝓔 N x α : ℤ) : ℝ)| ≤ B := hB x α
      have h2 : |w877402 𝓔 N x α| ≤ ⌊B⌋ := Int.le_floor.2 (by rw [Int.cast_abs]; exact h1)
      exact h2.trans (Int.self_le_toNat _)
    · have h3 : (((⌊B⌋.toNat : ℕ) : ℤ) : ℝ) ≤ max B 0 := by
        rw [Int.toNat_eq_max]
        push_cast
        exact max_le_max (Int.floor_le B) le_rfl
      rw [Int.cast_natCast] at h3
      refine h3.trans (max_le ?_ (by linarith))
      by_cases hB0 : B ≤ 0
      · linarith
      · have h4 : B ≤ B * sc.T ^ 4 := le_mul_of_one_le_right (le_of_lt (not_le.1 hB0)) (one_le_pow₀ w857782)
        linarith
  have hcard := w112297 𝓔 N b hinj hb
  have w925303 : (Fintype.card (w049437 G κ r) : ℝ) = (Fintype.card (w536022 κ r) * Fintype.card G : ℕ) := by
    simp only [w049437, w536022, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have w317100 : Real.log (3 * q) ≤ 2 * Θ := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hΓ : Real.log (Fintype.card (G → w799124 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [Fintype.card_fun]
    have w462571 : ((Fintype.card (w799124 𝓔 N) ^ Fintype.card G : ℕ) : ℝ) ≤
        (3 * q : ℝ) ^ (Fintype.card (w536022 κ r) * Fintype.card G) := by
      rw [pow_mul]
      push_cast
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc (Fintype.card (w799124 𝓔 N) : ℝ) ≤ ((2 * b + 1 : ℕ) : ℝ) ^ Fintype.card (w536022 κ r) := by exact_mod_cast hcard
        _ ≤ (3 * q) ^ Fintype.card (w536022 κ r) := pow_le_pow_left₀ (by positivity) (by push_cast;     linarith) _
    rcases Nat.eq_zero_or_pos (Fintype.card (w799124 𝓔 N) ^ Fintype.card G) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg w404670 _
    · calc Real.log ((Fintype.card (w799124 𝓔 N) ^ Fintype.card G : ℕ) : ℝ)
            ≤ Real.log ((3 * q : ℝ) ^ (Fintype.card (w536022 κ r) * Fintype.card G)) :=
            Real.log_le_log (by exact_mod_cast hpos) w462571
        _ = ((Fintype.card (w536022 κ r) * Fintype.card G : ℕ) : ℝ) * Real.log (3 * q) := Real.log_pow _ _
        _ ≤ (Fintype.card (w049437 G κ r) : ℝ) * (2 * Θ) := by
            rw [w925303]
            exact mul_le_mul_of_nonneg_left w317100 (Nat.cast_nonneg _)
        _ ≤ _ := w463283
  have hnm : (Fintype.card (w049437 G κ r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hM
  have w649543 := v173046.w356972 (Φ := G × Fin κ) (r := r) (q := fun _ => q) (q' := fun _ => q')
    (Γ := G → w799124 𝓔 N) w890153 v (ρ₀ : ℝ≥0) (by exact_mod_cast hr) Y (w373528 𝓔 N) w286934 w985840 hΓ hnm
  have h2 := w958393 w649543 (w817512 (w := w) (G := G) 𝓔 N hinj v (ρ₀ : ℝ≥0))
  rw [mul_zero, add_zero] at h2
  exact h2

end w920300.v193216.w296331
