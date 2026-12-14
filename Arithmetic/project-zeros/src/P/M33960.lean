module
public import P.M82133
public import P.M48660
public import P.M30217
import P.M28858
import P.M36592

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {D : v873289 W}
namespace w911996
variable (S : w911996 D)

def v248192 (γ : ℝ → ℝ≥0) (n : ℕ) : w075803.w745122 W n := fun E a =>
  w381257 Finset.univ fun α => w381257 Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → w131897 → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem w540369 (γ : ℝ → ℝ≥0) (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.v248192 γ n E a = w381257 Finset.univ fun α => S.v532100 γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem w225711 (γ : ℝ → ℝ≥0) (E : w131897 → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.v248192 γ n (fun _ : Unit => E) a = S.v532100 γ n (fun j => a ((), j)) E := by
  simp [w540369, w381257]

omit [W.IsDense] [DecidableEq σ] in
private theorem w872667 (γ : ℝ → ℝ≥0) (E : σ → w131897 → ZMod (p ^ n)) (t : ℝ≥0)
    (a : σ × Fin n → ℝ≥0) :
    S.v248192 γ n E (t • a) = t • S.v248192 γ n E a := by
  rw [w540369, w540369, w024786]
  exact w660159 fun α _ => S.w300993 γ t _ (E α)

private theorem w952185 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.v248192 γ n E (a + b) = S.v248192 γ n E a ⊞₂ S.v248192 γ n E b := by
  obtain ⟨w405995, -⟩ := w834876.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  rw [w540369, w540369, w540369, ← flat.w761187 (fun α _ => mem α _ (S.w138903 hγ (w405995 α) _))
    fun α _ => mem α _ (S.w138903 hγ (w405995 α) _)]
  exact w660159 fun α _ => S.w952652 hγ (w405995 α) _ _

theorem w092956 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.v248192 γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  have u := (w834876.1 hE).1
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  rw [w540369,
    flat.w191323 (Finset.mem_univ α) (mem α _ (S.w138903 hγ (u α) _)) fun β _ hβ => ?_,
    S.w091168 hγ (u α) j fun j' hj' => by simp [hj'], Pi.single_eq_same, one_smul]
  simpa [hβ, Pi.zero_def] using S.w039570 γ (E β)

private theorem w538123 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hE : w369767 fun ω α => E α ω)
    (a b : σ × Fin n → ℝ≥0) : w530770 (S.v248192 γ n E a) (S.v248192 γ' n E b) =
      ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n (w025060 p γ γ') x y * b y := by
  obtain ⟨w405995, -⟩ := w834876.1 hE
  obtain ⟨ℒ, flat, mem, -, w775305⟩ := S.w500293 hE
  rw [w540369, w540369, flat.w456797 (fun α _ => mem α _ (S.w138903 hγ (w405995 α) _))
    (fun α _ => mem α _ (S.w138903 hγ' (w405995 α) _))]
  simp only [Fintype.sum_prod_type, w075803.v376252]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : α = β
  · subst e
    rw [S.w165454 hγ hγ' (w405995 α)]
    simp
  · rw [w775305 α β _ _ e (S.w138903 hγ (w405995 α) _) (S.w138903 hγ' (w405995 β) _)]
    simp [e]

private theorem w017221 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    w521195 (S.v248192 γ n E a) ∧ v050344 (fun ω α => E α ω) (S.v248192 γ n E a) := by
  obtain ⟨w405995, -⟩ := w834876.1 hE
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.w500293 hE
  exact hN _ (flat.w298875 fun α _ => mem α _ (S.w138903 hγ (w405995 α) _))

private theorem w004155 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.v248192 γ n E a = S.v248192 γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨w405995, -⟩ := w834876.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  refine flat.w909269 i (fun α => mem α _ (S.w138903 hγ (w405995 α) _)) fun α hα => ?_
  exact (congrArg (S.v532100 γ n · (E α)) (funext fun j => ha (α, j) hα)).trans (S.w039570 γ (E α))

private theorem w453756 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) {α β : σ} (e : α ≠ β)
    (a : σ × Fin n → ℝ≥0) : S.v248192 γ n E a =
      (S.v532100 γ n (fun j => a (α, j)) (E α) ⊞₂ S.v532100 γ n (fun j => a (β, j)) (E β)) ⊞₂
      w381257 ((Finset.univ.erase α).erase β) fun δ => S.v532100 γ n (fun j => a (δ, j)) (E δ) := by
  obtain ⟨w405995, -⟩ := w834876.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  exact flat.w540025 e fun α => mem α _ (S.w138903 hγ (w405995 α) _)

private theorem w472396 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0)
    {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, w075803.w499190 (fun j => a (α, j)) m ≤ w075803.w499190 (fun j => a (β, j)) m) :
    S.v248192 γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.v248192 γ n E a := by
  have two := w695525.w644385 hE e
  rw [S.w453756 hγ (w695525.w571633 hE e u χ) e, S.w453756 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm]
  have hu : (fun ω => (u : ZMod (p ^ n)) * E α ω + χ * E β ω) =
      fun ω => (u : ZMod (p ^ n)) * (E α ω + (u⁻¹ : (ZMod (p ^ n))ˣ) * χ * E β ω) := by
    funext ω
    rw [mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hu, S.w152463 hγ _ u (w250976.1 (w695525.w089268 two _)).1,
    S.w500999 hγ _ ha _ _ two]
  congr 1
  exact w660159 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem w746390 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, w485894 p (δ α i)) ∧
      w623087 Ξ (S.v248192 γ n E a) (w381257 Finset.univ fun α => w901719 D n (δ α) (E α)) := by
  have w405995 := (w834876.1 hE).1
  rcases n with _ | m
  · refine ⟨0, 0, fun _ _ => w695525.w766684, w259134.2 ?_⟩
    rw [w540369]
    refine w660159 fun α _ => ?_
    simp [v532100, w901719]
  · have row : ∀ α, v957874 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => by
      funext ω
      simp [v957874, Matrix.one_apply]
    have w344104 : ∀ α i, w020511 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = w117678 p i ∘ E α := by
      intro α i
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by have := S.w868376; omega)⟩
      have zero : w117678 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [w117678]
      have one : w117678 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [w117678, ZMod.val_one]
      funext ω
      simp [w020511, v957874, Matrix.one_apply, apply_ite (w117678 p 0), zero, one]
    choose δ w740982 w305471 using fun α => S.w094655 hγ (w405995 α) fun j => a (α, j)
    have h := w667821 hE 1 isUnit_one δ w740982 (fun α => S.v532100 γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [row]; exact (S.w509068 hγ _).eqv.v062926 (w405995 α))
      (fun α => by rw [row]; exact w305471 α) (by have := S.w868376; omega)
    simp only [w344104] at h
    exact ⟨_, δ, w740982, h⟩

theorem w826521 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    v645707 (S.v248192 γ n E a) := by
  obtain ⟨Ξ, δ, hδ, w305471⟩ := S.w746390 hγ hE a
  have digits := w695525.w775807 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => w117678 p q.2 ∘ E q.1) digits
  have sum : (w381257 Finset.univ fun α => w901719 D n (δ α) (E α)) =
      w381257 Finset.univ fun q : σ × Fin n => D.w173384 (δ q.1 q.2) (w117678 p q.2 ∘ E q.1) := by
    rw [flat.w010747 fun q => mem _ q (hδ _ _)]
    exact w660159 fun α _ => flat.w952641 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)
  rw [sum] at w305471
  rw [v645707, w305471.v008408.1, w305471.v008408.2.1]
  exact w417007 D (by have := S.w868376; omega) digits (fun q => δ q.1 q.2) fun q => hδ _ _

theorem w870895 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) :
    w075803.w216828 (S.v248192 γ n) (w025060 p γ γ) (w254600 p γ) lam where
  add E a b hE := S.w952185 hγ hE a b
  smul E t a _ := S.w872667 γ E t a
  gram E a b hE := S.w538123 hγ hγ hE a b
  sub E i a hE ha := S.w004155 hγ hE i ha
  w163620 E a g hE := by
    rw [w540369, w540369, w093033]
    refine w660159 fun α _ => ?_
    exact (S.w509068 hγ _).eqv g _ ((w834876.1 hE).1 α)
  w381272 E a α β u χ e hu hE ha := S.w472396 hγ hE a e hu.unit χ ha
  w215577 E Z f a hE ind ha := by
    have eqv := (S.w509068 hγ fun j => a ((), j)).eqv
    have bound := (S.w189196 hγ le fun j => a ((), j)).w107773 eqv (mul_le_of_le_one_right' ha)
    rw [w225711, w225711]
    exact w548543 eqv bound hE ind f
  mod E E' a hE w745764 := by
    have h := v974137 (S.w509068 hγ fun j => a ((), j)).eqv
      (v171196.1 (S.w189196 hγ le fun j => a ((), j))) hE w745764
    rw [w225711, w225711]
    simpa using h
  w150208 E Z a hE ind := by
    have hx := S.w138903 hγ hE fun j => a ((), j)
    have cone := (S.w152097 hE).2
    have h := w986775 ind (cone _ hx).1 (w386961 hE.1) (cone _ (hx.box (S.v857113 E))).1
      (cone _ hx).2
      (w866599 hE.1) (w140289 Z).1.zero (w866599 ind.2.1)
    rw [w075803.w501155, one_smul, w225711, ← S.w276113 hγ hE]
    simp [← (w878789 ind).1] at h
    exact h.2.1
  w035550 _ _ _ _ := w058570.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod E Z a b y y' hE ind hy hy' := by
    obtain ⟨w173738, fa⟩ := S.w017221 hγ hE a
    obtain ⟨nb, fb⟩ := S.w017221 hγ hE b
    have w120220 := S.w952185 hγ hE a b ▸ (S.w017221 hγ hE (a + b)).1
    exact (w986775 ind w173738 nb w120220 fa fb hy.2 hy'.2).1
  mean E a hE := (S.w017221 hγ hE a).1.v463997
  tail E a A hE := by
    obtain ⟨int, bound⟩ := (S.w826521 hγ hE a).w997410 2
    refine (w075803.w550942.w864979 _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem w066831 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.v248192 γ n E a := by
  have zero : S.v248192 γ n E 0 = 0 := by simpa using S.w872667 γ E 0 0
  induction hx with
  | gen h =>
    obtain ⟨α, j, hj, rfl⟩ := h
    rcases j with _ | k
    · exact ⟨0, by rw [S.w006941 hγ ((w834876.1 hE).1 α), zero]⟩
    · exact ⟨Pi.single (α, ⟨k, hj⟩) 1, (S.w092956 hγ hE α ⟨k, hj⟩).symm⟩
  | zero => exact ⟨0, zero.symm⟩
  | box _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (S.w952185 hγ hE a b).symm⟩
  | smul c _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, (S.w872667 γ E c a).symm⟩

omit [Fintype σ] in
private theorem w112302 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    w075803.v376252 σ n κ x y ≤ n * κ := by
  have := x.2.isLt
  unfold w075803.v376252
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by omega)) hκ
  · positivity

theorem w343521 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.v248192 γ n E a) (S.v248192 γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * w629832 p γ γ' := by
  have hd : 0 ≤ w629832 p γ γ' := MeasureTheory.integral_nonneg fun μ => sq_nonneg _
  have key : ∀ x y, w075803.v376252 σ n (w629832 p γ γ') x y = w075803.v376252 σ n (w025060 p γ γ) x y +
      w075803.v376252 σ n (w025060 p γ' γ') x y - 2 * w075803.v376252 σ n (w025060 p γ γ') x y := by
    intro x y
    rw [w978063 hγ.1 hγ'.1]
    unfold w075803.v376252
    split_ifs <;> ring
  rw [v758105, ← w206583, ← w206583, S.w538123 hγ hγ hE, S.w538123 hγ' hγ' hE,
    S.w538123 hγ hγ' hE, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w112302 hd x y) (a x).coe_nonneg)
    (a y).coe_nonneg
  rw [key] at h
  linarith

private theorem w690497 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) (𝒥 : w090445 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, w369767 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (w609296 η l) n (j + 1) E)
    (hE : w369767 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = w381257 Finset.univ fun q => w q • S.G (w609296 η q.2.1) n (q.2.2 + 1) (E q.1) := by
  obtain ⟨w405995, -⟩ := w834876.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  have hG : ∀ q : σ × Λ × Fin n, w q • S.G (w609296 η q.2.1) n (q.2.2 + 1) (E q.1) ∈ ℒ := fun q =>
    mem q.1 _ (.smul _ (S.w182975 (w516697 (hΛ _ q.2.1.2)) q.2.2.2 _))
  have one : ∀ q : σ × Λ × Fin n,
      𝒥.comb E (Pi.single q 1) = S.G (w609296 η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro q
    rw [𝒥.sub E ⟨fun _ : Unit => q.1, fun _ _ _ => rfl⟩ _ hE fun r hr => ?_]
    · convert h q.2.1 q.2.2 (E q.1) (w405995 q.1) using 2
      all_goals first
        | rfl
        | funext r
          simp only [Pi.single_apply, Prod.ext_iff]
          exact if_congr ⟨And.right, fun h => ⟨rfl, h⟩⟩ rfl rfl
    · have : r.1 ≠ q.1 := fun e => hr ⟨(), e.symm⟩
      simp [Prod.ext_iff, this]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, w q • Pi.single q 1) =
      w381257 s fun q => w q • S.G (w609296 η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.w872667 E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.w952185 E _ _ hE, 𝒥.w872667 E _ _ hE, one, ih,
        w665105 flat hq fun r _ => hG r]
  rw [← part]
  congr 1
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

theorem w280015 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) (𝒥 : w090445 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, w369767 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (w609296 η l) n (j + 1) E)
    (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    w075803.w158275 𝒥 E a = S.v248192 (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) n E a := by
  obtain ⟨w405995, -⟩ := w834876.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  have m : ∀ α (l : Λ) (j : Fin n) (c : ℝ≥0), c • S.G (w609296 η l) n (j + 1) (E α) ∈ ℒ :=
    fun α l j c => mem α _ (.smul c (S.w182975 (w516697 (hΛ _ l.2)) j.2 _))
  have steps : ∀ α (j : Fin n), S.G (∑ l : Λ, (lo η l).toNNReal • w609296 η l) n (j + 1) (E α) =
      w381257 Finset.univ fun l : Λ => (lo η l).toNNReal • S.G (w609296 η l) n (j + 1) (E α) := by
    intro α j
    rw [S.w196861 (fun l _ => (w516697 (hΛ _ l.2)).smul _) j.2 (w405995 α)]
    exact w660159 fun l _ => S.w501587 (w516697 (hΛ _ l.2)) _ j.2 (w405995 α)
  rw [← Finset.sum_coe_sort Λ, w075803.w158275, S.w690497 hΛ 𝒥 h hE, w540369,
    flat.w010747 fun q => m _ _ _ _]
  refine w660159 fun α _ => ?_
  rw [flat.w010747 fun q => m _ _ _ _, v532100, flat.w132189 fun l _ j _ => m _ _ _ _]
  refine w660159 fun j _ => ?_
  rw [steps, w024786]
  exact w660159 fun l _ => mul_smul _ _ _

end w911996
end w357961.w560388
