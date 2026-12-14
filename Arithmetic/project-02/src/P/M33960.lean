module
public import P.M82133
public import P.M48660
public import P.M30217
import P.M28858
import P.M36592

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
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
  rw [w540369, Finset.univ_unique, w068635]

omit [W.IsDense] [DecidableEq σ] in
private theorem w872667 (γ : ℝ → ℝ≥0) (E : σ → w131897 → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.v248192 γ n E (t • a) = t • S.v248192 γ n E a := by
  rw [w540369, w540369, w024786]
  exact w660159 fun α _ => S.w300993 γ t _ _

private theorem w952185 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.v248192 γ n E (a + b) = S.v248192 γ n E a ⊞₂ S.v248192 γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  have w405995 := (w834876.1 hE).1
  rw [w540369, w540369, w540369, ← flat.w761187 (fun α _ => mem α _ (S.w138903 hγ (w405995 α) _))
    fun α _ => mem α _ (S.w138903 hγ (w405995 α) _)]
  exact w660159 fun α _ => S.w952652 hγ (w405995 α) _ _

theorem w092956 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.v248192 γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  have w405995 := (w834876.1 hE).1
  rw [w540369, flat.w191323 (Finset.mem_univ α) (mem α _ (S.w138903 hγ (w405995 α) _)) fun β _ e => by
    rw [← S.w039570 γ (E β)]
    exact congrArg (S.v532100 γ n · (E β)) (funext fun k => by simp [e]),
    S.w091168 hγ (w405995 α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem w538123 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hE : w369767 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    w530770 (S.v248192 γ n E a) (S.v248192 γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n (w025060 p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, w775305⟩ := S.w500293 hE
  have w405995 := (w834876.1 hE).1
  rw [w540369, w540369, flat.w456797 (fun α _ => mem α _ (S.w138903 hγ (w405995 α) _))
    fun α _ => mem α _ (S.w138903 hγ' (w405995 α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    w775305 α β _ _ e.symm (S.w138903 hγ (w405995 α) _) (S.w138903 hγ' (w405995 β) _), S.w165454 hγ hγ' (w405995 α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [w075803.v376252, e.symm]]
  simp [w075803.v376252]

private theorem w017221 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    w521195 (S.v248192 γ n E a) ∧ v050344 (fun ω α => E α ω) (S.v248192 γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.w500293 hE
  hN _ (flat.w298875 fun α _ => mem α _ (S.w138903 hγ ((w834876.1 hE).1 α) _))

private theorem w004155 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.v248192 γ n E a = S.v248192 γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  exact flat.w909269 (u := fun α => S.v532100 γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.w138903 hγ ((w834876.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, w039570]

private theorem w453756 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.v248192 γ n E a = (S.v532100 γ n (fun j => a (α, j)) (E α) ⊞₂ S.v532100 γ n (fun j => a (β, j)) (E β)) ⊞₂
      w381257 ((Finset.univ.erase α).erase β) fun δ => S.v532100 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.w500293 hE
  flat.w540025 (u := fun δ => S.v532100 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.w138903 hγ ((w834876.1 hE).1 δ) _)

private theorem w472396 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, w075803.w499190 (fun j => a (α, j)) m ≤ w075803.w499190 (fun j => a (β, j)) m) :
    S.v248192 γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.v248192 γ n E a := by
  have two := w695525.w644385 hE e
  rw [S.w453756 hγ (w695525.w571633 hE e u χ) e, S.w453756 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.w500999 hγ χ ha _ _ (by simpa using w695525.w440379 two u 0),
    S.w152463 hγ _ u (w250976.1 two).1]
  refine congrArg _ (w660159 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem w746390 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, w485894 p (δ α i)) ∧
      w623087 Ξ (S.v248192 γ n E a) (w381257 Finset.univ fun α => w901719 D n (δ α) (E α)) := by
  have w405995 := (w834876.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.w868376
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => w695525.w766684, w259134.2 (w660159 fun α _ => ?_)⟩
    rw [w901719, Finset.univ_eq_empty, w715694, Finset.range_zero, w715694]
  | succ m =>
    have one : ∀ α, v957874 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [v957874, Matrix.one_apply]
    have w174063 : ∀ α i, w020511 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = w117678 p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : w117678 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [w117678]
      have d₁ : w117678 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [w117678, ZMod.val_one]
      funext ω
      simp [w020511, v957874, Matrix.one_apply, apply_ite (w117678 p 0), d₀, d₁]
    choose δ w740982 w305471 using fun α => S.w094655 hγ (w405995 α) fun j => a (α, j)
    have := w667821 hE 1 isUnit_one δ w740982 (fun α => S.v532100 γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.w509068 hγ _).eqv.v062926 (w405995 α)) (fun α => by rw [one]; exact w305471 α) hp
    simp only [w174063] at this
    exact ⟨_, δ, w740982, this⟩

theorem w826521 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    v645707 (S.v248192 γ n E a) := by
  obtain ⟨Ξ, δ, hδ, w305471⟩ := S.w746390 hγ hE a
  have digits := w695525.w775807 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => w117678 p q.2 ∘ E q.1) digits
  have w748276 := w417007 D (le_trans (by norm_num) S.w868376) (E := fun q : σ × Fin n => w117678 p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.w010747 fun q => mem _ q (hδ _ _)] at w748276
  rw [w660159 (u := fun α => w901719 D n (δ α) (E α)) fun α _ =>
    flat.w952641 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at w305471
  rwa [v645707, w305471.v008408.1, w305471.v008408.2.1]

theorem w870895 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) : w075803.w216828 (S.v248192 γ n) (w025060 p γ γ) (w254600 p γ) lam where
  add _ a b hE := S.w952185 hγ hE a b
  smul E t a _ := S.w872667 γ E t a
  gram _ a b hE := S.w538123 hγ hγ hE a b
  sub _ i _ hE ha := S.w004155 hγ hE i ha
  w163620 E a g hE := by
    rw [w540369, w093033]
    exact w660159 fun α _ => (S.w509068 hγ _).eqv g _ ((w834876.1 hE).1 α)
  w381272 E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.w472396 hγ hE a e u χ ha
  w215577 E Z f a hE ind ha := by
    rw [w225711, w225711]
    have eqv := (S.w509068 hγ fun j => a ((), j)).eqv
    exact w548543 eqv ((S.w189196 hγ le _).w107773 eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE w745764 := by
    rw [w225711, w225711]
    simpa using v974137 (S.w509068 hγ _).eqv (v171196.1 (S.w189196 hγ le fun j => a ((), j))) hE w745764
  w150208 E Z a hE ind := by
    have mem := S.w138903 hγ hE fun j => a ((), j)
    have sub := (S.w152097 hE).2
    have prod := w986775 ind (sub _ mem).1 (w386961 hE.1) (sub _ (mem.box (S.v857113 E))).1 (sub _ mem).2
      (w866599 hE.1) (w140289 Z).1.zero (w866599 ind.2.1)
    rw [w075803.w501155, one_smul, w225711, ← S.w276113 hγ hE]
    refine (congrArg _ (w878789 ind).1).trans ?_
    simpa using prod.2.1
  w035550 _ _ _ _ := w058570.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (w986775 ind (S.w017221 hγ hE a).1 (S.w017221 hγ hE b).1 (S.w952185 hγ hE a b ▸ (S.w017221 hγ hE _).1)
      (S.w017221 hγ hE a).2 (S.w017221 hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.w017221 hγ hE a).1.v463997
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.w826521 hγ hE a).w997410 2
    refine (w075803.w550942.w864979 _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem w066831 (hγ : w727035 p γ) (hE : w369767 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.v248192 γ n E a := by
  have zero : 0 = S.v248192 γ n E 0 := (w728385 fun α _ => S.w039570 γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.w006941 hγ ((w834876.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.w092956 hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.w952185 hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.w872667 γ E c a).symm⟩

omit [Fintype σ] in
private theorem w112302 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : w075803.v376252 σ n κ x y ≤ n * κ := by
  rw [w075803.v376252]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem w343521 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.v248192 γ n E a) (S.v248192 γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * w629832 p γ γ' := by
  have nonneg : 0 ≤ w629832 p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, w075803.v376252 σ n (w629832 p γ γ') x y =
      w075803.v376252 σ n (w025060 p γ γ) x y + w075803.v376252 σ n (w025060 p γ' γ') x y - 2 * w075803.v376252 σ n (w025060 p γ γ') x y := fun x y => by
    simp only [w075803.v376252, w978063 hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.v248192 γ n E a) (S.v248192 γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n (w629832 p γ γ') x y * a y := by
        rw [v758105, ← w206583, ← w206583, S.w538123 hγ hγ hE, S.w538123 hγ' hγ' hE, S.w538123 hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * w629832 p γ γ') * a y := by
        gcongr with x _ y _
        exact w112302 nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * w629832 p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem w690497 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) (𝒥 : w090445 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, w369767 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (w609296 η l) n (j + 1) E)
    (hE : w369767 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = w381257 Finset.univ fun q => w q • S.G (w609296 η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (w609296 η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((w834876.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.w872667 E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      w381257 s fun q => w q • S.G (w609296 η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.w872667 E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.w952185 E _ _ hE, ih, single, w665105 flat hq fun q _ =>
        mem q.1 _ (S.w172619 (w516697 (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem w280015 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) (𝒥 : w090445 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, w369767 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (w609296 η l) n (j + 1) E)
    (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    w075803.w158275 𝒥 E a = S.v248192 (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.w500293 hE
  have w405995 := (w834876.1 hE).1
  have pf : ∀ l : Λ, w727035 p (w609296 η l) := fun l => w516697 (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (w609296 η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.w172619 (pf l) t j _)
  rw [w075803.w158275, S.w690497 hΛ 𝒥 h hE, flat.w010747 fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, v248192]
  refine w660159 fun α _ => ?_
  rw [flat.w010747 fun q : Λ × Fin n => term α q.1 q.2 _, flat.w132189 fun l _ j _ => term α l j _]
  refine w660159 fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.w196861 (fun (l : Λ) _ => (pf l).smul _) j.2 (w405995 α), w024786]
  exact w660159 fun l _ => by rw [S.w501587 (pf l) _ j.2 (w405995 α), mul_smul]

end w911996
end w357961.w560388
