module
public import P.M37994
import P.M94378
import P.M36795
import P.M85481

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w546387
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {γ γ' : ℝ → ℝ≥0}

theorem v983619 (h : w727035 p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, w605702⟩ := h.1.v084641
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ v383305 p
  · have pos : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    exact w605702 μ ⟨by linarith [hμ.1], by linarith [hμ.2, hμ.1]⟩
  · exact (h.2 μ hμ).trans_le zero_le

theorem w574712 {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (w131897 → Γ) → W.M.F} {Z : w131897 → Δ} {y : W.M.F}
    {s : Finset σ} {f : σ → Δ → Γ} (h : ∀ l ∈ s, w074979 0 x Z (f l) y) :
    w074979 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun E _ _ => by simp
  | insert a s ha ih =>
    intro E hE ind
    obtain ⟨w745764, w545244⟩ := w894829.shift hE ind fun z => ∑ l ∈ s, f l z
    have first := dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) E hE ind)
    have second := dist_le_zero.1 (h a (Finset.mem_insert_self a s) _ w745764 w545244)
    simp only [Finset.sum_insert ha, add_comm (f a _), ← add_assoc]
    rw [second, first, dist_self]

variable (S : w911996 D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w131897 → ZMod (p ^ n)}
  {j j' : σ → ℕ}

omit [W.IsDense] in
theorem w182975 (hγ : w727035 p γ) (hi : i ≤ n) (E : w131897 → ZMod (p ^ n)) : Cone (S.w083519 n E) (S.G γ n i E) :=
  .gen (.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem w049007 (E : w131897 → ZMod (p ^ n)) : Cone (S.w083519 n E) (w851296 W E) := .gen (.inr (.inr rfl))

variable (w512847 : w369767 fun ω l => Z l ω)
include w512847

theorem w434269 {x y : σ → W.M.F} (hx : ∀ l, Cone (S.w083519 n (Z l)) (x l)) (hy : ∀ l, Cone (S.w083519 n (Z l)) (y l)) :
    w530770 (w381257 Finset.univ x) (w381257 Finset.univ y) = ∑ l, w530770 (x l) (y l) := by
  obtain ⟨ℒ, flat, mem, -, w775305⟩ := S.w500293 w512847
  rw [flat.w456797 (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ e => w775305 l k _ _ e.symm (hx l) (hy k)) (by simp)

theorem w854967 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    w530770 (w381257 Finset.univ fun l => S.G γ n (j l) (Z l)) (w381257 Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      w025060 p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [w434269 S w512847 (fun l => w182975 S hγ (hj l) _) fun l => w182975 S hγ' (hj' l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.gram _ _ _ _ _ _ hγ hγ' (hj l) (hj' l) ((w834876.1 w512847).1 l)

theorem w464325 (hγ : w727035 p γ) (hj : ∀ l, j l ≤ n) :
    w530770 (w851296 W fun ω l => Z l ω) (w381257 Finset.univ fun l => S.G γ n (j l) (Z l)) = w254600 p γ * ∑ l, (j l : ℝ) := by
  rw [w845605 w512847 Finset.univ fun _ _ => by simp [funext_iff],
    w434269 S w512847 (fun l => w049007 S _) fun l => w182975 S hγ (hj l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.w308441 hγ (hj l) ((w834876.1 w512847).1 l)

theorem w099975 (hγ : w727035 p γ) (hj : ∀ l, j l ≤ n) : w521195 (w381257 Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
    v050344 (fun ω l => Z l ω) (w381257 Finset.univ fun l => S.G γ n (j l) (Z l)) :=
  let ⟨_, flat, mem, hN, _⟩ := S.w500293 w512847
  hN _ (flat.w298875 fun l _ => mem l _ (w182975 S hγ (hj l) _))

theorem w169312 (hγ : w727035 p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (w381257 Finset.univ fun l => S.G γ n (j l) (Z l)) =
      w381257 Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) :=
  let ⟨_, flat, mem, _⟩ := S.w500293 w512847
  flat.w909269 e (fun l => mem l _ (w182975 S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.w006941 hγ ((w834876.1 w512847).1 l)]

theorem w365455 (hγ : w727035 p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : w074979 0 (S.G γ n i) (fun ω l => Z l ω) (fun z => c * z l)
      (w381257 Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.w500293 w512847
  have mem' : ∀ k, S.G γ n (j k) (Z k) ∈ ℒ := fun k => mem k _ (w182975 S hγ (hj k) _)
  obtain ⟨χ, rfl⟩ := hc
  rw [← Finset.insert_erase (Finset.mem_univ l), w665105 flat (Finset.notMem_erase l _) fun k _ => mem' k]
  refine w074979.box (S.w907751 hγ hi) (hN _ (mem' l)).2 (hN _ (flat.w298875 fun k _ => mem' k)).2
    fun E hE ind => dist_le_zero.2 ?_
  exact S.w826114 hγ hi (hj l) (by omega) χ E (Z l) (w250976.2 ⟨hE, (w834876.1 w512847).1 l,
    ind.mono (w894829.w656511 E) fun _ _ e => congrFun e l⟩)

theorem w499822 (hγ : w727035 p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : w369767 fun ω => ∑ l, c l * Z l ω) :
    i * w025060 p γ γ ≤ w530770 (S.G γ n i fun ω => ∑ l, c l * Z l ω) (w381257 Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, w605702⟩ := v983619 hγ
  have key := w504155 (S.w907751 hγ hi) (S.w862361 hγ w605702 hi) w512847.1 (f := fun z => ∑ l, c l * z l) hA
    (w099975 S w512847 hγ hj).2 (w574712 fun l _ => w365455 S w512847 hγ hj hi l (hc l))
  have norm := S.gram _ _ _ _ _ _ hγ hγ hi hi hA
  rw [min_self, w206583] at norm
  rw [zero_mul, sub_zero] at key
  exact norm.ge.trans key

end w357961.w560388.w546387
