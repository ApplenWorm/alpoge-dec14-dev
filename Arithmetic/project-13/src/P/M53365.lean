import P.M25510
import P.M61759
import P.M52590

section

open scoped BigOperators
noncomputable section
namespace w439130.One
open MvPolynomial NumberField w357961 w357961.w560388.w846893 w439130.V w439130.V.v817492 w439130.V.w618655
open w439130.V.w214750.v126221 (subst)
open Fintype (card)
open w439130.V.v621234 (w884527)
open w439130.w966260.Core (v827334)

section w956067
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def v015178 (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end w956067

def w255620 : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
    (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι),
  lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι, (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n,
    (∀ l, w (v015178 M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ, (∀ l, w (M l i) ≤ B) →
      w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def w652294 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (i : Fin n),
  lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, v015178 M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure w636955 (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def w636955.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : w636955 ι s s' r' S) :
    w636955 ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

structure w289150 (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace w289150
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : w289150 σ s s' r) {S : Type}
  [CommRing S]
  (z : w636955 (σ ⊕ Fin r) s s' r' S)

def w225876 (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def v798554 (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def w382262 : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def v408170 (i : Fin (s + r + 1)) : S := lead (κ.w382262 z) κ.τ i

def v929462 : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def w049674 (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def v493246 : v696134 (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.v929462 z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then v015178 (κ.w382262 z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.v408170 z (j.natAdd s).succ, 1 - κ.w049674 (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else v015178 (κ.w382262 z) κ.τ (j.natAdd s) l,
      κ.v408170 z (j.natAdd s).succ, κ.w049674 (s + j) - κ.w049674 (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.v408170 z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.v408170 z (j.natAdd s).castSucc,
      κ.w049674 (s + j + 1) - κ.w049674 (s + j), 0)

def w464261 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.v408170 z (Fin.last _) ^ l', κ.v408170 z ⟨s, by omega⟩ ^ l',
    l' * (κ.w049674 (s + r) - κ.w049674 s) - κ.v798554 D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def v703907 (W : ℕ) : Prop := κ.w225876 W ∧ IsUnit (κ.v929462 z) ∧ ∀ i, IsUnit (κ.v408170 z i)
end w289150

structure w851305 (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : w636955 (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  w667821 : ψ → w289150 σ s s' r
  classes : v995985 Φ (Bool × Bool) ψ (v696134 (σ ⊕ Fin r) r' r)

def v760179 {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def w851305.w323743 {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : v963597 σ r)
    (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      w021680 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, w021680 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (v882934 fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, w021680 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else w021680 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, w021680 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.w667821 f).v703907 z W ∧ v760179 v (𝒩.w667821 f).real (some (𝒩.classes.β f))
      ((𝒩.w667821 f).w464261 z D W l') ∧
    ∀ i, v760179 v (𝒩.w667821 f).real (𝒩.classes.z f i) ((𝒩.w667821 f).v493246 z i)

def w750940 : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : v963597 σ r)
  (𝓜 : v827334 γ 𝓛.s Φ Unit) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), w094771 I c → w884527 𝓜 c T Θ v →
    𝒩.w323743 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, w094771 I c →
      w037331 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def w133384 : Prop :=
  v748001.w800262 → w652294 → w636801 → w694892 → w579700 → w750940

end w439130.One

end

end

section

namespace w439130.One
open Matrix

section
variable {L ι : Type} [Field L] {n : ℕ} (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n)

theorem w470561 {m : ℕ} (h : m ≤ n) (f : Fin n → L) (hf : ∀ j : Fin n, m ≤ j → f j = 0) :
    ∑ b : Fin m, f (b.castLE h) = ∑ j, f j :=
  Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _
    (fun j hj => hf j (not_lt.1 fun hl => hj ⟨⟨j, hl⟩, rfl⟩)) fun _ => rfl

theorem w414413 {c : Fin n → L} (h₁ : c i = 1) (h₂ : ∀ j, i < j → c j = 0)
    (h₃ : ∀ a < i, ∑ j, M (τ a) j * c j = 0) (l : ι) :
    v015178 M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j := by
  let P : Matrix (Fin (i + 1)) (Fin (i + 1)) L :=
      M.submatrix (Function.update τ i l ∘ Fin.castLE i.2) (Fin.castLE i.2)
  have key := det_updateCol_sum P (Fin.last i) fun b => c (b.castLE i.2)
  have row : ∀ a : Fin i, Function.update τ i l (Fin.castLE i.2 a.castSucc) =
      τ (Fin.castLE i.2.le a) := fun a =>
    Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _
  have col : ∀ a, ∑ b, c (Fin.castLE i.2 b) • P a b = ∑ j,
      M (Function.update τ i l (Fin.castLE i.2 a)) j * c j := fun a => by
    rw [← w470561 i.2 _ fun j hj => by rw [h₂ j hj, mul_zero]]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [show c (Fin.castLE i.2 (Fin.last i)) = 1 from h₁, one_smul, det_succ_column _ (Fin.last _),
      Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun a _ => by rw [updateCol_self, col, row, h₃ _ a.2, mul_zero, zero_mul],
                                       zero_add, updateCol_self,
    col, show Fin.castLE i.2 (Fin.last i) = i from rfl, Function.update_self,
        Even.neg_one_pow ⟨_, rfl⟩, one_mul,
    Fin.succAbove_last] at key
  refine key.symm.trans ((mul_comm _ _).trans (congrArg (· * _) (congrArg det ?_)))
  ext a b
  rw [submatrix_apply, updateCol_ne (Fin.castSucc_lt_last b).ne]
  exact congrArg (M · _) (row a)

theorem w841397 : v015178 M τ i (τ i) = lead M τ i.succ := by rw [v015178, Function.update_eq_self]

theorem w420624 (h : lead M τ i.castSucc ≠ 0) :
    ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧ ∀ a < i, ∑ j, M (τ a) j * c j = 0 := by
  let N : Matrix (Fin i) (Fin i) L := M.submatrix (τ ∘ Fin.castLE i.2.le) (Fin.castLE i.2.le)
  obtain ⟨d, hd⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 (Ne.isUnit h))
    fun a => -M (τ (a.castLE i.2.le)) i
  refine ⟨fun j => (if h : j < i then d ⟨j, h⟩ else 0) + if j = i then 1 else 0, by simp,
    fun j hj => by simp [hj.ne', hj.not_gt], fun a ha => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [← w470561 i.2.le _ fun j hj => by
      rw [dif_neg (show ¬ j < i from not_lt.2 hj), mul_zero], add_eq_zero_iff_eq_neg]
  exact (Finset.sum_congr rfl fun b _ => by
      rw [dif_pos (show Fin.castLE i.2.le b < i from b.2)]; rfl).trans (congrFun hd ⟨a, ha⟩)
end

theorem w985723 : w652294 := fun _ _ _ _ M τ i h =>
  let ⟨c, h₁, h₂, h₃⟩ := w420624 M τ i h
  ⟨c, h₁, h₂, w414413 M τ i h₁ h₂ h₃⟩

theorem w167067 : w255620 := by
  classical
  intro L ι _ w n M τ₀ h₀
  have := Finite.of_equiv _ τ₀
  have : Nonempty (Fin n ≃ ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n ≃ ι => toLex fun i : Fin n =>
      w (lead M τ i.succ)
  have congr : ∀ (τ τ' : Fin n → ι) (i : Fin (n + 1)), (∀ a : Fin n, (a : ℕ) < i → τ a = τ' a) →
      lead M τ i = lead M τ' i :=
    fun τ τ' i h => congrArg (fun f => (M.submatrix f _).det) (funext fun a => h _ a.2)
  have w053006 : ∀ i a : Fin n, i ≤ a → w (v015178 M τ i (τ a)) ≤ w (lead M τ i.succ) :=
      fun i a hia => by
    have low : ∀ b < i, ((Equiv.swap i a).trans τ) b = τ b := fun b hb => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hb.ne (hb.trans_le hia).ne]
    refine not_lt.1 fun hlt => (hτ ((Equiv.swap i a).trans τ)).not_gt ⟨i, fun j hj => congrArg w
      (congr _ _ _ fun b hb => (low b (lt_of_le_of_lt (Nat.le_of_lt_succ hb) hj)).symm),
          hlt.trans_eq (congrArg w ?_)⟩
    refine congr _ _ _ fun b hb => ?_
    rcases (show b ≤ i from Nat.le_of_lt_succ hb).eq_or_lt with rfl | hb
    · rw [Function.update_self, Equiv.trans_apply, Equiv.swap_apply_left]
    · rw [Function.update_of_ne hb.ne, low b hb]
  have step : ∀ i : Fin n, lead M τ i.castSucc ≠ 0 → lead M τ i.succ ≠ 0 ∧ ∀ l, w (v015178 M τ i l) ≤
      w (lead M τ i.succ) := by
    intro i h
    obtain ⟨c, h₁, h₂, h₃⟩ := w420624 M τ i h
    have le : ∀ l, w (v015178 M τ i l) ≤ w (lead M τ i.succ) := fun l => by
      obtain ⟨a, rfl⟩ := τ.surjective l
      rcases lt_or_ge a i with ha | ha
      · rw [w414413 M τ i h₁ h₂ h₃, h₃ a ha, mul_zero, map_zero]
        exact w.nonneg _
      · exact w053006 i a ha
    refine ⟨fun e => one_ne_zero (h₁.symm.trans
        (congrFun (eq_zero_of_mulVec_eq_zero h₀ (v := c) (funext fun a => ?_)) i)), le⟩
    have := le (τ₀ a)
    rw [e, map_zero, w414413 M τ i h₁ h₂ h₃] at this
    exact (mul_eq_zero.1 (w.eq_zero.1 (le_antisymm this (w.nonneg _)))).resolve_left h
  have ne : ∀ i, lead M τ i ≠ 0 := Fin.induction (det_fin_zero.trans_ne one_ne_zero) fun i h =>
      (step i h).1
  refine ⟨τ, ne, fun i => ⟨(step i (ne _)).2, fun B hB => ?_⟩⟩
  have red : ∀ j : ℕ, j ≤ i → ∃ c : Fin n → L, c i = 1 ∧ (∀ k, i < k → c k = 0) ∧
      (∀ a : Fin n, (a : ℕ) < j → ∑ k, M (τ a) k * c k = 0) ∧ ∀ l, w (∑ k, M l k * c k) ≤
          2 ^ j * B ∧
        (IsNonarchimedean w → w (∑ k, M l k * c k) ≤ B) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨Pi.single i 1, by simp, fun k hk => by simp [hk.ne'], fun _ h =>
          absurd h (Nat.not_lt_zero _),
        fun l => by simp [Pi.single_apply, hB l]⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, h₁, h₂, h₃, h₄⟩ := ih (by omega)
      let j' : Fin n := ⟨j, by omega⟩
      obtain ⟨d, d₁, d₂, d₃⟩ := w420624 M τ j' (ne _)
      have hd := w414413 M τ j' d₁ d₂ d₃
      have e : ∀ l, ∑ k, M l k * (c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k) =
          ∑ k, M l k * c k + -((∑ k, M (τ j') k * c k) * (v015178 M τ j' l / lead M τ j'.succ)) :=
              fun l => by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (M l _), ← Finset.mul_sum, hd]
        ring
      have b : ∀ l, w (-((∑ k, M (τ j') k * c k) * (v015178 M τ j' l / lead M τ j'.succ))) ≤
          w (∑ k, M (τ j') k * c k) :=
        fun l => by
          rw [w.map_neg, map_mul, map_div₀]
          exact mul_le_of_le_one_right (w.nonneg _)
              (div_le_one_of_le₀ ((step j' (ne _)).2 l) (w.nonneg _))
      refine ⟨fun k => c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k,
        by simp only [h₁, d₂ i hj, mul_zero, sub_zero],
        fun k hk => by simp only [h₂ k hk, d₂ k (lt_trans hj hk), mul_zero, sub_zero], fun a ha =>
                         ?_, fun l => ?_⟩
      · rw [e]
        rcases (show a ≤ j' from Nat.le_of_lt_succ ha).eq_or_lt with rfl | ha
        · rw [w841397, div_self (ne _), mul_one, add_neg_cancel]
        · rw [h₃ a ha, hd, d₃ a ha, mul_zero, zero_div, mul_zero, neg_zero, add_zero]
      · rw [e, pow_succ]
        exact ⟨(w.add_le _ _).trans (by linarith [(h₄ l).1, (h₄ (τ j')).1, b l]),
          fun hw => (hw _ _).trans (max_le ((h₄ l).2 hw) ((b l).trans ((h₄ _).2 hw)))⟩
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := red i le_rfl
  rw [← w841397, w414413 M τ i h₁ h₂ h₃, map_mul, mul_comm]
  exact ⟨mul_le_mul_of_nonneg_right ((h₄ _).1.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two i.2.le)
    ((w.nonneg _).trans (hB (τ i))))) (w.nonneg _), fun hw =>
        mul_le_mul_of_nonneg_right ((h₄ _).2 hw) (w.nonneg _)⟩

end w439130.One

end
