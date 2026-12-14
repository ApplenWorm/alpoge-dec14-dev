module
public import P.M55193
import P.M76981

@[expose] public section

namespace w357961.v810778.w375491
open Finset w933934 Classical
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section

def w721243 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (w733006 v : ℤ) - 2 ^ d)

abbrev w870640 (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def w665339 {i d : ℕ} (φ : w870640 i d → F) : w654877 := ∏ j : Fin (i + 1), mono j (w721243 d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma w910940 (hD : 2 ^ d ≤ D) (φ : w870640 i d → F) : w225675 D (w665339 φ) ≤ 2 ^ (i + 1) := by
  have hD' : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
  simpa [w665339] using w545467.w156575 (D := D) (b := 1)
    (f := fun j : Fin (i + 1) => mono j (w721243 d fun t => φ (j, t))) fun j => by
      have h1 : ((w733006 fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
        exact_mod_cast (pow_succ 2 d) ▸ w513146 fun t => φ (j, t)
      refine (w496053 (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
        simp only [w721243] <;> linarith [Nat.cast_nonneg (α := ℤ) (w733006 fun t => φ (j, t))]

lemma w474602 (φ : w870640 i d → F) : w988864 0 (i + 1) (w665339 φ) :=
  w988864.v227210 fun j _ => w468855 _ (Nat.zero_le _) j.isLt

lemma v868077 {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = w555256 (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, w555256, AddMonoidAlgebra.prod_single]

lemma w601865 (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : w654877) := by
  cases s <;> simp [mono]

def v952775 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def v379607 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : w870640 i d) : F := w687516 (d + 1) (v952775 d c p a.1) a.2

lemma w592022 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    w733006 (fun t => v379607 d c p (j, t)) = v952775 d c p j := by
  show w733006 (w687516 (d + 1) (v952775 d c p j)) = _
  refine w042790 ?_
  rw [pow_succ]
  have := p.2.isLt
  induction j using Fin.lastCases with
  | last => simp only [v952775, Fin.snoc_last]; omega
  | cast j => have := (p.1 j).isLt; simp only [v952775, Fin.snoc_castSucc]; omega

lemma w320785 (h : c + m < 2 ^ d) : (v379607 (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : v952775 d c p j = v952775 d c q j := by
    rw [← w592022 h p j, ← w592022 h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp only [v952775, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (funext fun j => Fin.ext (by have := h1 j; omega)) (Fin.ext (by omega))

lemma w817970 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    w665339 (v379607 d c p) = w555256 (w515007 Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have hc : c ≤ 2 ^ d := by omega
  have hm : p.2.1 ≤ 2 ^ d := by have := p.2.isLt; omega
  simp only [w665339, w721243, w592022 h, Fin.prod_univ_castSucc, v952775, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rw [v868077, w515007]
  congr 3
  · funext r
    congr 1
    push_cast [Nat.cast_sub hc]
    ring
  · push_cast [Nat.cast_sub hm]
    ring

theorem w319749 {w : w654877} (hD : 0 < D) (hn : w225675 D w ≤ 2 ^ m) (he : w988864 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (w870640 i d → F) → SignType, w908819 i (∑ φ, w665339 φ * (β φ : w654877)) w := by
  obtain ⟨b, hb⟩ := v436608 (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e w681963 j hj => ⟨⟨j, (he e w681963 j hj).2⟩, rfl⟩
  have hi := w320785 (i := i) (m := m) h
  let β := Function.extend (v379607 (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => w665339 (v379607 d (D * m) p) * ((b p.1 p.2 : SignType) : w654877))
    (fun φ => w665339 φ * (β φ : w654877)) (fun φ hφ => by simp [β, Function.extend_apply' _ _ _ hφ])
    fun p => by simp [β, hi.extend_apply]]
  simpa only [Fintype.sum_prod_type, w817970 h, mul_assoc, ← w601865] using hb

end
end w357961.v810778.w375491
