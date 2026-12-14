module

public import P.M55193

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
  refine (w493967 _ _).trans ?_
  have h : ∀ j : Fin (i + 1), w225675 D (mono j (w721243 d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine w496053 ?_
    have h1 : ((w733006 fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast w513146 _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (w733006 fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [w721243]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => w603083 _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma w474602 (φ : w870640 i d → F) : w988864 0 (i + 1) (w665339 φ) :=
  w988864.v227210 fun j _ => w468855 _ (Nat.zero_le _) j.2

lemma v868077 {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = w555256 (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = w555256 (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w555256, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, w555256, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma w601865 (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : w654877) := by
  cases s <;> simp [mono]

def v952775 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def v379607 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : w870640 i d) : F := w687516 (d + 1) (v952775 d c p a.1) a.2

lemma w592022 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    w733006 (fun t => v379607 d c p (j, t)) = v952775 d c p j := by
  refine w042790 (n := d + 1) (k := v952775 d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [v952775, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [v952775, Fin.snoc_castSucc]; omega

lemma w320785 (h : c + m < 2 ^ d) : (v379607 (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, v952775 d c p j = v952775 d c q j := fun j => by rw [← w592022 h, ← w592022 h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [v952775] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [v952775, Fin.snoc_last] at h1
    omega

lemma w817970 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    w665339 (v379607 d c p) = w555256 (w515007 Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [w665339, w721243, w592022 h, Fin.prod_univ_castSucc, v952775, Fin.snoc_last, Fin.snoc_castSucc, w515007, ← v868077]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem w319749 {w : w654877} (hD : 0 < D) (hn : w225675 D w ≤ 2 ^ m) (he : w988864 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (w870640 i d → F) → SignType, w908819 i (∑ φ, w665339 φ * (β φ : w654877)) w := by
  obtain ⟨b, hb⟩ := v436608 (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (v379607 d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (v379607 d (D * m)) (w320785 h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(w320785 h).extend_apply, w817970 h, w601865 i (b p.1 p.2), mul_assoc]

end
end w357961.v810778.w375491
