module

public import P.M33883

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

def v832052 (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem w761971 {n : ℕ} (x : Fin n → M.W) : v089970 M.W (v832052 K n) x () = ∑ i, x i := by
  simp only [w830422, v832052, one_smul]

variable (c : v174840 M) (n : ℕ) (N : ℤ)

def v930599 : M.Sub (Fin n) := w247121 (fun m => v512875 c.z m ⊓ v512875 c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ w247121 (v512875 c.z) n (N + 1)) ⊓ v930599 c n N).map (v832052 K n)

def w483276 (x : Fin n → M.W) : M.W := ∑ i : Fin n, v780494 c (N - i) (x i)

variable {c n N}

theorem w490325 (x : Fin n → M.W) (i : Fin n) : v780494 c (N - i) (w483276 c n N x) = v780494 c (N - i) (x i) := by
  rw [w483276, map_sum, Finset.sum_eq_single i (fun k _ hk => w720777 c (by omega) _) (by simp), w128075]

theorem w863920 {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  v146988 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem w347596 {x : Fin n → M.W} :
    x ∈ (w247121 (v512875 c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (v512875 c.z (N - i + 1)).v602622 := by
  simp only [w164950, add_sub_right_comm]

private theorem w335940 {d : Fin n → M.W} (hd : d ∈ (v930599 c n N).1) (i : Fin n) :
    v780494 c (N - i) (d i) = d i := w942929 (w164950.1 hd i).1 (w164950.1 hd i).2

private theorem w454207 (x : Fin n → M.W) : (fun i : Fin n => v780494 c (N - i) (x i)) ∈ (v930599 c n N).1 :=
  w164950.2 fun _ => w362631.2 ⟨w719578 c _ _, w920194 c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ w247121 (v512875 c.z) n N)
include hS

theorem w737068 {w : M.W} : w ∈ (lead c n N S).v602622 ↔ ∃ x ∈ S.1, w483276 c n N x = w := by
  simp only [lead, w677084, w761971]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := v041526.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← w335940 hd' i, Pi.add_apply, map_add, w319508.1 (w347596.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨v041526.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, w454207 x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (w347596.2 fun i => w696826 (w164950.1 (hS hx) i))

theorem w053473 : w322504.w553964 (lead c n N S) = w322504.w553964 S - w322504.w553964 (M := M) (S ⊓ w247121 (v512875 c.z) n (N + 1)) := by
  set P := w247121 (v512875 c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ v930599 c n N ⊓ Sub.v663963 (v832052 K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : w483276 c n N d = 0 := by
      have := congrFun (v860310.1 (v205885.1 hd.2)) ()
      rw [w761971] at this
      exact (Finset.sum_congr rfl fun i _ => w335940 hd.1.2 i).trans this
    refine v860310.2 (funext fun i => ?_)
    rw [← w335940 hd.1.2 i, ← w490325, h₀, map_zero, Pi.zero_apply]
  have w821279 : (S ⊔ P) ⊓ v930599 c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    v860310.2 (funext fun i => w136893 (w347596.1 hd.2 i) (w164950.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ v930599 c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => v780494 c (N - i) (x i)) ∈ P.1 :=
      w347596.2 fun i => w696826 (w164950.1 (hS hx) i)
    refine v041526.2 ⟨_, ⟨v041526.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, w454207 x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := w322504.w361357 (v832052 K n) ((S ⊔ P) ⊓ v930599 c n N)
  have h₂ := w322504.w863387 ((S ⊔ P) ⊓ v930599 c n N) P
  have h₃ := w322504.w863387 S P
  rw [ker, w322504.w629957] at h₁
  rw [w821279, span, w322504.w629957] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : w657597 M)

def v288850 (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (v762676 𝔟 (v512875 c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem w383007 (c : v174840 M) : w322504.w553964 (v288850 𝔟 g c) = 𝔟.v857391 := by
  rw [v288850, w053473 (w570909 _ _), ← w936900 𝔟 (v512875 c.z) hg (N := c.R) (n := 2 * c.R)
    (w876114 c.int (by omega)) (w129404 c.int (by omega)), v762676, inf_assoc,
    inf_eq_right.2 (w332834 (w394216 _) _ _), v762676]

private theorem w380376 (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (v762676 𝔟 (v512875 c.z) g (n + 1) (N + 1)) = lead c n N (v762676 𝔟 (v512875 c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, w483276 c (n + 1) (N + 1) (Fin.cons 0 x) = w483276 c n N x := fun x => by
    simp [w483276, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [w690527, w690527, w737068 (w570909 _ _), w737068 (w570909 _ _),
    w178770 𝔟 _ hg (w876114 c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, w124109, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, w124109, cons]⟩

private theorem w388616 (h : N - n < -c.R) :
    lead c (n + 1) N (v762676 𝔟 (v512875 c.z) g (n + 1) N) = lead c n N (v762676 𝔟 (v512875 c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, w483276 c (n + 1) N x = w483276 c n N (v089970 M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [w581434 n.le_succ, w483276, Fin.sum_univ_castSucc, Fin.val_last, w790859 h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [w690527, w690527, w737068 (w570909 _ _), w737068 (w570909 _ _),
    ← w659273 𝔟 _ hg (w129404 c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem w584128 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (v762676 𝔟 (v512875 c.z) g n N) = v288850 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, w388616 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [v288850, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← w380376 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end w904492.w122954
end w357961
