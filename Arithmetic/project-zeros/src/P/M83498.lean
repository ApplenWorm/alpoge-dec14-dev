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
  simp [w830422, v832052]

variable (c : v174840 M) (n : ℕ) (N : ℤ)

def v930599 : M.Sub (Fin n) := w247121 (fun m => v512875 c.z m ⊓ v512875 c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit :=
    ((S ⊔ w247121 (v512875 c.z) n (N + 1)) ⊓ v930599 c n N).map (v832052 K n)

def w483276 (x : Fin n → M.W) : M.W := ∑ i : Fin n, v780494 c (N - i) (x i)

variable {c n N}

theorem w490325 (x : Fin n → M.W) (i : Fin n) : v780494 c (N - i) (w483276 c n N x) =
    v780494 c (N - i) (x i) := by
  rw [w483276, map_sum, Finset.sum_eq_single i
    (fun j _ hj => w720777 c (fun h => hj (Fin.ext (by omega))) _) (by simp), w128075]

theorem w863920 {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  v747052.Sub.v146988 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem w960316 {x : Fin n → M.W} :
    x ∈ (w247121 (v512875 c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (v512875 c.z (N - i + 1)).v602622 := by
  rw [w164950]; simp only [add_sub_right_comm]

private theorem w435955 {x : Fin n → M.W} (hx : x ∈ (w247121 (v512875 c.z) n (N + 1)).1) (i : Fin n) :
    v780494 c (N - i) (x i) = 0 :=
  w319508.1 (w960316.1 hx i) _ (lt_add_one _)

private theorem w335940 {d : Fin n → M.W} (hd : d ∈ (v930599 c n N).1) (i : Fin n) :
    v780494 c (N - i) (d i) = d i := by
  have h : d i ∈ (v512875 c.z (N - i) ⊓ v512875 c.z' (-(N - i))).v602622 := w164950.1 hd i
  exact w942929 (v747052.Sub.w362631.1 h).1 (v747052.Sub.w362631.1 h).2

private theorem w454207 (x : Fin n → M.W) : (fun i : Fin n => v780494 c (N - i) (x i)) ∈ (v930599 c n N).1 := by
  unfold v930599
  exact w164950.2 fun i => v747052.Sub.w362631.2 ⟨w719578 c _ _, w920194 c _ _⟩

private theorem w890361 {d : Fin n → M.W} (hd : d ∈ (v930599 c n N).1) :
    w483276 c n N d = ∑ i, d i :=
  Finset.sum_congr rfl fun i _ => w335940 hd i

private theorem w193998 {x : Fin n → M.W} (hx : x ∈ (w247121 (v512875 c.z) n N).1) :
    x - (fun i : Fin n => v780494 c (N - i) (x i)) ∈ (w247121 (v512875 c.z) n (N + 1)).1 :=
  w960316.2 fun i => w696826 (w164950.1 hx i)

variable {S : M.Sub (Fin n)} (hS : S ≤ w247121 (v512875 c.z) n N)
include hS

theorem w737068 {w : M.W} : w ∈ (lead c n N S).v602622 ↔ ∃ x ∈ S.1, w483276 c n N x = w := by
  rw [lead, v747052.Sub.w677084]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hd⟩ := v747052.Sub.v695908.1 hy
    obtain ⟨s, hs, u, hu, rfl⟩ := v747052.Sub.v041526.1 hy
    refine ⟨s, hs, ?_⟩
    rw [w761971, ← w890361 hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, w435955 hu i, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => v780494 c (N - i) (x i), v747052.Sub.v695908.2 ⟨v747052.Sub.v041526.2
      ⟨x, hx, _, neg_mem (w193998 (hS hx)), by abel⟩, w454207 x⟩, ?_⟩
    rw [w761971]
    rfl

theorem w053473 : w322504.w553964 (lead c n N S) =
    w322504.w553964 S - w322504.w553964 (M := M) (S ⊓ w247121 (v512875 c.z) n (N + 1)) := by
  have w441061 : (S ⊔ w247121 (v512875 c.z) n (N + 1)) ⊓ v930599 c n N ⊓ v747052.Sub.v663963 (v832052 K n) ⊥ = ⊥ := by
    refine le_bot_iff.1 (v747052.Sub.w432579.2 fun y hy => v747052.Sub.v860310.2 ?_)
    obtain ⟨hT, h0⟩ := v747052.Sub.v695908.1 hy
    have hd := (v747052.Sub.v695908.1 hT).2
    have hs : ∑ j, y j = 0 := (w761971 (K := K) y).symm.trans (congrFun (v747052.Sub.v860310.1 h0) ())
    refine funext fun i => ?_
    show y i = 0
    rw [← w335940 hd i, ← w490325, w890361 hd, hs, map_zero]
  have hinf : (S ⊔ w247121 (v512875 c.z) n (N + 1)) ⊓ v930599 c n N ⊓ w247121 (v512875 c.z) n (N + 1) = ⊥ := by
    refine le_bot_iff.1 (v747052.Sub.w432579.2 fun y hy => v747052.Sub.v860310.2 (funext fun i => ?_))
    obtain ⟨hT, hy⟩ := v747052.Sub.v695908.1 hy
    rw [← w335940 (v747052.Sub.v695908.1 hT).2 i]
    exact w435955 hy i
  have hsup : (S ⊔ w247121 (v512875 c.z) n (N + 1)) ⊓ v930599 c n N ⊔ w247121 (v512875 c.z) n (N + 1) =
      S ⊔ w247121 (v512875 c.z) n (N + 1) := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le ?_ le_sup_right)
    refine v747052.Sub.w432579.2 fun x hx => v747052.Sub.v041526.2 ⟨fun i => v780494 c (N - i) (x i),
      v747052.Sub.v695908.2 ⟨v747052.Sub.v041526.2 ⟨x, hx, _, neg_mem (w193998 (hS hx)), by abel⟩,
        w454207 x⟩, _, w193998 (hS hx), by abel⟩
  have h1 := w322504.w361357 (v832052 K n) ((S ⊔ w247121 (v512875 c.z) n (N + 1)) ⊓ v930599 c n N)
  have h2 := w322504.w863387 ((S ⊔ w247121 (v512875 c.z) n (N + 1)) ⊓ v930599 c n N) (w247121 (v512875 c.z) n (N + 1))
  have h3 := w322504.w863387 S (w247121 (v512875 c.z) n (N + 1))
  rw [w441061, w322504.w629957] at h1
  rw [hsup, hinf, w322504.w629957] at h2
  rw [lead]
  linarith
omit hS

private theorem w612169 {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {A' : M.Sub (Fin n')}
    (hA : A ≤ w247121 (v512875 c.z) n N) (hA' : A' ≤ w247121 (v512875 c.z) n' N')
    (h : ∀ w, (∃ x ∈ A.1, w483276 c n N x = w) ↔ ∃ x ∈ A'.1, w483276 c n' N' x = w) :
    lead c n N A = lead c n' N' A' :=
  le_antisymm (v747052.Sub.w876561 fun w hw => (w737068 hA').2 ((h w).1 ((w737068 hA).1 hw)))
    (v747052.Sub.w876561 fun w hw => (w737068 hA).2 ((h w).2 ((w737068 hA').1 hw)))

private theorem w029278 (x : Fin n → M.W) :
    w483276 c (n + 1) (N + 1) (Fin.cons 0 x : Fin (n + 1) → M.W) = w483276 c n N x := by
  rw [w483276, w483276, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one,
    add_sub_add_right_eq_sub]

private theorem w544333 (h : N - n < -(c.R : ℤ)) (y : Fin (n + 1) → M.W) :
    w483276 c n N (v089970 M.W (trunc K n (n + 1)) y) = w483276 c (n + 1) N y := by
  rw [w581434 (Nat.le_succ n), w483276, w483276, Fin.sum_univ_castSucc, Fin.val_last,
      w790859 h, add_zero]
  rfl

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : w657597 M)

def v288850 (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (v762676 𝔟 (v512875 c.z) g (2 * c.R + 1) c.R)

private theorem w929087 :
    v762676 𝔟 (v512875 c.z) g n N ⊓ w247121 (v512875 c.z) n (N + 1) = v762676 𝔟 (v512875 c.z) g n (N + 1) := by
  rw [v762676, v762676, inf_assoc, inf_eq_right.2 (w332834 (w394216 c.z) n N)]

variable (hg : g.det ≠ 0)
include hg

theorem w383007 (c : v174840 M) : w322504.w553964 (v288850 𝔟 g c) = 𝔟.v857391 := by
  rw [v288850, w053473 (w570909 𝔟 (v512875 c.z)), w929087]
  exact w936900 𝔟 (v512875 c.z) hg (w876114 c.int (by omega)) (w129404 c.int (by omega))

private theorem w380376 (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (v762676 𝔟 (v512875 c.z) g (n + 1) (N + 1)) =
        lead c n N (v762676 𝔟 (v512875 c.z) g n N) := by
  refine w612169 (w570909 𝔟 _) (w570909 𝔟 _) fun w => ?_
  rw [w178770 𝔟 (v512875 c.z) hg (w876114 c.int (m := N + 1) (by omega))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by rw [w124109, w029278]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, by rw [w124109, w029278]⟩

private theorem w388616 (h : N - n < -(c.R : ℤ)) :
    lead c (n + 1) N (v762676 𝔟 (v512875 c.z) g (n + 1) N) = lead c n N (v762676 𝔟 (v512875 c.z) g n N) := by
  refine w612169 (w570909 𝔟 _) (w570909 𝔟 _) fun w => ?_
  rw [← w659273 𝔟 (v512875 c.z) hg (w129404 c.int (m := N - n) h.le)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hy, w544333 h y⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨y, hy, (w544333 h y).symm⟩

theorem w584128 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (v762676 𝔟 (v512875 c.z) g n N) =
    v288850 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [w380376 𝔟 hg (n := n) (N := N') (by omega)]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [w388616 𝔟 hg (n := n) (N := c.R) (by omega)]
        apply ih <;> omega

end w904492.w122954
end w357961
