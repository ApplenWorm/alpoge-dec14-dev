module
public import P.M54315
public import P.M61922
public import P.M83079
public import P.M30268

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

def w497955 {q : ℕ} (P Ω v : ℕ) (X : w131897 → ZMod q) : w131897 → ZMod P × ZMod v :=
  v908891 (w398963 P (w136914 X)) (w659160 Ω v X)

variable (w : w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem w305898 (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)}
    (hX : w369767 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) {w282358 z : ℝ} (hs : ∀ α, (s α : ℝ) ≤ w282358)
    (hz : ∀ α, Real.log (q α) ≤ z) :
    dist ((w.A.pl P).v885041 (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) s)) v887503.o ^ 2 ≤
      w282358 ^ 2 * Fintype.card σ * z := by
  have hI : w380137 fun α => w497955 P (Ω α) (v α) (X α) := w512941 (P : ℕ) hX
  have w815779 : ∀ α, w369767 (X α) := (w834876.1 hX).1
  rw [(w.A.pl P).w128974, w573395 (w163679 (A := w.A) hI.1 s), ← w206583,
    w366109 w.A.tow058570 ⟨2, by norm_num, by norm_num⟩ hI hI.1]
  have hH : ∀ α, H (w497955 P (Ω α) (v α) (X α)) ≤ z := by
    intro α
    have h1 : H (w497955 P (Ω α) (v α) (X α)) ≤ H (X α) :=
      w899499 (w815779 α).1 (fun ω ω' h => by simp [w497955, v908891, w398963, w136914, w659160, h])
    have h2 : H (X α) ≤ Real.log (q α) := by
      have h3 := w340130 (w815779 α).1
      rwa [ZMod.card] at h3
    exact h1.trans (h2.trans (hz α))
  calc ∑ α, (s α : ℝ) * s α * H (w497955 P (Ω α) (v α) (X α)) ≤ ∑ _α : σ, w282358 ^ 2 * z := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hs0 : (0 : ℝ) ≤ s α := (s α).2
        have w152520 := w763856 (w497955 P (Ω α) (v α) (X α))
        have hss : (s α : ℝ) * s α ≤ w282358 ^ 2 := by nlinarith [hs α]
        calc (s α : ℝ) * s α * H (w497955 P (Ω α) (v α) (X α))
            ≤ w282358 ^ 2 * H (w497955 P (Ω α) (v α) (X α)) := mul_le_mul_of_nonneg_right hss w152520
          _ ≤ w282358 ^ 2 * z := mul_le_mul_of_nonneg_left (hH α) (sq_nonneg _)
    _ = w282358 ^ 2 * Fintype.card σ * z := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem w226521 (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)}
    (hX : w369767 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) (r : ℝ≥0) :
    r * ∑ α, (s α : ℝ) * Real.log (v α) ≤
      (w.A.pl P).b (r • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).v885041 (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) s)) := by
  have hI : w380137 fun α => w497955 P (Ω α) (v α) (X α) := w512941 (P : ℕ) hX
  have w815779 : ∀ α, w369767 (X α) := (w834876.1 hX).1
  have w922893 : w380137 fun α => w659160 (Ω α) (v α) (X α) :=
    w908958 hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have w737560 : w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω) =
      w381257 Finset.univ fun β => (1 : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω β) (v β) (X β)) :=
    (w231015 w.A.tow058570 w922893 w922893.1).symm
  have w091737 : (w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)).v463997 = 0 := by
    rw [← w231015 w.A.tow058570 w922893 w922893.1]
    exact w163679 w922893.1 1
  have w036682 : ∀ α, Real.log (v α) ≤ w530770 (w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω))
      (w851296 w.A.tow058570 (w497955 P (Ω α) (v α) (X α))) := by
    intro α
    rw [w737560, w044525]
    refine le_trans ?_ (w667358 _ Finset.univ _)
    rw [Finset.sum_eq_single α]
    · rw [one_smul, w040912 (Z' := w659160 (Ω α) (v α) (X α)) (hI.1 α) (fun ω ω' h => congrArg Prod.snd h),
        w293663 (w967186 (hq α) (w815779 α)), ZMod.card]
    · intro β _ hβ
      rw [one_smul, w044525]
      exact w552122 w.A.tow058570 hI hβ Prod.snd
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hb := (w.A.pl P).w110835 r 0 (w851296 w.A.tow058570 fun ω α => w659160 (Ω α) (v α) (X α) ω)
    ((w.A.pl P).v885041 (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) s))
  rw [w560912.w352774] at hb
  rw [hb]
  refine mul_le_mul_of_nonneg_left ?_ r.2
  have w872332 := ((w.A.pl P).w429547 (w851296 w.A.tow058570 fun ω α => w659160 (Ω α) (v α) (X α) ω)
    (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) s)).1
  rw [w573395 w091737, w573395 (w163679 (A := w.A) hI.1 s)] at w872332
  refine le_trans ?_ w872332
  unfold w392675
  refine le_trans ?_ (w667358 _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  rw [w659468]
  exact mul_le_mul_of_nonneg_left (w036682 α) (s α).2

theorem w490107 {X : ∀ α, w131897 → ZMod (q α)} (P : Nat.Primes) (s t : σ → ℝ≥0) (w282358 : ℝ≥0)
    (hst : s = w282358 • t) (y : w.A.M.F) {K : ℝ}
    (hK : w530770 (w.A.w420401 P y).w219048 (w.A.w420401 P (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) t)).w219048
      ≤ K) :
    (w.A.pl P).b y ((w.A.pl P).v885041 (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) s)) ≤
      w282358 * K + 2 * w225675 y.w219048 := by
  have hs : w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) s =
      w282358 • w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) t := by
    rw [hst, w568908]
  rw [hs]
  calc _ ≤ w282358 * w530770 (w.A.w420401 P y).w219048
          (w.A.w420401 P (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) t)).w219048 + 2 * w225675 y.w219048 :=
        w337537 (w855574 w.A) P y _ w282358
    _ ≤ w282358 * K + 2 * w225675 y.w219048 := by gcongr

theorem w208871 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, w369767 X → (S α X).v463997 = 0) {X : ∀ α, w131897 → ZMod (q α)} (hX : w369767 fun ω α => X α ω)
    (P : Nat.Primes) (s t : σ → ℝ≥0) (w282358 : ℝ≥0) (hst : s = w282358 • t) (ht : ∀ α, t α ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    {T τ σ₀ κ₁ κ₂ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (w682388 : τ ≤ 1 / 4) (hnorm : ∀ α, w225675 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : w131897 → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (v156606 (X α) (κ ∘ Z)) ⊞₂ w851296 w.A.tow058570 Z) (S α (X α) ⊞₂ w851296 w.A.tow058570 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : w131897 → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ w530770 (S α (X α)) (w851296 w.A.tow058570 Z))
    (w346592 : ∀ α, w530770 (S α (X α)) (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) ≤ κ₂) :
    (w.A.pl P).b (w381257 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).v885041 (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) s)) ≤
      ∑ α, (s α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        w282358 * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * w176568 (2 * τ) T))) +
        2 * w225675 (w381257 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)).w219048 := by
  have w815779 : ∀ α, w369767 (X α) := (w834876.1 hX).1
  have hI : w380137 fun α => w497955 P (Ω α) (v α) (X α) := w512941 (P : ℕ) hX
  have w922893 : w380137 fun α => w659160 (Ω α) (v α) (X α) :=
    w908958 hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hcap := w877536 w hq S hS hS0 hX P t ht (2 * r) (by omega) hT hτ w682388 hnorm hshift hpos w346592
  have hy0 : (w381257 Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)).v463997 = 0 := by
    rw [w560912.w115079, w883580.w586851, w560912.w064075, ← w231015 w.A.tow058570 w922893 w922893.1,
      w163679 w922893.1 1, Finset.sum_eq_zero fun α _ => hS0 α (X α) (w815779 α)]
    simp
  have hK := w490107 w (X := X) P s t w282358 hst
    (w381257 Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω))
    (K := ∑ α, (t α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * w176568 (2 * τ) T))) (by
      rw [← w357961.w080701.Lift.w767305, ← w357961.w080701.Lift.w767305, w573395 hy0, w573395 (w163679 (A := w.A) hI.1 t),
        w679288 w P hI hI.1 t]
      exact hcap)
  refine hK.trans (le_of_eq ?_)
  have hs' : ∀ α, (s α : ℝ) = w282358 * t α := fun α => by rw [hst]; simp [Pi.smul_apply, smul_eq_mul]
  simp only [hs']
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

end w883580
